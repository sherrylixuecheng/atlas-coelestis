import Coelestis.QuantumFieldTheory.WignerPoincareLpRepresentation
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# QF-02 · Strong continuity of the inhomogeneous Wigner orbit action

A measurable section and jointly measurable orbit action, stabilizer action and
translation pairing give Borel orbit maps in the separable L² norm. Haar
Steinhaus then gives strong continuity for the full semidirect product. The
statement supplies the invariant orbit measure and locally compact group
topology. It does not construct physical Poincaré orbits or their little groups,
or prove irreducibility or exhaustion.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology Pointwise

namespace Coelestis.QuantumFieldTheory

local notation "WignerGroup(" A "," G ")" => (Multiplicative A ⋊[wignerTranslationAut A G] G)

/-- The Wigner cocycle associated with a measurable section is jointly measurable. -/
theorem wigner_orbit_cocycle_measurable {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace X]
    (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (hSection : Measurable boost)
    (hAction : Measurable fun z : G × X => z.1 • z.2) :
    Measurable (fun z : G × X => wignerOrbitCocycle o boost hBoost z.1 z.2) := by
  exact (((hSection.comp hAction).inv.mul measurable_fst).mul
    (hSection.comp measurable_snd)).subtype_mk

/-- In a separable normed space, a fixed Borel orbit of an isometric representation
is continuous on a locally compact Hausdorff group. -/
theorem wigner_continuous_of_measurable_isometric_orbit {K E : Type*}
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (W : K →* (E ≃ₗᵢ[ℂ] E)) (f : E) (hOrbit : Measurable fun k : K => W k f) :
    Continuous (fun k : K => W k f) := by
  let K₀ : PositiveCompacts K := Classical.arbitrary _
  obtain ⟨D, hD, hDense⟩ := exists_countable_dense E
  let _ : Countable D := hD.to_subtype
  have hOne : ContinuousAt (fun k : K => W k f) 1 := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let S (y : D) := interior (K₀ : Set K) ∩
      (fun k : K => W k⁻¹ f) ⁻¹' Metric.ball y.1 (ε / 2)
    have hMeas (y : D) : MeasurableSet (S y) :=
      isOpen_interior.measurableSet.inter
        ((hOrbit.comp continuous_inv.measurable) Metric.isOpen_ball.measurableSet)
    have hCover : (⋃ y, S y) = interior (K₀ : Set K) := by
      ext k
      simp only [mem_iUnion, S, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨y, hk, _⟩
        exact hk
      · intro hk
        obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.mp hDense (W k⁻¹ f) (ε / 2) (by positivity)
        exact ⟨⟨y, hyD⟩, hk, by simpa only [Metric.mem_ball, dist_comm] using hy⟩
    obtain ⟨y, hPos⟩ : ∃ y, 0 < (Measure.haar : Measure K) (S y) := by
      by_contra! hNull
      have hZero : (Measure.haar : Measure K) (⋃ y, S y) = 0 :=
        measure_iUnion_null fun y => nonpos_iff_eq_zero.mp (hNull y)
      rw [hCover] at hZero
      exact (isOpen_interior.measure_pos (Measure.haar : Measure K) K₀.interior_nonempty).ne' hZero
    have hFin : (Measure.haar : Measure K) (S y) ≠ ∞ := by
      exact mt (measure_mono_top (inter_subset_left.trans interior_subset))
        K₀.isCompact.measure_ne_top
    filter_upwards [Measure.div_mem_nhds_one_of_haar_pos_ne_top Measure.haar (S y) (hMeas y) hPos hFin]
      with k hk
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_div.mp hk
    have haDist : dist (W a⁻¹ f) y.1 < ε / 2 := ha.2
    have hbDist : dist (W b⁻¹ f) y.1 < ε / 2 := hb.2
    have hdist : dist (W (a / b) f) (W 1 f) = dist (W b⁻¹ f) (W a⁻¹ f) := by
      rw [← (W a⁻¹).isometry.dist_eq]
      change dist ((W a⁻¹ * W (a / b)) f) ((W a⁻¹ * W 1) f) = _
      rw [← map_mul, ← map_mul]
      simp [div_eq_mul_inv, ← mul_assoc]
    rw [hdist]
    exact (dist_triangle _ y.1 _).trans_lt (by
      rw [dist_comm y.1]
      linarith)
  apply continuous_iff_continuousAt.2
  intro k
  have hShift : ContinuousAt (fun l : K => k⁻¹ * l) k := by fun_prop
  have hShifted := hOne.comp_of_eq hShift (inv_mul_cancel k)
  have hAt : ContinuousAt (fun l : K => W k (W (k⁻¹ * l) f)) k :=
    (W k).continuous.continuousAt.comp hShifted
  convert hAt using 1
  ext l
  change W l f = (W k * W (k⁻¹ * l)) f
  rw [← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]

/-- A jointly measurable inhomogeneous Wigner formula makes each L² orbit Borel
measurable in the norm topology. -/
theorem wigner_poincare_lp_orbit_measurable {A G X V : Type*}
    [AddCommGroup A] [Group G] [DistribMulAction G A] [MulAction G X]
    [MeasurableSpace WignerGroup(A, G)] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    (μ : Measure X) [SFinite μ] [SeparableSpace (Lp V 2 μ)]
    (B : A → X → ℝ) (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (W : WignerGroup(A, G) →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ))
    (hFormula : ∀ k (f : Lp V 2 μ),
      ⇑(W k f) =ᵐ[μ] wignerPoincareMap B o boost hBoost ρ k.left.toAdd k.right (⇑f))
    (hShift : Measurable fun z : WignerGroup(A, G) × X => z.1.right⁻¹ • z.2)
    (hPhase : Measurable fun z : WignerGroup(A, G) × X => B z.1.left.toAdd z.2)
    (hFiber : Measurable fun z : (WignerGroup(A, G) × X) × V =>
      ρ (wignerOrbitCocycle o boost hBoost z.1.1.right (z.1.1.right⁻¹ • z.1.2)) z.2)
    (f : Lp V 2 μ) :
    @Measurable WignerGroup(A, G) (Lp V 2 μ) _ (borel _) (fun k => W k f) := by
  let F (z : WignerGroup(A, G) × X) :=
    wignerPoincareMap B o boost hBoost ρ z.1.left.toAdd z.1.right (⇑f) z.2
  have hPhi : Measurable (fun z : WignerGroup(A, G) × X =>
      wignerTranslationPhase B z.1.left.toAdd z.2) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hPhase).mul measurable_const)
  have hF : Measurable F :=
    hPhi.smul (hFiber.comp (measurable_id.prodMk ((Lp.stronglyMeasurable f).measurable.comp hShift)))
  have hDist (y : Lp V 2 μ) : Measurable (fun k : WignerGroup(A, G) => dist (W k f) y) := by
    let D (k : WignerGroup(A, G)) (x : X) := F (k, x) - y x
    have hD : Measurable (Function.uncurry D) :=
      hF.sub ((Lp.stronglyMeasurable y).measurable.comp measurable_snd)
    have hInt : Measurable (fun k => ∫⁻ x, ‖D k x‖ₑ ^ (2 : ℝ) ∂μ) :=
      (hD.eNorm.pow_const _).lintegral_prod_right
    convert (hInt.pow_const (1 / 2 : ℝ)).ennreal_toReal using 1
    ext k
    have hEq : (⇑(W k f) - ⇑y) =ᵐ[μ] D k := (hFormula k f).sub EventuallyEq.rfl
    have hDFiber : AEStronglyMeasurable (D k) μ :=
      (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [dist_edist, Lp.edist_def,
      eLpNorm_congr_ae hEq,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hDFiber]
    simp
  let balls : Set (Set (Lp V 2 μ)) := range fun t : Lp V 2 μ × ℝ => Metric.ball t.1 t.2
  have hBasis : IsTopologicalBasis balls := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨t, rfl⟩
      exact Metric.isOpen_ball
    · intro y s hy hs
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hs y hy
      exact ⟨Metric.ball y ε, ⟨(y, ε), rfl⟩, Metric.mem_ball_self hε, hsub⟩
  rw [hBasis.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨⟨y, ε⟩, rfl⟩
  exact measurableSet_lt (hDist y) measurable_const

/-- The unique L² representation given by the measurable Wigner formula is strongly
continuous on the entire semidirect product. The section need only be measurable. -/
theorem wigner_poincare_lp_representation_strongly_continuous {A G X V : Type*}
    [AddCommGroup A] [MeasurableSpace A] [Group G] [DistribMulAction G A] [MulAction G X]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace X]
    [TopologicalSpace WignerGroup(A, G)] [IsTopologicalGroup WignerGroup(A, G)]
    [T2Space WignerGroup(A, G)] [LocallyCompactSpace WignerGroup(A, G)]
    [MeasurableSpace WignerGroup(A, G)] [BorelSpace WignerGroup(A, G)]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V] (μ : Measure X) [SFinite μ] [SeparableSpace (Lp V 2 μ)]
    (B : A → X → ℝ) (o : X) (boost : X → G) (hBoost : ∀ x, boost x • o = x)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (hSection : Measurable boost)
    (hAction : Measurable fun z : G × X => z.1 • z.2)
    (hEval : Measurable fun z : MulAction.stabilizer G o × V => ρ z.1 z.2)
    (hPair : Measurable fun z : A × X => B z.1 z.2)
    (hLeft : Measurable fun k : WignerGroup(A, G) => k.left.toAdd)
    (hRight : Measurable fun k : WignerGroup(A, G) => k.right)
    (hAdd : ∀ a b x, B (a + b) x = B a x + B b x)
    (hCov : ∀ (g : G) a x, B (g • a) x = B a (g⁻¹ • x)) :
    ∃! W : WignerGroup(A, G) →* (Lp V 2 μ ≃ₗᵢ[ℂ] Lp V 2 μ),
      (∀ k (f : Lp V 2 μ),
        ⇑(W k f) =ᵐ[μ] wignerPoincareMap B o boost hBoost ρ k.left.toAdd k.right (⇑f)) ∧
      ∀ f : Lp V 2 μ, Continuous (fun k : WignerGroup(A, G) => W k f) := by
  have hCoc := wigner_orbit_cocycle_measurable o boost hBoost hSection hAction
  have hFixed (g : G) : Measurable (fun z : X × V =>
      ρ (wignerOrbitCocycle o boost hBoost g (g⁻¹ • z.1)) z.2) :=
    hEval.comp ((hCoc.comp (measurable_const.prodMk
      ((hPreserve g⁻¹).measurable.comp measurable_fst))).prodMk measurable_snd)
  obtain ⟨W, hFormula, hUnique⟩ := wigner_poincare_lp_representation μ B o boost hBoost
    ρ hPreserve hFixed (fun _ => hPair.comp (measurable_const.prodMk measurable_id)) hAdd hCov
  refine ⟨W, ⟨hFormula, ?_⟩, fun Z hZ => hUnique Z hZ.1⟩
  intro f
  have hShift : Measurable (fun z : WignerGroup(A, G) × X => z.1.right⁻¹ • z.2) :=
    hAction.comp (((hRight.comp measurable_fst).inv).prodMk measurable_snd)
  have hPhase : Measurable (fun z : WignerGroup(A, G) × X => B z.1.left.toAdd z.2) :=
    hPair.comp ((hLeft.comp measurable_fst).prodMk measurable_snd)
  have hFiber : Measurable (fun z : (WignerGroup(A, G) × X) × V =>
      ρ (wignerOrbitCocycle o boost hBoost z.1.1.right (z.1.1.right⁻¹ • z.1.2)) z.2) :=
    hEval.comp ((hCoc.comp (((hRight.comp measurable_fst).prodMk hShift).comp
      measurable_fst)).prodMk measurable_snd)
  let _ : MeasurableSpace (Lp V 2 μ) := borel _
  let _ : BorelSpace (Lp V 2 μ) := ⟨rfl⟩
  exact wigner_continuous_of_measurable_isometric_orbit W f
    (wigner_poincare_lp_orbit_measurable μ B o boost hBoost ρ W hFormula hShift hPhase hFiber f)

end Coelestis.QuantumFieldTheory
