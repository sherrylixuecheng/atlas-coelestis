import Coelestis.QuantumFieldTheory.WignerMassiveSectionClassificationParent
import Coelestis.QuantumFieldTheory.WeinbergWittenHelicityCharacterParent

/-!
# QF-02 · Finite helicity on the future null cone

The physical nonzero null chart carries the invariant spectral measure and
Borel section. Spatial Fourier uniqueness and Haar transport prove
irreducibility of the strongly continuous scalar helicity representation.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Filter Matrix MatrixGroups Lorentz Lorentz.Vector MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {p : V3 // p ≠ 0}
local notation "Spin" => SL(2, ℂ)

open private atlasRealVector atlasRealVector_spin
  from Coelestis.QuantumFieldTheory.WeinbergWittenSpinPacketsParent
open private massiveMomentum_chart
  from Coelestis.QuantumFieldTheory.WignerMassiveShellParent

private theorem null_shell_real_vector (p : V3) :
    atlasRealVector (weinbergWittenMasslessShell p) = wignerMassiveMomentum 0 p := by
  apply Lorentz.Vector.ext_of_apply
  intro i
  have hEnergy : wignerMassiveEnergy 0 p = ‖p‖ := by
    simp [wignerMassiveEnergy, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg p)]
  cases i with
  | inl i =>
    fin_cases i
    simp [atlasRealVector, weinbergWittenMasslessShell, weinbergWittenSpinIndices,
      wignerMassiveMomentum, hEnergy]
  | inr i =>
    fin_cases i <;>
      simp [atlasRealVector, weinbergWittenMasslessShell, weinbergWittenSpinIndices,
        wignerMassiveMomentum]

/-- The real null four-momentum and its spatial chart obey the actual spin
action from the Weinberg–Witten massless shell. -/
theorem wigner_null_chart_equivariance [MulAction Spin X]
    (hShell : ∀ (g : Spin) (p : X), weinbergWittenMasslessShell (g • p).val =
      weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell p.val) :
    (∀ (g : Spin) (p : X), wignerMassiveMomentum 0 (g • p).val =
      Lorentz.SL2C.toLorentzGroup g • wignerMassiveMomentum 0 p.val) ∧
    ∀ (g : Spin) (p : X), (g • p).val = wignerMassiveSpatialAction 0 g p.val := by
  have hVector (g : Spin) (p : X) : wignerMassiveMomentum 0 (g • p).val =
      Lorentz.SL2C.toLorentzGroup g • wignerMassiveMomentum 0 p.val := by
    rw [← null_shell_real_vector, hShell, atlasRealVector_spin, null_shell_real_vector]
  refine ⟨hVector, fun g p => ?_⟩
  rw [wignerMassiveSpatialAction, ← hVector]
  exact (massiveMomentum_chart 0 (g • p).val).symm

/-- Removing the null apex preserves the pushforward of the spectral
measure, and the physical nonzero spin action preserves the subtype measure. -/
theorem wigner_null_cone_measure [MulAction Spin X]
    (hAmbient : ∀ g : Spin, MeasurePreserving (weinbergWittenNonzeroOrbitAct g)
      weinbergWittenMasslessMeasure weinbergWittenMasslessMeasure) :
    let μ := weinbergWittenMasslessMeasure
    let ν := μ.comap (Subtype.val : X → V3)
    MeasurePreserving (Subtype.val : X → V3) ν μ ∧
      ∀ g : Spin, MeasurePreserving (fun x : X => g • x) ν ν := by
  dsimp only
  let μ := weinbergWittenMasslessMeasure
  let ν := μ.comap (Subtype.val : X → V3)
  let i : X → V3 := Subtype.val
  have hOpen : MeasurableSet ({0}ᶜ : Set V3) := (measurableSet_singleton 0).compl
  have hNull : μ ({0} : Set V3) = 0 := weinberg_witten_massless_measure_regular.2.2.2
  have hRestrict : μ.restrict ({0}ᶜ : Set V3) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa using hNull
  have hi : MeasurePreserving i ν μ := by
    rw [← hRestrict]
    exact measurePreserving_subtypeVal hOpen
  refine ⟨hi, fun g => ?_⟩
  have hiEmbed : MeasurableEmbedding i := MeasurableEmbedding.subtypeVal hOpen
  let a := weinbergWittenNonzeroOrbitAct (V := V3) g
  have hComm : i ∘ (fun x : X => g • x) = a ∘ i := by
    funext x
    simp [i, a, weinbergWittenNonzeroOrbitAct, x.property]
  have hMeasVal : Measurable (fun x : X => (g • x).val) := by
    change Measurable (i ∘ (fun x : X => g • x))
    rw [hComm]
    exact (hAmbient g).measurable.comp hi.measurable
  have hMeas : Measurable (fun x : X => g • x) := hMeasVal.subtype_mk
  refine ⟨hMeas, hiEmbed.map_injective ?_⟩
  rw [Measure.map_map hi.measurable hMeas, hComm,
    ← Measure.map_map (hAmbient g).measurable hi.measurable, hi.map_eq, (hAmbient g).map_eq]

/-- Spatial characters recover an integrable measurable coefficient on the
nonzero null cone by extending the coefficient by zero at the apex. -/
theorem wigner_null_cone_density_unique (F : X → ℂ) (hMeas : Measurable F)
    (hInt : Integrable F (weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3)))
    (hZero : ∀ t : V3, (∫ p : X, F p * Complex.exp ((⟪p.val, t⟫_ℝ : ℝ) * Complex.I)
        ∂(weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3))) = 0) :
    F =ᵐ[weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3)] 0 := by
  let μ := weinbergWittenMasslessMeasure
  let i : X → V3 := Subtype.val
  let ν := μ.comap i
  let _ : SigmaFinite μ := by unfold μ weinbergWittenMasslessMeasure; infer_instance
  have hOpen : MeasurableSet ({0}ᶜ : Set V3) := (measurableSet_singleton 0).compl
  have hRestrict : μ.restrict ({0}ᶜ : Set V3) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa using weinberg_witten_massless_measure_regular.2.2.2
  have hi : MeasurePreserving i ν μ := by
    rw [← hRestrict]
    exact measurePreserving_subtypeVal hOpen
  have hiEmbed : MeasurableEmbedding i := MeasurableEmbedding.subtypeVal hOpen
  let Fe := Function.extend i F (fun _ => 0)
  have hFe : Measurable Fe := hiEmbed.measurable_extend hMeas measurable_const
  have hEq : Fe ∘ i = F := funext fun p => hiEmbed.injective.extend_apply F (fun _ => 0) p
  have hFeInt : Integrable Fe μ := by
    rw [← hi.map_eq, integrable_map_measure hFe.aestronglyMeasurable hi.measurable.aemeasurable, hEq]
    exact hInt
  have hFeZero : Fe =ᵐ[μ] 0 := wigner_fourier_density_unique hFeInt fun t => by
    have hChar : Measurable (fun x : V3 => Complex.exp ((⟪x, t⟫_ℝ : ℝ) * Complex.I)) := by
      fun_prop
    let G (x : V3) := Fe x * Complex.exp ((⟪x, t⟫_ℝ : ℝ) * Complex.I)
    have hG : Measurable G := hFe.mul hChar
    change (∫ x, G x ∂μ) = 0
    rw [← hi.map_eq, integral_map (μ := ν) hi.measurable.aemeasurable hG.aestronglyMeasurable]
    refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans (hZero t)
    have hp : Fe (i p) = F p := congrFun hEq p
    change Fe (i p) * _ = F p * _
    rw [hp]
  have he := hi.quasiMeasurePreserving.ae_eq_comp hFeZero
  rw [hEq] at he
  exact he

open private spatial_translation_pairing
  from Coelestis.QuantumFieldTheory.WignerMassiveSpectralProjectionParent
open private circleComplexRotation
  from Coelestis.QuantumFieldTheory.WeinbergWittenMasslessSectionParent

local notation "A" => Lorentz.Vector 3
local notation "ν₀" => weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3)

/-- Scalar helicity induction is irreducible once the actual spacetime
formula is realized on the transitive future null cone. -/
private theorem wigner_null_helicity_closed_submodule_irreducible
    [MeasurableSpace Spin] [BorelSpace Spin] [DistribMulAction Spin A] [MulAction Spin X]
    (o : X) (b : X → Spin) (hBoost : ∀ p : X, b p • o = p)
    (η : MulAction.stabilizer Spin o →* Circle)
    (hAction : Measurable fun z : Spin × X => z.1 • z.2)
    (hPres : ∀ g : Spin, MeasurePreserving (fun x : X => g • x) ν₀ ν₀)
    (W : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp ℂ 2 ν₀ ≃ₗᵢ[ℂ] Lp ℂ 2 ν₀))
    (hFormula : ∀ k (f : Lp ℂ 2 ν₀), ⇑(W k f) =ᵐ[ν₀]
      wignerPoincareMap (fun a x => wignerMassivePhasePairing 0 a x.val) o b hBoost
        (circleComplexRotation.comp η) k.left.toAdd k.right (⇑f))
    (P : Submodule ℂ (Lp ℂ 2 ν₀)) (hClosed : IsClosed (P : Set (Lp ℂ 2 ν₀)))
    (hInvariant : ∀ k (f : Lp ℂ 2 ν₀), f ∈ P → W k f ∈ P) : P = ⊥ ∨ P = ⊤ := by
  let μ := ν₀
  let _ : SigmaFinite weinbergWittenMasslessMeasure := by unfold weinbergWittenMasslessMeasure; infer_instance
  let _ : SigmaFinite μ := by unfold μ; infer_instance
  let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  let _ : LocallyCompactSpace Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  let ν : Measure Spin := Measure.haar
  let _ : SigmaFinite ν := by unfold ν; infer_instance
  let _ : ν.IsMulLeftInvariant := by unfold ν; infer_instance
  let _ : NeZero ν := by unfold ν; infer_instance
  let ρ := circleComplexRotation.comp η
  have hOrth (f : Lp ℂ 2 μ) (hf : f ∈ P) (g : Lp ℂ 2 μ) (hg : g ∈ Pᗮ) :
      ∀ᵐ p ∂μ, ⟪g p, f p⟫_ℂ = 0 := by
    apply wigner_null_cone_density_unique (fun p => ⟪g p, f p⟫_ℂ)
      ((Lp.stronglyMeasurable g).measurable.inner (Lp.stronglyMeasurable f).measurable)
      (L2.integrable_inner g f)
    intro t
    let a : A := ⟨Sum.elim (fun _ => 0) ![-t 1, -t 2, -t 0]⟩
    let k : Multiplicative A ⋊[wignerTranslationAut A Spin] Spin :=
      SemidirectProduct.inl (Multiplicative.ofAdd a)
    have hW : ⇑(W k f) =ᵐ[μ] fun p =>
        Complex.exp ((⟪p.val, t⟫_ℝ : ℝ) * Complex.I) • f p := by
      refine (hFormula k f).trans (ae_of_all μ fun p => ?_)
      change wignerPoincareMap (fun a x => wignerMassivePhasePairing 0 a x.val)
        o b hBoost ρ a 1 (⇑f) p = _
      rw [wignerPoincareMap, wigner_induced_map_one, wignerTranslationPhase]
      rw [show wignerMassivePhasePairing 0 a p.val = ⟪p.val, t⟫_ℝ from
        spatial_translation_pairing 0 p.val t]
      rfl
    calc
      _ = ∫ p, ⟪g p, W k f p⟫_ℂ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hW] with p hp
        rw [hp, inner_smul_right, mul_comm]
      _ = ⟪g, W k f⟫_ℂ := (L2.inner_def g (W k f)).symm
      _ = 0 := (P.mem_orthogonal' g).mp hg _ (hInvariant k f hf)
  have hDouble : Pᗮᗮ = P :=
    P.orthogonal_orthogonal_eq_closure.trans hClosed.submodule_topologicalClosure_eq
  by_cases hP : P = ⊥
  · exact Or.inl hP
  right
  suffices hPerp : Pᗮ = ⊥ by
    rw [← hDouble, hPerp, Submodule.bot_orthogonal_eq_top]
  obtain ⟨f, hfP, hf0⟩ := P.ne_bot_iff.mp hP
  apply Pᗮ.eq_bot_iff.mpr
  intro z hzP
  by_contra hz0
  have hShift (g : Spin) : ∀ᵐ p ∂μ, ⟪z p, f (g • p)⟫_ℂ = 0 := by
    let k : Multiplicative A ⋊[wignerTranslationAut A Spin] Spin := SemidirectProduct.inr g⁻¹
    have hW : ⇑(W k f) =ᵐ[μ] fun p =>
        (η (wignerOrbitCocycle o b hBoost g⁻¹ (g • p)) : ℂ) * f (g • p) := by
      refine (hFormula k f).trans (ae_of_all μ fun p => ?_)
      change wignerPoincareMap (fun a x => wignerMassivePhasePairing 0 a x.val) o b hBoost ρ
        0 g⁻¹ (⇑f) p = _
      have hPhase : wignerTranslationPhase (fun (a : A) (x : X) => wignerMassivePhasePairing 0 a x.val)
          0 p = 1 := by
        have hPair : ⟪(0 : A), wignerMassiveMomentum 0 p.val⟫ₘ = 0 := by
          rw [map_zero] <;> rfl
        simp only [wignerTranslationPhase, wignerMassivePhasePairing, hPair,
          Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      rw [wignerPoincareMap, hPhase, one_smul]
      change (η (wignerOrbitCocycle o b hBoost g⁻¹ ((g⁻¹)⁻¹ • p)) : ℂ) * f ((g⁻¹)⁻¹ • p) = _
      rw [inv_inv]
    filter_upwards [hOrth (W k f) (hInvariant k f hfP) z hzP, hW] with p hp hpW
    rw [hpW] at hp
    have hProd : (η (wignerOrbitCocycle o b hBoost g⁻¹ (g • p)) : ℂ) *
        ⟪z p, f (g • p)⟫_ℂ = 0 := by
      simpa only [RCLike.inner_apply, mul_assoc] using hp
    exact (mul_eq_zero.mp hProd).resolve_left (Circle.coe_ne_zero _)
  have hfM : Measurable (⇑f : X → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hzM : Measurable (⇑z : X → ℂ) := (Lp.stronglyMeasurable z).measurable
  have hJoint : MeasurableSet {q : Spin × X | ⟪z q.2, f (q.1 • q.2)⟫_ℂ = 0} :=
    measurableSet_eq_fun ((hzM.comp measurable_snd).inner (hfM.comp hAction)) measurable_const
  have hSwap := (Measure.ae_ae_comm (μ := ν) (ν := μ) hJoint).mp (Eventually.of_forall hShift)
  have hzNot : ¬ (∀ᵐ p ∂μ, z p = 0) := by
    intro hZero
    have hAE : (⇑z : X → ℂ) =ᵐ[μ] 0 := hZero
    exact hz0 (Lp.ext (hAE.trans (Lp.coeFn_zero ℂ 2 μ).symm))
  obtain ⟨p, hp, hAt⟩ : ∃ p : X, z p ≠ 0 ∧
      ∀ᵐ g ∂ν, ⟪z p, f (g • p)⟫_ℂ = 0 := by
    by_contra hNo
    apply hzNot
    exact hSwap.mono fun p hAt => not_not.mp (fun hp => hNo ⟨p, hp, hAt⟩)
  have hAt' : ∀ᵐ g ∂ν, f (g • p) = 0 := by
    filter_upwards [hAt] with g hg
    simpa [RCLike.inner_apply, hp] using hg
  have hReach (q : X) : ∃ g : Spin, g • p = q := by
    refine ⟨b q * (b p)⁻¹, ?_⟩
    have hBack : (b p)⁻¹ • p = o := by rw [inv_smul_eq_iff, hBoost]
    rw [mul_smul, hBack, hBoost]
  have hfAE : (⇑f : X → ℂ) =ᵐ[μ] 0 := wigner_transitive_orbit_full_measure ν μ hAction hPres
    p hReach {q | f q = 0} (measurableSet_eq_fun hfM measurable_const) hAt'
  exact hf0 (Lp.ext (hfAE.trans (Lp.coeFn_zero ℂ 2 μ).symm))

open private shell_chart_leftInverse
  from Coelestis.QuantumFieldTheory.WeinbergWittenMasslessOrbitParent

open private massiveTranslationAction massive_spin_vector_continuous massivePhase_continuous
  from Coelestis.QuantumFieldTheory.WignerMassivePoincareParent

private theorem subtype_chart_measurable {G Y : Type*} [MeasurableSpace G] [MeasurableSpace Y]
    {s : Set Y} (hs : MeasurableSet s)
    (F : G × Y → Y) (hF : Measurable F) (f : G × s → s)
    (hChart : ∀ z : G × s, (f z).val = F (z.1, z.2.val)) :
    Measurable f := by
  let i : s → Y := Subtype.val
  have hI : MeasurableEmbedding i := MeasurableEmbedding.subtypeVal hs
  apply hI.measurable_comp_iff.mp
  have hEq : i ∘ f = fun z : G × s => F (z.1, z.2.val) := funext hChart
  rw [hEq]
  exact hF.comp (measurable_fst.prodMk (hI.measurable.comp measurable_snd))

private theorem null_action_measurable [MeasurableSpace Spin] [BorelSpace Spin]
    [MulAction Spin X]
    (hEqChart : ∀ (g : Spin) (p : X), (g • p).val = wignerMassiveSpatialAction 0 g p.val) :
    Measurable (fun z : Spin × X => z.1 • z.2) := by
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  have hs : MeasurableSet {p : V3 | p ≠ 0} := (measurableSet_singleton 0).compl
  let F : Spin × V3 → V3 := fun z => wignerMassiveSpatialAction 0 z.1 z.2
  let f : Spin × X → X := fun z => z.1 • z.2
  have hF : Measurable F := (wigner_massive_spin_action_continuous 0).measurable
  exact subtype_chart_measurable (s := {p : V3 | p ≠ 0}) hs F hF f
    (fun z => hEqChart z.1 z.2)

set_option maxHeartbeats 1500000 in
/-- Every integer twice-helicity gives a nonzero strongly continuous
irreducible spin Poincaré representation on the physical nonzero future
null shell. The Borel boost section and character come from the actual
null little group. -/
theorem wigner_null_finite_helicity_poincare_irreducible
    [MeasurableSpace Spin] [BorelSpace Spin] (r : ℤ) :
    Nontrivial (Lp ℂ 2 ν₀) ∧
    ∃ translations : DistribMulAction Spin A,
      letI := translations
      (∀ (g : Spin) (a : A), g • a = Lorentz.SL2C.toLorentzGroup g • a) ∧
      ∃ orbit : MulAction Spin X,
        letI := orbit
        (∀ (g : Spin) (p : X), (g • p).val = weinbergWittenMasslessSpatialAction g p.val) ∧
        ∃ (o : X) (b : X → Spin) (hBoost : ∀ p, b p • o = p)
          (η : MulAction.stabilizer Spin o →* Circle),
          weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1 ∧
          Measurable b ∧ Continuous η ∧
          (∀ k : MulAction.stabilizer Spin o, (η k : ℂ) = (k.val.val 1 1) ^ r) ∧
          let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
          letI : TopologicalSpace K :=
            TopologicalSpace.induced (fun k : K => (k.left.toAdd, k.right)) inferInstance
          ∃ W : K →* (Lp ℂ 2 ν₀ ≃ₗᵢ[ℂ] Lp ℂ 2 ν₀),
            (∀ k (f : Lp ℂ 2 ν₀), ⇑(W k f) =ᵐ[ν₀] fun p =>
              wignerTranslationPhase (fun a x => wignerMassivePhasePairing 0 a x.val)
                k.left.toAdd p •
                ((η (wignerOrbitCocycle o b hBoost k.right (k.right⁻¹ • p)) : ℂ) *
                  f (k.right⁻¹ • p))) ∧
            (∀ f : Lp ℂ 2 ν₀, Continuous fun k : K => W k f) ∧
            ∀ P : Submodule ℂ (Lp ℂ 2 ν₀), IsClosed (P : Set (Lp ℂ 2 ν₀)) →
              (∀ k (f : Lp ℂ 2 ν₀), f ∈ P → W k f ∈ P) → P = ⊥ ∨ P = ⊤ := by
  letI : DistribMulAction Spin A := massiveTranslationAction
  obtain ⟨orbit, o, b, hBoost, hBase, hBorel, hShell, hAmbient, _⟩ :=
    weinberg_witten_massless_wigner_data
  letI : MulAction Spin X := orbit
  obtain ⟨hEqFour, hEqChart⟩ := wigner_null_chart_equivariance hShell
  have hAmbientChart (g : Spin) (p : X) :
      (g • p).val = weinbergWittenMasslessSpatialAction g p.val := by
    refine (shell_chart_leftInverse (g • p).val).symm.trans ?_
    rw [hShell]
    rfl
  obtain ⟨hInclusion, hPres⟩ := wigner_null_cone_measure hAmbient
  obtain ⟨η, hη, hEtaValue, _, _⟩ := weinberg_witten_massless_helicity_character o hBase hShell r
  have hB : Measurable b := by
    rw [BorelSpace.measurable_eq (α := Spin)]
    exact hBorel
  let μ := ν₀
  letI : SigmaFinite weinbergWittenMasslessMeasure := by unfold weinbergWittenMasslessMeasure; infer_instance
  letI : SigmaFinite μ := by unfold μ; infer_instance
  have hν : μ ≠ 0 := by
    intro hZero
    have hμZero := hInclusion.map_eq
    rw [show ν₀ = 0 from hZero, Measure.map_zero] at hμZero
    letI := weinberg_witten_massless_measure_regular.2.2.1
    exact (isOpen_univ.measure_pos weinbergWittenMasslessMeasure Set.univ_nonempty).ne'
      (by simp [← hμZero])
  obtain ⟨n, hn⟩ := exists_pos_measure_of_cover (iUnion_spanningSets μ) hν
  let f := indicatorConstLp 2 (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n).ne (1 : ℂ)
  have hfNorm : 0 < ‖f‖ := by
    dsimp only [f]
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    exact mul_pos (by simp) (Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hn.ne' (measure_spanningSets_lt_top μ n).ne) _)
  letI : Nontrivial (Lp ℂ 2 μ) := ⟨⟨f, 0, norm_pos_iff.mp hfNorm⟩⟩
  refine ⟨inferInstance, massiveTranslationAction, fun _ _ => rfl, orbit, hAmbientChart,
    o, b, hBoost, η, hBase, hB, hη, hEtaValue, ?_⟩
  let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
  let e : K ≃ A × Spin :=
    SemidirectProduct.equivProd.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.refl _))
  letI : TopologicalSpace K := TopologicalSpace.induced e inferInstance
  change ∃ W : K →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ), _
  let homeo : K ≃ₜ A × Spin :=
    { toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2 (by
        change Continuous (e ∘ e.symm)
        rw [e.self_comp_symm]
        exact continuous_id) }
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  letI : SecondCountableTopology Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  letI : LocallyCompactSpace Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  letI : LocallyCompactSpace A := (Vector.euclidCLE 3).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace K := homeo.isClosedEmbedding.locallyCompactSpace
  letI : T2Space K := homeo.isEmbedding.t2Space
  have hLeft : Continuous (fun g : K => g.left.toAdd) := homeo.continuous.fst
  have hRight : Continuous (fun g : K => g.right) := homeo.continuous.snd
  letI : IsTopologicalGroup K :=
    { continuous_mul := by
        apply continuous_induced_rng.2
        change Continuous (fun z : K × K =>
          (z.1.left.toAdd + Lorentz.SL2C.toLorentzGroup z.1.right • z.2.left.toAdd,
            z.1.right * z.2.right))
        exact ((hLeft.comp continuous_fst).add (massive_spin_vector_continuous.comp
          ((hRight.comp continuous_fst).prodMk (hLeft.comp continuous_snd)))).prodMk
          ((hRight.comp continuous_fst).mul (hRight.comp continuous_snd))
      continuous_inv := by
        apply continuous_induced_rng.2
        change Continuous (fun g : K =>
          (Lorentz.SL2C.toLorentzGroup g.right⁻¹ • (-g.left.toAdd), g.right⁻¹))
        exact (massive_spin_vector_continuous.comp (hRight.inv.prodMk hLeft.neg)).prodMk hRight.inv }
  letI : MeasurableSpace K := borel _
  letI : BorelSpace K := ⟨rfl⟩
  letI : MeasurableSpace A := borel _
  letI : BorelSpace A := ⟨rfl⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have hAction := null_action_measurable hEqChart
  let P (a : A) (p : X) := wignerMassivePhasePairing 0 a p.val
  let ρ := circleComplexRotation.comp η
  letI : BorelSpace (MulAction.stabilizer Spin o) :=
    inferInstanceAs (BorelSpace {g : Spin // g ∈ MulAction.stabilizer Spin o})
  have hEval : Measurable (fun z : MulAction.stabilizer Spin o × ℂ => ρ z.1 z.2) :=
    (((continuous_subtypeVal.comp hη).measurable).comp measurable_fst).mul measurable_snd
  let B : A × V3 → ℝ := fun z => wignerMassivePhasePairing 0 z.1 z.2
  have hBM : Measurable B := (massivePhase_continuous 0).measurable
  let j : A × X → A × V3 := fun z => (z.1, z.2.val)
  have hSub : Measurable (Subtype.val : X → V3) := measurable_subtypeVal
  have hJ : Measurable j := measurable_fst.prodMk (hSub.comp measurable_snd)
  have hPair := hBM.comp hJ
  have hAdd (a c : A) (p : X) : P (a + c) p = P a p + P c p := by
    simp only [P, wignerMassivePhasePairing, map_add, add_apply]
  have hCov (g : Spin) (a : A) (p : X) : P (g • a) p = P a (g⁻¹ • p) := by
    unfold P wignerMassivePhasePairing
    rw [hEqFour, map_inv]
    change ⟪Lorentz.SL2C.toLorentzGroup g • a, wignerMassiveMomentum 0 p.val⟫ₘ =
      ⟪a, (Lorentz.SL2C.toLorentzGroup g)⁻¹ • wignerMassiveMomentum 0 p.val⟫ₘ
    rw [← minkowskiProduct_invariant a ((Lorentz.SL2C.toLorentzGroup g)⁻¹ •
      wignerMassiveMomentum 0 p.val) (Lorentz.SL2C.toLorentzGroup g), smul_inv_smul]
  obtain ⟨W, ⟨hFormula, hContinuous⟩, _⟩ :=
    wigner_poincare_lp_representation_strongly_continuous μ P o b hBoost ρ hPres hB hAction
      hEval hPair hLeft.measurable hRight.measurable hAdd hCov
  refine ⟨W, fun k f => hFormula k f, hContinuous, ?_⟩
  exact wigner_null_helicity_closed_submodule_irreducible o b hBoost η hAction hPres W hFormula

end Coelestis.QuantumFieldTheory
