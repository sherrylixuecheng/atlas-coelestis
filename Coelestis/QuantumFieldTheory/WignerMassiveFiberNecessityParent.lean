import Coelestis.QuantumFieldTheory.WignerUnitaryFiberFieldParent

/-!
# QF-02 · Same-mass equivalence forces finite-dimensional fiber equivalence

On the actual future massive shell, the full intertwining relation makes the
local unitary field covariant under the orbit action. Haar–Fubini transport and
continuity recover an intertwiner at the rest little group via a conjugate
stabilizer at an almost-everywhere good shell point.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix MatrixGroups Lorentz Lorentz.Vector Set
open scoped ENNReal InnerProductSpace

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)
local notation "H" => MulAction.stabilizer Spin (0 : V3)

set_option maxHeartbeats 1200000 in
private theorem little_group_intertwiner_at_covariant_fiber {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [MeasurableSpace Spin] [MeasurableMul₂ Spin] [MulAction Spin V3]
    [TopologicalSpace.SeparableSpace H] (ν : Measure Spin) [ν.IsMulLeftInvariant]
    (b : V3 → Spin) (hBoost : ∀ x : V3, b x • (0 : V3) = x)
    (ρ : H →* (V ≃ₗᵢ[ℂ] V)) (σ : H →* (W ≃ₗᵢ[ℂ] W))
    (hρ : ∀ v : V, Continuous fun k : H => ρ k v)
    (hσ : ∀ w : W, Continuous fun k : H => σ k w)
    (s : Set V3) (p : V3) (D : V3 → V →ₗ[ℂ] W) (u : V ≃ₗᵢ[ℂ] W)
    (hu : u.toLinearMap = D p)
    (hReturn : ∃ᵐ g ∂ν, g⁻¹ • p ∈ s)
    (hCov : ∀ᵐ g ∂ν, g⁻¹ • p ∈ s → ∀ v,
      D p (ρ (wignerOrbitCocycle (0 : V3) b hBoost g (g⁻¹ • p)) v) =
        σ (wignerOrbitCocycle (0 : V3) b hBoost g (g⁻¹ • p)) (D (g⁻¹ • p) v)) :
    ∃ u : V ≃ₗᵢ[ℂ] W, ∀ (k : H) (v : V), u (ρ k v) = σ k (u v) := by
  let y (g : Spin) (p : V3) := g⁻¹ • p
  let c (g : Spin) (p : V3) : H := wignerOrbitCocycle (0 : V3) b hBoost g (y g p)
  let P (g : Spin) := y g p ∈ s →
    ∀ v, D p (ρ (c g p) v) = σ (c g p) (D (y g p) v)
  have hg : ∀ᵐ g ∂ν, P g := hCov
  have hRest : (b p)⁻¹ • p = (0 : V3) := by
    rw [inv_smul_eq_iff, hBoost]
  let j (k : H) : Spin := b p * k.val * (b p)⁻¹
  have hj (k : H) : j k • p = p := by
    have hFix : k.val • (0 : V3) = 0 := k.property
    dsimp only [j]
    rw [mul_smul, mul_smul, hRest, hFix, hBoost]
  have hyj (k : H) (g : Spin) : y (j k * g) p = y g p := by
    change (j k * g)⁻¹ • p = g⁻¹ • p
    rw [_root_.mul_inv_rev, mul_smul, inv_smul_eq_iff.mpr (hj k).symm]
  have hcj (k : H) (g : Spin) : c (j k * g) p = k * c g p := by
    have hgy : g • y g p = p := smul_inv_smul g p
    change wignerOrbitCocycle (0 : V3) b hBoost (j k * g) (y (j k * g) p) =
      k * wignerOrbitCocycle (0 : V3) b hBoost g (y g p)
    rw [hyj, wigner_orbit_cocycle, hgy]
    congr 1
    apply Subtype.ext
    change (b (j k • p))⁻¹ * j k * b p = k.val
    rw [hj k]
    dsimp only [j]
    group
  obtain ⟨denseK, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense H
  have hAll : ∀ᵐ g ∂ν, ∀ k ∈ denseK, P (j k * g) :=
    (ae_ball_iff hCount).mpr fun k _ => (measurePreserving_mul_left ν (j k)).quasiMeasurePreserving.ae hg
  obtain ⟨g, hy, hCg, hCjg⟩ := (hReturn.and_eventually (hg.and hAll)).exists
  refine ⟨u, fun k v => ?_⟩
  have hDenseEq : EqOn (fun k : H => u (ρ k v)) (fun k => σ k (u v)) denseK := by
    intro k hk
    let v' := (ρ (c g p)).symm v
    have hv' : ρ (c g p) v' = v := (ρ (c g p)).apply_symm_apply v
    have hBase := hCg hy v'
    have hTranslated := hCjg k hk ((hyj k g).symm ▸ hy) v'
    change u.toLinearMap (ρ k v) = σ k (u.toLinearMap v)
    rw [hu]
    calc
      D p (ρ k v) = D p (ρ (k * c g p) v') := by
        rw [map_mul]
        change D p (ρ k v) = D p (ρ k (ρ (c g p) v'))
        rw [hv']
      _ = σ (k * c g p) (D (y g p) v') := by simpa only [hcj, hyj] using hTranslated
      _ = σ k (D p v) := by
        rw [map_mul]
        change σ k (σ (c g p) (D (y g p) v')) = σ k (D p v)
        rw [← hBase, hv']
  have hClosed := hDenseEq.closure (u.continuous.comp (hρ v)) (hσ (u v))
  exact hClosed (hDense k)


set_option maxHeartbeats 1000000 in
/-- At one positive mass and common orbit section, a unitary equivalence
of the massive representations forces a unitary equivalence between the
strongly continuous finite-dimensional rest little-group actions. -/
theorem wigner_same_mass_finite_fiber_equivalence_of_intertwiner {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Spin] [BorelSpace Spin] [DistribMulAction Spin A] [MulAction Spin V3]
    {m : ℝ} (hm : 0 < m) [Nontrivial (Lp V 2 (wignerMassiveMeasure m))]
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hb : Measurable b) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (ρ : H →* (V ≃ₗᵢ[ℂ] V)) (σ : H →* (W ≃ₗᵢ[ℂ] W))
    (hρ : ∀ v : V, Continuous fun k : H => ρ k v)
    (hσ : ∀ w : W, Continuous fun k : H => σ k w)
    (T : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp W 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m)))
    (hT : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(T k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost ρ k.left.toAdd k.right (⇑f))
    (hS : ∀ k (f : Lp W 2 (wignerMassiveMeasure m)),
      ⇑(S k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost σ k.left.toAdd k.right (⇑f))
    (U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m))
    (hU : ∀ k f, U (T k f) = S k (U f)) :
    ∃ u : V ≃ₗᵢ[ℂ] W, ∀ (k : H) (v : V), u (ρ k v) = σ k (u v) := by
  classical
  let μ := wignerMassiveMeasure m
  let _ : SigmaFinite μ := by unfold μ wignerMassiveMeasure; infer_instance
  let _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  let _ : LocallyCompactSpace Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  let _ : SecondCountableTopology H :=
    (Topology.IsEmbedding.subtypeVal (p := fun g : Spin => g ∈ H)).secondCountableTopology
  let _ : BorelSpace H := inferInstanceAs (BorelSpace {g : Spin // g ∈ H})
  let ν : Measure Spin := Measure.haar
  let _ : SigmaFinite ν := by unfold ν; infer_instance
  let _ : ν.IsMulLeftInvariant := by unfold ν; infer_instance
  let _ : NeZero ν := by unfold ν; infer_instance
  let inl (a : A) : Multiplicative A ⋊[wignerTranslationAut A Spin] Spin :=
    SemidirectProduct.inl (Multiplicative.ofAdd a)
  let inr (g : Spin) : Multiplicative A ⋊[wignerTranslationAut A Spin] Spin :=
    SemidirectProduct.inr g
  have hGram := wigner_massive_translation_intertwiner_ae_inner m
    (fun a => T (inl a)) (fun a => S (inl a))
    (wigner_massive_pure_translation_phase m b hBoost ρ T hT)
    (wigner_massive_pure_translation_phase m b hBoost σ S hS)
    U (fun a => hU (inl a))
  have hμ : μ ≠ 0 := by
    intro hZero
    obtain ⟨f, hf⟩ := exists_ne (0 : Lp V 2 μ)
    apply hf
    apply Lp.ext
    simp only [hZero, ae_zero]
    exact Filter.eventually_bot
  obtain ⟨n, hn⟩ := exists_pos_measure_of_cover (iUnion_spanningSets μ) hμ
  let s := spanningSets μ n
  have hs : MeasurableSet s := measurableSet_spanningSets μ n
  have hFin : μ s ≠ ∞ := (measure_spanningSets_lt_top μ n).ne
  obtain ⟨D, hD, hUnitary, hEval⟩ := wigner_finite_fiber_field_of_ae_inner μ s hs hFin U hGram
  have hActEq : (fun z : Spin × V3 => z.1 • z.2) =
      (fun z : Spin × V3 => wignerMassiveSpatialAction m z.1 z.2) := funext fun z => hOrbit z.1 z.2
  have hAct : Measurable (fun z : Spin × V3 => z.1 • z.2) :=
    Eq.mpr (congrArg (fun q : Spin × V3 → V3 => Measurable q) hActEq)
      (wigner_massive_spin_action_continuous m).measurable
  have hPres (g : Spin) : MeasurePreserving (fun p : V3 => g • p) μ μ :=
    Eq.mpr (congrArg (fun f : V3 → V3 => MeasurePreserving f μ μ)
      (funext (hOrbit g))) (wigner_massive_measure_preserved hm g)
  let y (g : Spin) (p : V3) := g⁻¹ • p
  let c (g : Spin) (p : V3) : H := wignerOrbitCocycle (0 : V3) b hBoost g (y g p)
  have hInv : Measurable (fun g : Spin => g⁻¹) := measurable_inv
  have hInvPair : Measurable (fun z : Spin × V3 => (z.1⁻¹, z.2)) :=
    (hInv.comp measurable_fst).prodMk measurable_snd
  have hyM : Measurable (fun z : Spin × V3 => y z.1 z.2) := hAct.comp hInvPair
  have hCocRaw : Measurable (fun z : Spin × V3 => (b (z.1 • z.2))⁻¹ * z.1 * b z.2) := by
    have hOut : Measurable (fun z : Spin × V3 => b (z.1 • z.2)) := hb.comp hAct
    have hIn : Measurable (fun z : Spin × V3 => b z.2) := hb.comp measurable_snd
    exact (hOut.inv.mul measurable_fst).mul hIn
  have hc0 : Measurable (fun z : Spin × V3 => wignerOrbitCocycle (0 : V3) b hBoost z.1 z.2) :=
    hCocRaw.subtype_mk
  have hcPair : Measurable (fun z : Spin × V3 => (z.1, y z.1 z.2)) :=
    measurable_fst.prodMk hyM
  have hcM := hc0.comp hcPair
  let B := Module.finBasis ℂ V
  let F (i : Fin (Module.finrank ℂ V)) : Lp V 2 μ :=
    (memLp_indicator_const 2 hs.nullMeasurableSet (B i) (Or.inr hFin)).toLp
      (s.indicator fun _ => B i)
  have hF (i : Fin (Module.finrank ℂ V)) : ∀ᵐ p ∂μ, p ∈ s → F i p = B i := by
    have h := (memLp_indicator_const 2 hs.nullMeasurableSet (B i) (Or.inr hFin)).coeFn_toLp
    exact h.mono fun p hp hps => hp.trans (indicator_of_mem hps _)
  have hPhase (p : V3) : wignerTranslationPhase (wignerMassivePhasePairing m) 0 p = 1 := by
    unfold wignerTranslationPhase wignerMassivePhasePairing
    have hPair : ⟪(0 : A), wignerMassiveMomentum m p⟫ₘ = 0 := by
      rw [map_zero] <;> rfl
    rw [hPair, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  let P (g : Spin) (p : V3) := p ∈ s → y g p ∈ s →
    ∀ i, D p (ρ (c g p) (B i)) = σ (c g p) (D (y g p) (B i))
  have hEach (g : Spin) : ∀ᵐ p ∂μ, P g p := by
    -- Evaluate the covariance on constant sections truncated to the chosen set.
    have hBasis : ∀ᵐ p ∂μ, ∀ i, p ∈ s → y g p ∈ s →
      D p (ρ (c g p) (B i)) = σ (c g p) (D (y g p) (B i)) := ae_all_iff.mpr fun i => by
      have hPull := (hPres g⁻¹).quasiMeasurePreserving.ae ((hF i).and (hEval (F i)))
      filter_upwards [hT (inr g) (F i), hS (inr g) (U (F i)), hEval (T (inr g) (F i)), hPull]
        with p hpT hpS hpEval hpPull hp hy
      have hLeft : T (inr g) (F i) p = ρ (c g p) (F i (y g p)) := by
        change T (inr g) (F i) p = wignerPoincareMap
          (wignerMassivePhasePairing m) (0 : V3) b hBoost ρ 0 g (⇑(F i)) p at hpT
        rw [wignerPoincareMap, hPhase, one_smul] at hpT
        exact hpT
      have hRight : S (inr g) (U (F i)) p = σ (c g p) (U (F i) (y g p)) := by
        change S (inr g) (U (F i)) p = wignerPoincareMap
          (wignerMassivePhasePairing m) (0 : V3) b hBoost σ 0 g (⇑(U (F i))) p at hpS
        rw [wignerPoincareMap, hPhase, one_smul] at hpS
        exact hpS
      have hAt := hpEval hp
      rw [hU, hRight, hLeft, hpPull.2 hy, hpPull.1 hy] at hAt
      exact hAt.symm
    exact hBasis.mono fun p hp hpS hpY i => hp i hpS hpY
  have hJoint : MeasurableSet {z : Spin × V3 | P z.1 z.2} := by
    suffices h :
        MeasurableSet {z : Spin × V3 | ∀ i,
          D z.2 (ρ (c z.1 z.2) (B i)) = σ (c z.1 z.2) (D (y z.1 z.2) (B i))} by
      convert (hs.preimage measurable_snd).compl.union ((hs.preimage hyM).compl.union h) using 1
      ext z
      simp only [P, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    refine measurableSet_eq_fun ?_ ?_
    · exact hD.comp (measurable_snd.prodMk ((hρ (B i)).measurable.comp hcM))
    · have hσEval := (wigner_fiber_evaluation_continuous (⇑σ) hσ).measurable
      exact hσEval.comp (hcM.prodMk (hD.comp (hyM.prodMk measurable_const)))
  have hFub := (Measure.ae_ae_comm (μ := ν) (ν := μ) hJoint).mp (Eventually.of_forall hEach)
  have hSome : ∃ p : V3, p ∈ s ∧ (∃ u : V ≃ₗᵢ[ℂ] W, u.toLinearMap = D p) ∧
      ∀ᵐ g ∂ν, P g p := by
    have hPos : ∃ᵐ p ∂μ, p ∈ s := frequently_ae_iff.mpr hn.ne'
    exact ((hPos.and_eventually (hUnitary.and hFub)).mono fun p hp =>
      ⟨hp.1, hp.2.1 hp.1, hp.2.2⟩).exists
  obtain ⟨p, hp, ⟨u, hu⟩, hg⟩ := hSome
  have hRest : (b p)⁻¹ • p = (0 : V3) := by
    rw [inv_smul_eq_iff, hBoost]
  have hReturn : ∃ᵐ g ∂ν, y g p ∈ s := by
    by_contra hNo
    have hComplement : ∀ᵐ g ∂ν, ¬ y g p ∈ s := not_frequently.mp hNo
    have hForward : ∀ᵐ g ∂ν, g • p ∈ sᶜ := by
      simpa only [y, inv_inv, mem_compl_iff] using (quasiMeasurePreserving_inv ν).ae hComplement
    have hReach (q : V3) : ∃ g : Spin, g • p = q := by
      use b q * (b p)⁻¹
      rw [mul_smul, hRest, hBoost]
    have hShell := wigner_transitive_orbit_full_measure ν μ hAct hPres p hReach sᶜ hs.compl hForward
    have hNull : μ {q : V3 | ¬ q ∉ s} = 0 :=
      ae_iff.mp (by simpa only [mem_compl_iff] using hShell)
    have hSet : {q : V3 | ¬ q ∉ s} = s := by ext q; simp
    rw [hSet] at hNull
    exact hn.ne' hNull
  have hExtend {g' : Spin} (hC : P g' p) (hY : y g' p ∈ s) (v : V) :
      D p (ρ (c g' p) v) = σ (c g' p) (D (y g' p) v) := by
    let left := (D p).comp (ρ (c g' p)).toLinearMap
    let right := (σ (c g' p)).toLinearMap.comp (D (y g' p))
    exact DFunLike.congr_fun (B.ext (show ∀ i, left (B i) = right (B i) from hC hp hY)) v
  apply little_group_intertwiner_at_covariant_fiber ν b hBoost ρ σ hρ hσ s p D u hu hReturn
  filter_upwards [hg] with g hC hy v
  exact hExtend hC hy v

open private massiveMomentum_zero massiveMomentum_chart
  from Coelestis.QuantumFieldTheory.WignerMassiveShellParent

local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)

set_option maxHeartbeats 550000 in
/-- With the physical identification of the rest stabilizer, unitary
equivalence of the massive representations at a common positive mass and
section holds exactly when their finite-dimensional SU(2) fibers are
unitarily equivalent. -/
theorem wigner_same_mass_finite_su2_equivalence_iff {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Spin] [BorelSpace Spin] [DistribMulAction Spin A] [MulAction Spin V3]
    {m : ℝ} (hm : 0 < m) [Nontrivial (Lp V 2 (wignerMassiveMeasure m))]
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hb : Measurable b) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (includeSpin : H →* SU2) (hInclude : ∀ g : H, (includeSpin g).val = g.val.val)
    (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V)) (σ : SU2 →* (W ≃ₗᵢ[ℂ] W))
    (hρ : ∀ v : V, Continuous fun k : SU2 => ρ k v)
    (hσ : ∀ w : W, Continuous fun k : SU2 => σ k w)
    (T : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp W 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m)))
    (hT : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(T k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost (ρ.comp includeSpin) k.left.toAdd k.right (⇑f))
    (hS : ∀ k (f : Lp W 2 (wignerMassiveMeasure m)),
      ⇑(S k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost (σ.comp includeSpin) k.left.toAdd k.right (⇑f)) :
    (∃ U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m),
      ∀ k f, U (T k f) = S k (U f)) ↔
    ∃ u : V ≃ₗᵢ[ℂ] W, ∀ (k : SU2) (v : V), u (ρ k v) = σ k (u v) := by
  have hInc : Continuous includeSpin := by
    apply continuous_induced_rng.mpr
    have hVal : Continuous (fun g : H => (g.val.val : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact hVal.congr fun g => (hInclude g).symm
  have hOnto : Function.Surjective includeSpin := by
    intro k
    let g : Spin := ⟨k.val, (mem_specialUnitaryGroup_iff.mp k.property).2⟩
    have hFixShell := (massive_rest_spin_stabilizer_iff m hm g).mpr k.property
    rw [← massiveMomentum_zero hm] at hFixShell
    have hFix : g • (0 : V3) = 0 := by
      rw [hOrbit]
      change (WithLp.toLp 2 fun i : Fin 3 =>
        (Lorentz.SL2C.toLorentzGroup g • wignerMassiveMomentum m 0)
          (weinbergWittenSpinIndices i.succ) : V3) = 0
      change Lorentz.SL2C.toLorentzGroup g • wignerMassiveMomentum m 0 =
        wignerMassiveMomentum m 0 at hFixShell
      rw [hFixShell]
      exact massiveMomentum_chart m 0
    exact ⟨⟨g, hFix⟩, Subtype.ext (hInclude ⟨g, hFix⟩)⟩
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨u, hu⟩ := wigner_same_mass_finite_fiber_equivalence_of_intertwiner hm hOrbit
      b hb hBoost (ρ.comp includeSpin) (σ.comp includeSpin)
      (fun v => (hρ v).comp hInc) (fun w => (hσ w).comp hInc) T S hT hS U hU
    refine ⟨u, fun k v => ?_⟩
    obtain ⟨g, rfl⟩ := hOnto k
    exact hu g v
  · rintro ⟨u, hu⟩
    obtain ⟨U, _, hU⟩ := wigner_same_mass_of_fiber_equivalence hm hOrbit b hBoost
      (ρ.comp includeSpin) (σ.comp includeSpin) u (fun k v => hu (includeSpin k) v) T S hT hS
    exact ⟨U, hU⟩

end Coelestis.QuantumFieldTheory
