import Coelestis.QuantumFieldTheory.WignerMassiveSpectralProjectionParent
import Mathlib.MeasureTheory.Group.Prod

/-!
# QF-02 · Irreducibility of the scalar future massive representation

A set which contains Haar-almost every point of one orbit map has full
measure for any invariant sigma-finite orbit measure. This follows from
transitivity, quasi-invariance of Haar measure under right translation
and Fubini. Applied to the zero set of a scalar L² vector, the pointwise
orthogonality from the translation spectral argument excludes nonzero
vectors on both sides of a closed invariant subspace.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Matrix MatrixGroups Lorentz Lorentz.Vector
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)
local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)

/-- Full measure along one group orbit map implies full measure for the
invariant orbit measure of a transitive measurable action. -/
theorem wigner_transitive_orbit_full_measure {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace X]
    (ν : Measure G) [SigmaFinite ν] [ν.IsMulLeftInvariant] [NeZero ν]
    (μ : Measure X) [SigmaFinite μ]
    (hAction : Measurable (fun z : G × X => z.1 • z.2))
    (hPreserve : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    (x₀ : X) (hReach : ∀ x : X, ∃ g : G, g • x₀ = x)
    (s : Set X) (hs : MeasurableSet s) (hOrbit : ∀ᵐ g ∂ν, g • x₀ ∈ s) :
    ∀ᵐ x ∂μ, x ∈ s := by
  have hAll (x : X) : ∀ᵐ g ∂ν, g • x ∈ s := by
    obtain ⟨g, rfl⟩ := hReach x
    simpa only [mul_smul] using (quasiMeasurePreserving_mul_right ν g).ae hOrbit
  have hJoint : MeasurableSet {z : X × G | z.2 • z.1 ∈ s} :=
    hs.preimage (hAction.comp measurable_swap)
  have hFub := (Measure.ae_ae_comm (μ := μ) (ν := ν) hJoint).mp (Eventually.of_forall hAll)
  obtain ⟨g, hg⟩ := hFub.exists
  have hPres := hPreserve g
  have hMapped : ∀ᵐ x ∂μ.map (fun x : X => g • x), x ∈ s :=
    (ae_map_iff (μ := μ) (p := fun x : X => x ∈ s) hPres.measurable.aemeasurable hs).mpr hg
  exact hPres.map_eq ▸ hMapped

set_option maxHeartbeats 900000 in
/-- The actual massive Wigner formula with trivial scalar little-group action
has only trivial closed invariant complex subspaces. -/
theorem wigner_massive_scalar_closed_submodule_irreducible
    [MeasurableSpace Spin] [BorelSpace Spin] [DistribMulAction Spin A] [MulAction Spin V3]
    {m : ℝ} (hm : 0 < m)
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (W : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp ℂ 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (wignerMassiveMeasure m)))
    (hFormula : ∀ k (f : Lp ℂ 2 (wignerMassiveMeasure m)),
      ⇑(W k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost 1 k.left.toAdd k.right (⇑f))
    (P : Submodule ℂ (Lp ℂ 2 (wignerMassiveMeasure m)))
    (hClosed : IsClosed (P : Set (Lp ℂ 2 (wignerMassiveMeasure m))))
    (hInvariant : ∀ k (f : Lp ℂ 2 (wignerMassiveMeasure m)), f ∈ P → W k f ∈ P) :
    P = ⊥ ∨ P = ⊤ := by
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
  let ν : Measure Spin := Measure.haar
  let _ : SigmaFinite ν := by unfold ν; infer_instance
  let _ : ν.IsMulLeftInvariant := by unfold ν; infer_instance
  let _ : NeZero ν := by unfold ν; infer_instance
  have hDouble : Pᗮᗮ = P :=
    P.orthogonal_orthogonal_eq_closure.trans hClosed.submodule_topologicalClosure_eq
  by_cases hP : P = ⊥
  · exact Or.inl hP
  right
  suffices hg : Pᗮ = ⊥ by
    rw [← hDouble, hg, Submodule.bot_orthogonal_eq_top]
  obtain ⟨f, hfP, hf0⟩ := P.ne_bot_iff.mp hP
  apply Pᗮ.eq_bot_iff.mpr
  intro h hhP
  by_contra hh0
  have hOrth := (wigner_massive_translation_spectral_projections m b hBoost 1 W hFormula P
    hClosed (fun a => hInvariant (SemidirectProduct.inl (Multiplicative.ofAdd a)))).1
  have hShift (k : Spin) : ∀ᵐ p ∂μ, ⟪h p, f (k • p)⟫_ℂ = 0 := by
    let g : Multiplicative A ⋊[wignerTranslationAut A Spin] Spin :=
      SemidirectProduct.inr k⁻¹
    have hW : ⇑(W g f) =ᵐ[μ] fun p => f (k • p) := by
      refine (hFormula g f).trans (ae_of_all μ fun p => ?_)
      change wignerPoincareMap (wignerMassivePhasePairing m) (0 : V3) b hBoost
        1 0 k⁻¹ (⇑f) p = _
      simp [wignerPoincareMap, wignerTranslationPhase, wignerInducedMap, wignerMassivePhasePairing]
    filter_upwards [hOrth (W g f) (hInvariant g f hfP) h hhP, hW] with p hp hWp
    rwa [hWp] at hp
  have hAction : Measurable (fun z : Spin × V3 => z.1 • z.2) := by
    simp_rw [hOrbit]
    exact (wigner_massive_spin_action_continuous m).measurable
  have hF : Measurable (⇑f : V3 → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hH : Measurable (⇑h : V3 → ℂ) := (Lp.stronglyMeasurable h).measurable
  have hJoint : MeasurableSet {z : Spin × V3 | ⟪h z.2, f (z.1 • z.2)⟫_ℂ = 0} :=
    measurableSet_eq_fun ((hH.comp measurable_snd).inner (hF.comp hAction)) measurable_const
  have hSwap := (Measure.ae_ae_comm (μ := ν) (ν := μ) hJoint).mp (Eventually.of_forall hShift)
  have hNot : ¬ (∀ᵐ p ∂μ, h p = 0) := by
    intro hz
    have hhAE : (⇑h : V3 → ℂ) =ᵐ[μ] 0 := hz
    exact hh0 (Lp.ext (hhAE.trans (Lp.coeFn_zero ℂ 2 μ).symm))
  obtain ⟨p₀, hp₀, hAt⟩ : ∃ p₀ : V3, h p₀ ≠ 0 ∧ ∀ᵐ k ∂ν, ⟪h p₀, f (k • p₀)⟫_ℂ = 0 := by
    by_contra H
    apply hNot
    filter_upwards [hSwap] with p hp
    by_contra hn
    exact H ⟨p, hn, hp⟩
  have hAt' : ∀ᵐ k ∂ν, f (k • p₀) = 0 := by
    filter_upwards [hAt] with k hk
    simpa [RCLike.inner_apply, hp₀] using hk
  have hPreserve (g : Spin) : MeasurePreserving (fun p : V3 => g • p) μ μ := by
    simpa only [hOrbit] using wigner_massive_measure_preserved hm g
  have hReach (p : V3) : ∃ k : Spin, k • p₀ = p := by
    use b p * (b p₀)⁻¹
    have hRest : (b p₀)⁻¹ • p₀ = (0 : V3) := by
      calc
        _ = (b p₀)⁻¹ • (b p₀ • (0 : V3)) := congrArg _ (hBoost p₀).symm
        _ = 0 := inv_smul_smul _ _
    rw [mul_smul, hRest, hBoost]
  have hfAE : (⇑f : V3 → ℂ) =ᵐ[μ] 0 := wigner_transitive_orbit_full_measure ν μ hAction hPreserve p₀ hReach
    {p | f p = 0} (measurableSet_eq_fun hF measurable_const) hAt'
  exact hf0 (Lp.ext (hfAE.trans (Lp.coeFn_zero ℂ 2 μ).symm))

end Coelestis.QuantumFieldTheory
