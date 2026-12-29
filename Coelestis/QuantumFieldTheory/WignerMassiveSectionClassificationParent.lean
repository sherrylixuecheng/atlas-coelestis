import Coelestis.QuantumFieldTheory.WignerMassiveFiberNecessityParent
import Coelestis.QuantumFieldTheory.WignerSectionLpEquivalence

/-!
# QF-02 · Massive equivalence criteria across measurable boost sections

Changing the boost section gives a measurable unitary multiplier on the
massive shell. It commutes with the scalar spacetime phase. Transporting the
whole inhomogeneous representation to a common section reduces equivalence
to the finite-dimensional SU(2) criterion.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix MatrixGroups Lorentz
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)
local notation "H" => MulAction.stabilizer Spin (0 : V3)
local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)

/-- Realization of the physical massive formula with a chosen measurable
section and the actual rest-stabilizer inclusion into SU(2). -/
def wignerMassiveSU2Realizes {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [MeasurableSpace Spin] [DistribMulAction Spin A]
    (m : ℝ) (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V))
    (T : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m))) : Prop :=
  ∃ orbit : MulAction Spin V3,
    letI := orbit
    (∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p) ∧
    ∃ includeSpin : H →* SU2, (∀ g : H, (includeSpin g).val = g.val.val) ∧
      ∃ b : V3 → Spin, Measurable b ∧
      ∃ hB : ∀ p : V3, b p • (0 : V3) = p,
        ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
          ⇑(T k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
            (wignerMassivePhasePairing m) (0 : V3) b hB (ρ.comp includeSpin)
              k.left.toAdd k.right (⇑f)

set_option maxHeartbeats 950000 in
/-- From a representation realized at one measurable boost section,
construct its unitarily equivalent realization at another. The pointwise
multiplier also intertwines the full spacetime phase. -/
theorem wigner_massive_measurable_section_transport {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Spin] [BorelSpace Spin] [DistribMulAction Spin A] [MulAction Spin V3]
    {m : ℝ} (hm : 0 < m)
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b d : V3 → Spin) (hb : Measurable b) (hd : Measurable d)
    (hB : ∀ p : V3, b p • (0 : V3) = p) (hD : ∀ p : V3, d p • (0 : V3) = p)
    (ρ : H →* (V ≃ₗᵢ[ℂ] V)) (hρ : ∀ v : V, Continuous fun k : H => ρ k v)
    (S : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (hS : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(S k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) d hD ρ k.left.toAdd k.right (⇑f)) :
    ∃ T : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)),
      (∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
        ⇑(T k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
          (wignerMassivePhasePairing m) (0 : V3) b hB ρ k.left.toAdd k.right (⇑f)) ∧
      ∃ E : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m),
        (∀ f : Lp V 2 (wignerMassiveMeasure m), ⇑(E f) =ᵐ[wignerMassiveMeasure m]
          fun p => ρ (wignerSectionChange (0 : V3) b d hB hD p) (f p)) ∧
        ∀ k f, E (T k f) = S k (E f) := by
  let μ := wignerMassiveMeasure m
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology Spin :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology
  let _ : BorelSpace H := inferInstanceAs (BorelSpace {g : Spin // g ∈ H})
  let C (p : V3) : H := wignerSectionChange (0 : V3) b d hB hD p
  let F (p : V3) := ρ (C p)
  have hC : Measurable C := (hd.inv.mul hb).subtype_mk
  have hEval := (wigner_fiber_evaluation_continuous (⇑ρ) hρ).measurable
  have hF : Measurable (fun z : V3 × V => F z.1 z.2) :=
    hEval.comp ((hC.comp measurable_fst).prodMk measurable_snd)
  have hFinv : Measurable (fun z : V3 × V => (F z.1).symm z.2) := by
    have hInv := hEval.comp ((hC.inv.comp measurable_fst).prodMk (measurable_snd : Measurable (Prod.snd : V3 × V → V)))
    simpa only [Function.comp_def, Pi.inv_apply, map_inv, LinearIsometryEquiv.inv_def, F] using hInv
  obtain ⟨E, hE⟩ := wigner_lp_fiber_equivalence μ F hF hFinv
  let T := (MulAut.conj E⁻¹).toMonoidHom.comp S
  have hIntertwine (k) (f : Lp V 2 μ) : E (T k f) = S k (E f) := by
    change E ((MulAut.conj E⁻¹) (S k) f) = _
    rw [MulAut.conj_apply, inv_inv]
    change E (E.symm (S k (E f))) = S k (E f)
    exact E.apply_symm_apply _
  refine ⟨T, ?_, E, hE, hIntertwine⟩
  intro k f
  have hPres : MeasurePreserving (fun p : V3 => k.right⁻¹ • p) μ μ :=
    Eq.mpr (congrArg (fun q : V3 → V3 => MeasurePreserving q μ μ)
      (funext (hOrbit k.right⁻¹))) (wigner_massive_measure_preserved hm k.right⁻¹)
  have hPull := hPres.quasiMeasurePreserving.ae_eq_comp (hE f)
  filter_upwards [hE (T k f), hS k (E f), hPull] with p hLeft hRight hSrc
  apply (F p).injective
  rw [← hLeft, hIntertwine, hRight]
  let a := k.left.toAdd
  let g := k.right
  change wignerPoincareMap (wignerMassivePhasePairing m) (0 : V3) d hD ρ a g (⇑(E f)) p =
    F p (wignerPoincareMap (wignerMassivePhasePairing m) (0 : V3) b hB ρ a g (⇑f) p)
  rw [wignerPoincareMap, wignerPoincareMap, map_smul]
  congr 1
  have hPoint := wigner_section_change_intertwines (0 : V3) b d hB hD ρ g (⇑f) p
  change E f (g⁻¹ • p) = F (g⁻¹ • p) (f (g⁻¹ • p)) at hSrc
  change ρ (wignerOrbitCocycle (0 : V3) d hD g (g⁻¹ • p)) (E f (g⁻¹ • p)) =
    F p (wignerInducedMap (0 : V3) b hB ρ g (⇑f) p)
  rw [hSrc]
  exact hPoint.symm

set_option maxHeartbeats 850000 in
/-- At a common positive mass the finite-dimensional SU(2) criterion holds
for any two measurable boost sections on the physical shell. -/
theorem wigner_same_mass_finite_su2_equivalence_iff_of_sections {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Spin] [BorelSpace Spin] [DistribMulAction Spin A] [MulAction Spin V3]
    {m : ℝ} (hm : 0 < m) [Nontrivial (Lp V 2 (wignerMassiveMeasure m))]
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b d : V3 → Spin) (hb : Measurable b) (hd : Measurable d)
    (hB : ∀ p : V3, b p • (0 : V3) = p) (hD : ∀ p : V3, d p • (0 : V3) = p)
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
        (wignerMassivePhasePairing m) (0 : V3) b hB (ρ.comp includeSpin) k.left.toAdd k.right (⇑f))
    (hS : ∀ k (f : Lp W 2 (wignerMassiveMeasure m)),
      ⇑(S k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) d hD (σ.comp includeSpin) k.left.toAdd k.right (⇑f)) :
    (∃ U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m),
      ∀ k f, U (T k f) = S k (U f)) ↔
    ∃ u : V ≃ₗᵢ[ℂ] W, ∀ (k : SU2) (v : V), u (ρ k v) = σ k (u v) := by
  let μ := wignerMassiveMeasure m
  let e : W ≃L[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let _ : SecondCountableTopology W := e.toHomeomorph.secondCountableTopology
  have hInc : Continuous includeSpin := by
    apply continuous_induced_rng.mpr
    have hVal : Continuous (fun g : H => (g.val.val : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact hVal.congr fun g => (hInclude g).symm
  obtain ⟨S', hS', E, _, hE⟩ := wigner_massive_measurable_section_transport hm hOrbit
    b d hb hd hB hD (σ.comp includeSpin) (fun w => (hσ w).comp hInc) S hS
  have hCommon := wigner_same_mass_finite_su2_equivalence_iff hm hOrbit b hb hB includeSpin
    hInclude ρ σ hρ hσ T S' hT hS'
  constructor
  · rintro ⟨U, hU⟩
    apply hCommon.mp
    refine ⟨U.trans E.symm, fun k f => ?_⟩
    apply E.injective
    change E (E.symm (U (T k f))) = E (S' k (E.symm (U f)))
    rw [E.apply_symm_apply, hU, hE, E.apply_symm_apply]
  · intro hFib
    obtain ⟨U, hU⟩ := hCommon.mpr hFib
    refine ⟨U.trans E, fun k f => ?_⟩
    change E (U (T k f)) = S k (E (U f))
    rw [hU, hE]

set_option maxHeartbeats 750000 in
/-- Two future positive-mass Wigner representations with finite-dimensional
SU(2) fibers and independently chosen measurable sections are unitarily
equivalent exactly when their masses agree and their fibers are unitarily
equivalent. -/
theorem wigner_massive_finite_su2_classification_iff {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Spin] [BorelSpace Spin] [DistribMulAction Spin A]
    {m n : ℝ} (hm : 0 < m) (hn : 0 < n) [Nontrivial (Lp V 2 (wignerMassiveMeasure m))]
    (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V)) (σ : SU2 →* (W ≃ₗᵢ[ℂ] W))
    (hρ : ∀ v : V, Continuous fun k : SU2 => ρ k v)
    (hσ : ∀ w : W, Continuous fun k : SU2 => σ k w)
    (T : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp W 2 (wignerMassiveMeasure n) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure n)))
    (hT : wignerMassiveSU2Realizes m ρ T) (hS : wignerMassiveSU2Realizes n σ S) :
    (∃ U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure n),
      ∀ k f, U (T k f) = S k (U f)) ↔
    m = n ∧ ∃ u : V ≃ₗᵢ[ℂ] W, ∀ (k : SU2) (v : V), u (ρ k v) = σ k (u v) := by
  obtain ⟨orbitT, hOrbitT, incT, hIncT, b, hb, hB, hT⟩ := hT
  obtain ⟨orbitS, hOrbitS, incS, hIncS, d, hd, hD, hS⟩ := hS
  by_cases hMass : m = n
  · subst n
    have hOrbit : orbitT = orbitS := MulAction.ext
      (funext fun g => funext fun p => (hOrbitT g p).trans (hOrbitS g p).symm)
    subst orbitS
    letI := orbitT
    have hInc : incT = incS :=
      MonoidHom.ext fun g => Subtype.ext ((hIncT g).trans (hIncS g).symm)
    subst incS
    have hEquiv := wigner_same_mass_finite_su2_equivalence_iff_of_sections
      hm hOrbitT b d hb hd hB hD incT hIncT ρ σ hρ hσ T S hT hS
    exact ⟨fun h => ⟨rfl, hEquiv.mp h⟩, fun h => hEquiv.mpr h.2⟩
  · have hNe := wigner_massive_representations_inequivalent_of_mass_ne hm hn hMass T S
      ⟨orbitT, b, hB, ρ.comp incT, hT⟩ ⟨orbitS, d, hD, σ.comp incS, hS⟩
    exact iff_of_false hNe (fun h => hMass h.1)

end Coelestis.QuantumFieldTheory
