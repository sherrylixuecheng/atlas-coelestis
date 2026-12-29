import CoelestisStatements.QuantumFieldTheory.WignerMassiveFiberNecessityParent
import CoelestisStatements.QuantumFieldTheory.WignerSectionLpEquivalence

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
  sorry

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
  sorry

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
  sorry

end Coelestis.QuantumFieldTheory
