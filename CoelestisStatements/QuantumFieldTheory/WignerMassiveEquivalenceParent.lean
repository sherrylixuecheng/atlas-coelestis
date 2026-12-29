import CoelestisStatements.QuantumFieldTheory.WignerMassiveMassEquivalenceParent

/-!
# QF-02 · Unitary equivalence of future massive induced representations

Genuinely different positive masses already give inequivalent representations
on the translation subgroup. At one positive mass, an intertwiner of the
rest fiber actions lifts pointwise to a unitary intertwiner of the
inhomogeneous Wigner actions constructed with the same orbit section.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory MatrixGroups Lorentz
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)

/-- Distinct positive masses give inequivalent Wigner representations.
The two spatial chart actions and little-group fibers may differ. -/
theorem wigner_massive_representations_inequivalent_of_mass_ne {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [DistribMulAction Spin A] {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n)
    [Nontrivial (Lp V 2 (wignerMassiveMeasure m))]
    (T : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp W 2 (wignerMassiveMeasure n) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure n)))
    (hT : ∃ orbit : MulAction Spin V3,
      letI := orbit
      ∃ (b : V3 → Spin) (hb : ∀ p : V3, b p • (0 : V3) = p)
        (ρ : MulAction.stabilizer Spin (0 : V3) →* (V ≃ₗᵢ[ℂ] V)),
        ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
          ⇑(T k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
            (wignerMassivePhasePairing m) (0 : V3) b hb ρ k.left.toAdd k.right (⇑f))
    (hS : ∃ orbit : MulAction Spin V3,
      letI := orbit
      ∃ (b : V3 → Spin) (hb : ∀ p : V3, b p • (0 : V3) = p)
        (ρ : MulAction.stabilizer Spin (0 : V3) →* (W ≃ₗᵢ[ℂ] W)),
        ∀ k (f : Lp W 2 (wignerMassiveMeasure n)),
          ⇑(S k f) =ᵐ[wignerMassiveMeasure n] wignerPoincareMap
            (wignerMassivePhasePairing n) (0 : V3) b hb ρ k.left.toAdd k.right (⇑f)) :
    ¬ ∃ U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure n),
      ∀ k f, U (T k f) = S k (U f) := by
  sorry

/-- An equivalence of the two rest little-group actions, at one positive mass
and a common orbit section, induces a unitary equivalence of the corresponding
spin Poincaré representations. -/
theorem wigner_same_mass_of_fiber_equivalence {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [DistribMulAction Spin A] [MulAction Spin V3] {m : ℝ} (hm : 0 < m)
    (hOrbit : ∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p)
    (b : V3 → Spin) (hb : ∀ p : V3, b p • (0 : V3) = p)
    (ρ : MulAction.stabilizer Spin (0 : V3) →* (V ≃ₗᵢ[ℂ] V))
    (σ : MulAction.stabilizer Spin (0 : V3) →* (W ≃ₗᵢ[ℂ] W))
    (u : V ≃ₗᵢ[ℂ] W)
    (hu : ∀ (k : MulAction.stabilizer Spin (0 : V3)) (v : V), u (ρ k v) = σ k (u v))
    (T : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (S : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp W 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m)))
    (hT : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(T k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hb ρ k.left.toAdd k.right (⇑f))
    (hS : ∀ k (f : Lp W 2 (wignerMassiveMeasure m)),
      ⇑(S k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hb σ k.left.toAdd k.right (⇑f)) :
    ∃ U : Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp W 2 (wignerMassiveMeasure m),
      (∀ f : Lp V 2 (wignerMassiveMeasure m), ⇑(U f) =ᵐ[wignerMassiveMeasure m] fun p => u (f p)) ∧
      ∀ k f, U (T k f) = S k (U f) := by
  sorry

end Coelestis.QuantumFieldTheory
