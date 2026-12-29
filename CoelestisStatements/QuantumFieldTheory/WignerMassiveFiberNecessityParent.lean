import CoelestisStatements.QuantumFieldTheory.WignerUnitaryFiberFieldParent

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
  sorry

local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)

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
  sorry

end Coelestis.QuantumFieldTheory
