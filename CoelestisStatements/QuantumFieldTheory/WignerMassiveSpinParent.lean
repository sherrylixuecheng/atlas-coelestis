import CoelestisStatements.QuantumFieldTheory.WignerMassiveFiberIrreducibilityParent

/-!
# QF-02 · Irreducible massive spin Poincaré induction

A nonzero complex Hilbert fiber with a strongly continuous irreducible
SU(2) action gives a nonzero, strongly continuous irreducible induced
representation on the actual future massive shell, with the standard
boost and invariant measure of the preceding construction.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Matrix MatrixGroups Lorentz
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)
local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)


/-- A nonzero strongly continuous irreducible SU(2) fiber induces the actual
strongly continuous irreducible spin Poincaré representation on the future
shell of every positive mass. -/
theorem wigner_massive_spin_poincare_irreducible {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [MeasurableSpace Spin] [BorelSpace Spin] [MeasurableSpace SU2] [BorelSpace SU2]
    {m : ℝ} (hm : 0 < m) (ρ : SU2 →* (V ≃ₗᵢ[ℂ] V))
    (hFiberContinuous : ∀ v : V, Continuous (fun k : SU2 => ρ k v))
    (hIrred : wignerFiberIrreducible ρ) :
    Nontrivial (Lp V 2 (wignerMassiveMeasure m)) ∧
    ∃ translations : DistribMulAction Spin A,
      letI := translations
      (∀ (g : Spin) (a : A), g • a = Lorentz.SL2C.toLorentzGroup g • a) ∧
      ∃ orbit : MulAction Spin V3,
        letI := orbit
        (∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p) ∧
        ∃ (includeSpin : MulAction.stabilizer Spin (0 : V3) →* SU2)
          (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p),
          (∀ g : MulAction.stabilizer Spin (0 : V3), (includeSpin g).val = g.val.val) ∧
          Continuous b ∧ (∀ p : V3, (b p).val = wignerMassiveBoostMatrix m p) ∧
          let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
          letI : TopologicalSpace K :=
            TopologicalSpace.induced (fun g : K => (g.left.toAdd, g.right)) inferInstance
          ∃! W : K →* (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)),
            (∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
              ⇑(W k f) =ᵐ[wignerMassiveMeasure m]
                wignerPoincareMap (wignerMassivePhasePairing m) (0 : V3) b hBoost
                  (ρ.comp includeSpin) k.left.toAdd k.right (⇑f)) ∧
            (∀ f : Lp V 2 (wignerMassiveMeasure m), Continuous (fun k : K => W k f)) ∧
            wignerFiberIrreducible W := by
  sorry

end Coelestis.QuantumFieldTheory
