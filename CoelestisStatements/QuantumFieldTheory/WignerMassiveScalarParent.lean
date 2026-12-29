import CoelestisStatements.QuantumFieldTheory.WignerMassiveScalarIrreducibilityParent

/-!
# QF-02 · The irreducible scalar representation on the future massive shell

For strictly positive mass, the Hilbert space for the invariant shell
measure is nonzero. The physical scalar induced representation on this
space is strongly continuous and irreducible. The construction uses
the actual spin action and the trivial SU(2) fiber representation.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Matrix MatrixGroups Lorentz Lorentz.Vector
open scoped InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)
local notation "SU2" => (specialUnitaryGroup (Fin 2) ℂ)


/-- The scalar future massive Wigner formula realizes a strongly continuous
irreducible representation on the nonzero Hilbert space of shell states. -/
theorem wigner_massive_scalar_poincare_irreducible
    [MeasurableSpace Spin] [BorelSpace Spin] [MeasurableSpace SU2] [BorelSpace SU2]
    {m : ℝ} (hm : 0 < m) :
    Nontrivial (Lp ℂ 2 (wignerMassiveMeasure m)) ∧
    ∃ translations : DistribMulAction Spin A,
      letI := translations
      (∀ (g : Spin) (a : A), g • a = Lorentz.SL2C.toLorentzGroup g • a) ∧
      ∃ orbit : MulAction Spin V3,
        letI := orbit
        (∀ (g : Spin) (p : V3), g • p = wignerMassiveSpatialAction m g p) ∧
        ∃ (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p),
          Continuous b ∧ (∀ p : V3, (b p).val = wignerMassiveBoostMatrix m p) ∧
          let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
          letI : TopologicalSpace K :=
            TopologicalSpace.induced (fun g : K => (g.left.toAdd, g.right)) inferInstance
          ∃ W : K →* (Lp ℂ 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (wignerMassiveMeasure m)),
            (∀ k (f : Lp ℂ 2 (wignerMassiveMeasure m)),
              ⇑(W k f) =ᵐ[wignerMassiveMeasure m]
                wignerPoincareMap (wignerMassivePhasePairing m) (0 : V3) b hBoost
                  1 k.left.toAdd k.right (⇑f)) ∧
            (∀ f : Lp ℂ 2 (wignerMassiveMeasure m), Continuous (fun k : K => W k f)) ∧
            ∀ P : Submodule ℂ (Lp ℂ 2 (wignerMassiveMeasure m)),
              IsClosed (P : Set (Lp ℂ 2 (wignerMassiveMeasure m))) →
              (∀ k (f : Lp ℂ 2 (wignerMassiveMeasure m)), f ∈ P → W k f ∈ P) →
              P = ⊥ ∨ P = ⊤ := by
  sorry

end Coelestis.QuantumFieldTheory
