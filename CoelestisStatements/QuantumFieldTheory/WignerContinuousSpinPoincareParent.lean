import CoelestisStatements.QuantumFieldTheory.WignerContinuousSpinLittleGroupParent

/-!
# QF-02 · Future null induction from a nontrivial translation circle

The circle realization of the physical null little group induces a
strongly continuous spin Poincaré representation on the invariant
nonzero future light cone. The theorem records the concrete Wigner
formula and nontrivial little-group translations.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MatrixGroups Lorentz Lorentz.Vector MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {p : V3 // p ≠ 0}
local notation "Spin" => SL(2, ℂ)
local notation "A" => Lorentz.Vector 3
local notation "ν₀" => weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3)
local notation "F" => Lp ℂ 2 wignerCircleMeasure

/-- The positive-radius circle fiber with nontrivial little-group translations
induces a nonzero strongly continuous representation on the actual null cone. -/
theorem wigner_null_circle_poincare_strongly_continuous
    [MeasurableSpace Spin] [BorelSpace Spin] (r : ℝ) (hr : 0 < r) :
    Nontrivial (Lp F 2 ν₀) ∧
    ∃ translations : DistribMulAction Spin A,
      letI := translations
      (∀ (g : Spin) (a : A), g • a = Lorentz.SL2C.toLorentzGroup g • a) ∧
      ∃ orbit : MulAction Spin X,
        letI := orbit
        (∀ (g : Spin) (p : X), (g • p).val = weinbergWittenMasslessSpatialAction g p.val) ∧
        ∃ (o : X) (b : X → Spin) (hBoost : ∀ p, b p • o = p)
          (ρ : MulAction.stabilizer Spin o →* (F ≃ₗᵢ[ℂ] F)),
          weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1 ∧
          Measurable b ∧
          (∀ v : F, Continuous fun g : MulAction.stabilizer Spin o => ρ g v) ∧
          (∃ g : MulAction.stabilizer Spin o, g.val.val 1 1 = 1 ∧ ρ g ≠ 1) ∧
          let K := Multiplicative A ⋊[wignerTranslationAut A Spin] Spin
          letI : TopologicalSpace K :=
            TopologicalSpace.induced (fun k : K => (k.left.toAdd, k.right)) inferInstance
          ∃ W : K →* (Lp F 2 ν₀ ≃ₗᵢ[ℂ] Lp F 2 ν₀),
            (∀ k (f : Lp F 2 ν₀), ⇑(W k f) =ᵐ[ν₀]
              wignerPoincareMap (fun a x => wignerMassivePhasePairing 0 a x.val)
                o b hBoost ρ k.left.toAdd k.right (⇑f)) ∧
            ∀ f : Lp F 2 ν₀, Continuous fun k : K => W k f := by
  sorry

end Coelestis.QuantumFieldTheory
