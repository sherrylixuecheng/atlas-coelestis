import CoelestisStatements.QuantumFieldTheory.WignerMassiveSectionClassificationParent
import CoelestisStatements.QuantumFieldTheory.WeinbergWittenHelicityCharacterParent

/-!
# QF-02 · Finite helicity on the future null cone

The physical nonzero null chart carries the invariant spectral measure and
Borel section. Spatial Fourier uniqueness and Haar transport prove
irreducibility of the strongly continuous scalar helicity representation.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MatrixGroups Lorentz Lorentz.Vector MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {p : V3 // p ≠ 0}
local notation "Spin" => SL(2, ℂ)

local notation "A" => Lorentz.Vector 3
local notation "ν₀" => weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3)

/-- The real null four-momentum and its spatial chart obey the actual spin
action from the Weinberg–Witten massless shell. -/
theorem wigner_null_chart_equivariance [MulAction Spin X]
    (hShell : ∀ (g : Spin) (p : X), weinbergWittenMasslessShell (g • p).val =
      weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell p.val) :
    (∀ (g : Spin) (p : X), wignerMassiveMomentum 0 (g • p).val =
      Lorentz.SL2C.toLorentzGroup g • wignerMassiveMomentum 0 p.val) ∧
    ∀ (g : Spin) (p : X), (g • p).val = wignerMassiveSpatialAction 0 g p.val := by
  sorry

/-- Removing the null apex preserves the pushforward of the spectral
measure, and the physical nonzero spin action preserves the subtype measure. -/
theorem wigner_null_cone_measure [MulAction Spin X]
    (hAmbient : ∀ g : Spin, MeasurePreserving (weinbergWittenNonzeroOrbitAct g)
      weinbergWittenMasslessMeasure weinbergWittenMasslessMeasure) :
    let μ := weinbergWittenMasslessMeasure
    let ν := μ.comap (Subtype.val : X → V3)
    MeasurePreserving (Subtype.val : X → V3) ν μ ∧
      ∀ g : Spin, MeasurePreserving (fun x : X => g • x) ν ν := by
  sorry

/-- Spatial characters recover an integrable measurable coefficient on the
nonzero null cone by extending the coefficient by zero at the apex. -/
theorem wigner_null_cone_density_unique (F : X → ℂ) (hMeas : Measurable F)
    (hInt : Integrable F (weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3)))
    (hZero : ∀ t : V3, (∫ p : X, F p * Complex.exp ((⟪p.val, t⟫_ℝ : ℝ) * Complex.I)
        ∂(weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3))) = 0) :
    F =ᵐ[weinbergWittenMasslessMeasure.comap (Subtype.val : X → V3)] 0 := by
  sorry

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
  sorry

end Coelestis.QuantumFieldTheory
