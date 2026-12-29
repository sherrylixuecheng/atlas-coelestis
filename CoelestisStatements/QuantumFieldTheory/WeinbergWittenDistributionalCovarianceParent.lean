import CoelestisStatements.QuantumFieldTheory.WeinbergWittenBochnerPacketsParent
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# QF-22 · From smooth double-packet covariance to a spacelike rank bound

A continuous kernel difference on an open momentum-pair region is
determined by its smooth compactly supported product tests. This
identifies a regular representative of a smeared covariance identity
pointwise on the spacelike region. The axial selection rule and the
transverse boost then give the rank bound from a nonzero continuous
forward component. The momentum arguments label a distribution kernel
on a spectral chart. The construction does not introduce sharp
Hilbert-space momentum eigenvectors.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal ComplexConjugate

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- The defect of a weak identity vanishes on smooth product tests
whose compact product support lies in the prescribed region. -/
def weinbergWittenZeroOnProductTests {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] (μ : Measure V) (D : Set (V × V))
    (K : V × V → ℂ) : Prop :=
  ∀ φ ψ : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) ψ →
    HasCompactSupport φ → HasCompactSupport ψ → (∀ x, 0 ≤ φ x) → (∀ x, 0 ≤ ψ x) →
    tsupport φ ×ˢ tsupport ψ ⊆ D →
    Integrable (fun z => (φ z.1 * ψ z.2) • K z) (μ.prod μ) ∧
      (∫ z, (φ z.1 * ψ z.2) • K z ∂μ.prod μ) = 0

/-- Covariance difference in ket-first, bra-second coordinates.
The bra contributes the complex conjugate of its spectral multiplier,
and the tensor arguments transform by the inverse Lorentz matrix. -/
def weinbergWittenSmearedCovarianceDefect
    {V G : Type*} [Group G] {r : ℕ}
    (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (act : G → V → V) (χ : G → V → ℂ)
    (A : V × V → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (g : G) (w : Fin r → P) (z : V × V) : ℂ :=
  (conj (χ g z.2) * χ g z.1) * A (act g z.1, act g z.2) w -
    A z (fun j => Λ (g⁻¹) *ᵥ w j)

/-- Smooth compactly supported product tests determine the pointwise
value of a continuous defect at an interior momentum pair. -/
theorem weinberg_witten_pointwise_of_smooth_double_packets
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [SFinite μ] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (D : Set (V × V)) (hOpen : IsOpen D) (K : V × V → ℂ) (z : V × V)
    (hz : z ∈ D) (hCont : ContinuousAt K z)
    (hTest : weinbergWittenZeroOnProductTests μ D K) :
    K z = 0 := by
  sorry

/-- If the regular two-momentum kernel satisfies covariance after
smearing away from zero transfer, a nonzero continuous forward
component forces the Weinberg–Witten helicity cutoff. -/
theorem weinberg_witten_rank_bound_of_distributional_covariance
    {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {r : ℕ}
    (μ : Measure V) [SFinite μ] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (m : ℤ) (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ → G) (F : G)
    (hR : ∀ θ, Λ (R θ) = axialPhysicalRotation θ)
    (hRInv : ∀ θ, (R θ)⁻¹ = R (-θ)) (hFlip : Λ F = axialFlip)
    (hBoost : ∀ E v : ℝ, 0 < E → 0 < v → E ^ 2 + v ^ 2 = 1 →
      ∃ g, Λ g = weinbergWittenTransverseBoost E v)
    (mom : V → P) (coord : P → V)
    (hMom : Continuous mom) (hCoord : Function.LeftInverse coord mom)
    (hCoordCont : ContinuousAt coord (weinbergWittenTransverseMomentum 0 1))
    (hRest : ∀ E : ℝ, 0 < E → mom (coord (weinbergWittenAxialMomentum E)) =
      weinbergWittenAxialMomentum E)
    (act : G → V → V) (hAct : ∀ g x, mom (act g x) = Λ g *ᵥ mom x)
    (χ : G → V → ℂ) (hχ : ∀ g x, χ g x ≠ 0)
    (hPolar : ∀ (E : ℝ), 0 < E → ∀ θ,
      χ (R θ) (coord (weinbergWittenAxialMomentum E)) = axialRotationPhase m (θ / 2) ∧
      χ (R θ) (act F (coord (weinbergWittenAxialMomentum E))) =
        axialRotationPhase m (-θ / 2))
    (A : V × V → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (hRegular : ∀ g w (z : V × V), weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
      ContinuousAt (weinbergWittenSmearedCovarianceDefect Λ act χ A g w) z)
    (hSmeared : ∀ g w, weinbergWittenZeroOnProductTests μ
      {z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}
      (weinbergWittenSmearedCovarianceDefect Λ act χ A g w))
    (a : Fin r → Fin 4) (q : ℂ) (hq : q ≠ 0)
    (hForward : let x := coord (weinbergWittenTransverseMomentum 0 1)
      A (x, x) (fun j => axialCircularVector (a j)) = q)
    (hCont : let x := coord (weinbergWittenTransverseMomentum 0 1)
      ContinuousAt (fun z => A z (fun j => axialCircularVector (a j))) (x, x)) :
    (∃ E v : ℕ → ℝ,
      (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, weinbergWittenMinkowskiSquare
        (weinbergWittenTransverseMomentum (-E n) (v n) -
          weinbergWittenTransverseMomentum (E n) (v n)) < 0) ∧
      Tendsto (fun n => A (coord (weinbergWittenTransverseMomentum (E n) (v n)),
        coord (weinbergWittenTransverseMomentum (-E n) (v n)))
          (fun j => axialCircularVector (a j))) atTop (𝓝 q)) ∧ |m| ≤ (r : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
