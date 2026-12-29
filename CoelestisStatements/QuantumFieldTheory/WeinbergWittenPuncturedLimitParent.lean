import CoelestisStatements.QuantumFieldTheory.WeinbergWittenSpectralGeneratorsParent

/-!
# QF-22 · Rank bound from the punctured spacelike forward limit

Only the regular kernel on the open spacelike-transfer region enters
the weak covariance and the forward limit. The argument extends one
component privately across the complement so the spectral selection
and boost theorem applies. This extension places no condition on the
physical kernel at zero transfer.

For a conserved vector current the nonzero limit is its particle
charge in the chosen normalization. For a stress tensor it is the
corresponding four-momentum component, for example the positive
energy. Those identifications are physical inputs to this route.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- Weak Lorentz covariance of a regular spectral kernel on spacelike
transfers and a nonzero forward limit taken within that region suffice
for the rank bound. The original kernel has no required diagonal value. -/
theorem weinberg_witten_rank_bound_of_punctured_spectral_limit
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
    (hSpacelike : ∀ g (z : V × V),
      weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
      weinbergWittenMinkowskiSquare (mom (act g z.2) - mom (act g z.1)) < 0)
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
    (hPunctured : let x := coord (weinbergWittenTransverseMomentum 0 1)
      Tendsto (fun z => A z (fun j => axialCircularVector (a j)))
        (𝓝[{z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}] (x, x))
        (𝓝 q)) :
    |m| ≤ (r : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
