import CoelestisStatements.Microstructure.MullinsSekerkaOneSided

/-!
# MK-12 · Finite-sector stability below the first capillary threshold

For a finite collection of spherical shape modes, nonnegative modal weights cannot
produce positive linearized growth when the radius is at or below the quadrupole
threshold. This packages the modewise threshold and is a finite-sector consequence,
without claiming completeness of the exterior spectral problem.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- A finite nonnegative combination of one-sided sector growth rates is nonpositive
at or below the first (quadrupole) capillary threshold. -/
theorem mullinsSekerka_finite_sector_nonpositive
    (s : Finset ℕ) (a : ℕ → ℝ) (Δ Γ R M : ℝ)
    (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hRpos : 0 < R) (hR : R ≤ 14 * Γ / Δ) (hM : 0 < M)
    (ha : ∀ m ∈ s, 0 ≤ a m) :
    ∑ m ∈ s, a m * mullinsSekerkaModeGrowth m Δ Γ R M ≤ 0 := by
  sorry

end Coelestis.Microstructure
