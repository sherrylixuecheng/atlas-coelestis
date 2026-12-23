import CoelestisStatements.Microstructure.MullinsSekerkaFiniteSector

/-!
# MK-12 · Strict finite-sector decay below the quadrupole threshold

If every occupied finite-sector mode is positive and has positive weight, then a
radius strictly below the first capillary threshold gives a strictly negative
weighted growth sum.  This is a finite-sector sharpening of the nonpositivity
assembly and does not assert spectral completeness.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

theorem mullinsSekerka_finite_sector_strict_negative
    (s : Finset ℕ) (a : ℕ → ℝ) (Δ Γ R M : ℝ)
    (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hRpos : 0 < R) (hR : R < 14 * Γ / Δ) (hM : 0 < M)
    (hs : s.Nonempty) (hpos : ∀ m ∈ s, 0 < m) (ha : ∀ m ∈ s, 0 < a m) :
    ∑ m ∈ s, a m * mullinsSekerkaModeGrowth m Δ Γ R M < 0 := by
  sorry

end Coelestis.Microstructure
