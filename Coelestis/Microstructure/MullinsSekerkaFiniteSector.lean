import Coelestis.Microstructure.MullinsSekerkaOneSided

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
  have hRD : Δ * R ≤ 14 * Γ := by
    have h := (le_div_iff₀ hΔ).mp hR
    nlinarith
  apply Finset.sum_nonpos
  intro m hm
  have hmode : mullinsSekerkaModeGrowth m Δ Γ R M ≤ 0 := by
    by_cases hm0 : m = 0
    · subst hm0
      rw [mullinsSekerkaModeGrowth_factor 0 Δ Γ R M hRpos]
      simp
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      have hfactor := mullinsSekerkaModeFactor_ge_quadrupole m hmpos
      have hcap : ¬ Γ * mullinsSekerkaModeFactor m < Δ * R := by
        intro hstrict
        have h14 : 14 * Γ ≤ Γ * mullinsSekerkaModeFactor m := by
          nlinarith [mul_nonneg hΓ (sub_nonneg.mpr hfactor)]
        linarith
      exact le_of_not_gt fun hpos =>
        hcap ((mullinsSekerkaModeGrowth_pos_iff m Δ Γ R M hmpos hRpos hM).mp hpos)
  exact mul_nonpos_of_nonneg_of_nonpos (ha m hm) hmode

end Coelestis.Microstructure
