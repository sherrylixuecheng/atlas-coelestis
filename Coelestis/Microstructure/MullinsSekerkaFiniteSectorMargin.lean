import Coelestis.Microstructure.MullinsSekerkaFiniteSectorStrict

/-!
# MK-12 · Quantitative finite-sector margin below threshold

A radius separated from the quadrupole threshold by `ε` gives a uniform
negative margin for every occupied positive mode.  The result is finite-sector
and keeps the mode weights explicit.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

 theorem mullinsSekerka_finite_sector_margin
    (s : Finset ℕ) (a : ℕ → ℝ) (Δ Γ R M ε : ℝ)
    (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : R ≤ 14 * Γ / Δ - ε)
    (hM : 0 < M) (hε : 0 < ε) (hs : s.Nonempty)
    (hpos : ∀ m ∈ s, 0 < m) (ha : ∀ m ∈ s, 0 < a m) :
    ∑ m in s, a m * mullinsSekerkaModeGrowth m Δ Γ R M ≤
      -(M * Δ * ε / R ^ 3) * ∑ m in s, a m * (m : ℝ) := by
  have hRpos : 0 < R := by
    have h0 := hR
    have : 0 ≤ 14 * Γ / Δ - ε := by
      by_contra hn
      have : 14 * Γ / Δ - ε < 0 := lt_of_not_ge hn
      nlinarith [hΔ, hΓ]
    linarith
  have hRD : Δ * R ≤ 14 * Γ - Δ * ε := by
    have h := (le_div_iff₀ hΔ).mp hR
    nlinarith
  have hterm : ∀ m ∈ s,
      a m * mullinsSekerkaModeGrowth m Δ Γ R M ≤
        -(M * Δ * ε / R ^ 3) * (a m * (m : ℝ)) := by
    intro m hm
    have hmpos := hpos m hm
    have hfactor := mullinsSekerkaModeFactor_ge_quadrupole m hmpos
    rw [mullinsSekerkaModeGrowth_factor m Δ Γ R M hRpos]
    have hscale : 0 ≤ M * (m : ℝ) / R ^ 3 := by positivity
    have hfac : 14 * Γ ≤ Γ * mullinsSekerkaModeFactor m := by
      nlinarith [mul_nonneg hΓ (sub_nonneg.mpr hfactor)]
    have hbracket : Δ * R - Γ * mullinsSekerkaModeFactor m ≤ -Δ * ε := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbracket hscale
    nlinarith
  calc
    ∑ m in s, a m * mullinsSekerkaModeGrowth m Δ Γ R M
        ≤ ∑ m in s, (-(M * Δ * ε / R ^ 3) * (a m * (m : ℝ))) :=
      Finset.sum_le_sum hterm
    _ = -(M * Δ * ε / R ^ 3) * ∑ m in s, a m * (m : ℝ) := by
      rw [Finset.mul_sum]

end Coelestis.Microstructure
