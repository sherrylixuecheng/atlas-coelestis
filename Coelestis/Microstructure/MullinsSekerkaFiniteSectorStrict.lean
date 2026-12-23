import Coelestis.Microstructure.MullinsSekerkaFiniteSector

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
  have hRD : Δ * R < 14 * Γ := by
    have h := (lt_div_iff₀ hΔ).mp hR
    nlinarith
  have hterm : ∀ m ∈ s, a m * mullinsSekerkaModeGrowth m Δ Γ R M < 0 := by
    intro m hm
    have hmpos := hpos m hm
    have hg : mullinsSekerkaModeGrowth m Δ Γ R M < 0 := by
      rw [mullinsSekerkaModeGrowth_factor m Δ Γ R M hRpos]
      have hscale : 0 < M * (m : ℝ) / R ^ 3 := by positivity
      have hfac : 14 ≤ mullinsSekerkaModeFactor m :=
        mullinsSekerkaModeFactor_ge_quadrupole m hmpos
      have hneg : Δ * R - Γ * mullinsSekerkaModeFactor m < 0 := by
        nlinarith [mul_nonneg hΓ (sub_nonneg.mpr hfac)]
      exact mul_neg_of_pos_of_neg hscale hneg
    exact mul_neg_of_pos_of_neg (ha m hm) hg
  have hlt := Finset.sum_lt_sum_of_nonempty (g := fun _ => (0 : ℝ)) hs hterm
  simpa using hlt

end Coelestis.Microstructure
