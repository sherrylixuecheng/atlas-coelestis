import Coelestis.Microstructure.MullinsSekerkaFiniteSector

/-!
# MK-12 · Finite-sector instability above the first capillary threshold

The one-sided mode theorem gives an actual finite-sector witness above the
quadrupole threshold.  A singleton sector with positive weight is already a
nonzero finite perturbation, so the instability is not merely existential over
an unrestricted spectral family.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

theorem mullinsSekerka_singleton_sector_positive
    (a : ℕ → ℝ) (Δ Γ R M : ℝ)
    (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 14 * Γ / Δ < R) (hM : 0 < M)
    (ha : 0 < a 1) :
    ∃ s : Finset ℕ,
      s = {1} ∧
      0 < ∑ m in s, a m * mullinsSekerkaModeGrowth m Δ Γ R M := by
  have hcrit : Γ * mullinsSekerkaModeFactor 1 < Δ * R := by
    norm_num [mullinsSekerkaModeFactor]
    have h := (lt_div_iff₀ hΔ).mp hR
    linarith
  have hg : 0 < mullinsSekerkaModeGrowth 1 Δ Γ R M :=
    (mullinsSekerkaModeGrowth_pos_iff 1 Δ Γ R M (by norm_num) (by linarith) hM).mpr hcrit
  refine ⟨{1}, rfl, ?_⟩
  simpa using mul_pos ha hg

end Coelestis.Microstructure
