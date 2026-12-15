/-
# Dynamic fracture of the harmonic (linear elastic) bar

Material: `σ(ε) = E ε`, `W(ε) = E ε² / 2`, wave speed `c` with `E = ρ c²`.

* `harmonic_energyBalance`: mechanical energy leaves the bar at the rate `G v`.
* `harmonic_tipEnergyRelease`: `G(v) = (E ε₀²/2) (c - v)/(c + v)`.
* `harmonic_crack_speed`: `G(v) = Γ` has a solution `0 ≤ v < c` iff `Γ ≤ E ε₀²/2`
  (Griffith initiation), and then `v = c (G₀ - Γ)/(G₀ + Γ)` with `G₀ = E ε₀²/2`.
  In particular the crack is always subsonic.
-/
import LatticeFracture.Fracture.Hellan

namespace LatticeFracture

variable {E ρ c v ε₀ Γ : ℝ}

/-- Energy balance of Hellan's solution in the harmonic bar. -/
theorem harmonic_energyBalance (hcv : c + v ≠ 0) (hE : E = ρ * c ^ 2) (L t : ℝ) :
    HasDerivAt (fun s => windowEnergy ρ (fun ε => E / 2 * ε ^ 2) ε₀ c v L s)
      (-(tipEnergyRelease ρ (fun ε => E / 2 * ε ^ 2) (fun ε => E * ε) v (tipStrain ε₀ c v) * v))
      t := by
  refine windowEnergy_hasDerivAt hcv ?_ ?_ L t
  · rw [hE]; ring
  · ring

/-- Dynamic energy release rate of the harmonic bar:
`G(v) = (E ε₀² / 2) (c - v)/(c + v)`. -/
theorem harmonic_tipEnergyRelease (hcv : c + v ≠ 0) (hE : E = ρ * c ^ 2) :
    tipEnergyRelease ρ (fun ε => E / 2 * ε ^ 2) (fun ε => E * ε) v (tipStrain ε₀ c v)
      = E / 2 * ε₀ ^ 2 * (c - v) / (c + v) := by
  have h := tipEnergyRelease_affine (ρ := ρ) (c := c) (v := v) (ε₀ := ε₀) (E := E) (s₀ := 0)
    (w₀ := 0) (W := fun ε => E / 2 * ε ^ 2) (σ := fun ε => E * ε) hcv hE (by ring) (by ring)
  rw [h, sub_zero]

/-- **Crack initiation and crack speed in the harmonic bar.**  A steady crack speed
`0 ≤ v < c` satisfying the energy criterion `G(v) = Γ` exists iff the static energy release
rate `G₀ = E ε₀²/2` reaches the fracture energy `Γ`; the speed is then uniquely
`v = c (G₀ - Γ)/(G₀ + Γ)`. -/
theorem harmonic_crack_speed (hc : 0 < c) (hE : E = ρ * c ^ 2) (hG : 0 < E / 2 * ε₀ ^ 2)
    (hΓ : 0 < Γ) :
    (0 ≤ v ∧ v < c ∧
        tipEnergyRelease ρ (fun ε => E / 2 * ε ^ 2) (fun ε => E * ε) v (tipStrain ε₀ c v) = Γ)
      ↔ (Γ ≤ E / 2 * ε₀ ^ 2 ∧ v = c * (E / 2 * ε₀ ^ 2 - Γ) / (E / 2 * ε₀ ^ 2 + Γ)) := by
  rw [← speed_eq_iff hc hG hΓ]
  constructor
  · rintro ⟨h0, h1, h⟩
    rw [harmonic_tipEnergyRelease (by linarith) hE] at h
    exact ⟨h0, h1, h⟩
  · rintro ⟨h0, h1, h⟩
    rw [harmonic_tipEnergyRelease (by linarith) hE]
    exact ⟨h0, h1, h⟩

/-- **Griffith initiation.**  A running crack exists iff `Γ ≤ E ε₀² / 2`. -/
theorem harmonic_initiation (hc : 0 < c) (hE : E = ρ * c ^ 2) (hG : 0 < E / 2 * ε₀ ^ 2)
    (hΓ : 0 < Γ) :
    (∃ v, 0 ≤ v ∧ v < c ∧
        tipEnergyRelease ρ (fun ε => E / 2 * ε ^ 2) (fun ε => E * ε) v (tipStrain ε₀ c v) = Γ)
      ↔ Γ ≤ E / 2 * ε₀ ^ 2 := by
  constructor
  · rintro ⟨v, hv⟩
    exact ((harmonic_crack_speed hc hE hG hΓ).mp hv).1
  · intro h
    exact ⟨_, (harmonic_crack_speed hc hE hG hΓ).mpr ⟨h, rfl⟩⟩

end LatticeFracture
