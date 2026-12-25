import Coelestis.CriticalPhenomena.MerminWagnerSpinHalfTorusLimsup

/-! CP-91 · Tests for the limit-free spin-half square-torus theorems.

* Non-vacuity: the family hypothesis `S` is met by the genuine spin-½ Heisenberg
  square tori of `square_spin_half_exists`; both theorems apply to that family.
* Known answer: at b = e⁻¹/3 one has −log 3b = 1, so the fixed-field bound reads
  m² ≤ 6βπ².
-/

set_option autoImplicit false
open Filter Topology

namespace Coelestis.CriticalPhenomena

/-- Known answer at b = e⁻¹/3 on the genuine torus family: eventually m² ≤ 6βπ². -/
example (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ n in atTop, (mwSquareMagnetization
      (square_spin_half_exists n β (Real.exp (-1) / 3)).some) ^ 2 ≤ 6 * (β * Real.pi ^ 2) := by
  have hl : -Real.log (3 * (Real.exp (-1) / 3)) = 1 := by
    rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.log_exp]
    norm_num
  filter_upwards [mw_square_spin_half_eventually β (Real.exp (-1) / 3) hβ (by positivity)
    (fun n => ZMod (n + 1) × ZMod (n + 1) → Fin 2)
    (fun n => (square_spin_half_exists n β (Real.exp (-1) / 3)).some)] with n hn
  rwa [hl, mul_one] at hn

/-- The headline applies to the genuine spin-½ square-torus family with no limit
hypothesis. -/
example (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun b => limsup
      (fun n => |mwSquareMagnetization (square_spin_half_exists n β b).some|) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  mw_square_spin_half_zero_field_limsup β hβ (fun n => ZMod (n + 1) × ZMod (n + 1) → Fin 2)
    (fun n b => (square_spin_half_exists n β b).some)

end Coelestis.CriticalPhenomena
