import Coelestis.NuclearPhysics.WeisskopfMultipoleHierarchy

/-! NP-11 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.NuclearPhysics.Test

open scoped Nat

-- Known answer: the E1 coefficient is 2·2/(1·9)·(3/4)² = 1/4.
example : weisskopfElectricReduced 1 1 = 1 / 4 := by
  have h : (2 * 1 + 1)‼ = 3 := by decide
  unfold weisskopfElectricReduced
  rw [h]
  norm_num

-- Known answer: the E2 coefficient is 2·3/(2·225)·(3/5)² = 3/625.
example : weisskopfElectricReduced 2 1 = 3 / 625 := by
  have h : (2 * 2 + 1)‼ = 15 := by decide
  unfold weisskopfElectricReduced
  rw [h]
  norm_num

-- Non-vacuity of the hierarchy at kR = 1.
example : weisskopfElectricReduced 3 1 ≤ (1 / 25) ^ 2 * weisskopfElectricReduced 1 1 := by
  simpa using weisskopf_electric_hierarchy (ℓ := 1) le_rfl 1 2

end Coelestis.NuclearPhysics.Test
