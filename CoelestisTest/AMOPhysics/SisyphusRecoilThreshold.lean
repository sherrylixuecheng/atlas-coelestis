import Coelestis.AMOPhysics.SisyphusRecoilThreshold

set_option autoImplicit false

namespace Coelestis.AMOPhysics

example :
    ((3 / 4 : ℝ) * 1 / 3 + 1 / 6) / (3 / 3) < 3 / 2 ↔
      (1 : ℝ) + 2 * 3 / 9 < 2 * 3 := by
  convert sisyphus_recoil_modified_threshold 1 1 1 3 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 1 <;> norm_num

/-- Known answer at ℏ = k = d = Γ = s = p = 1, R = 3: the threshold side holds,
so D/A = 5/12 lies below ℏΓ/2 = 1/2 (the earlier `R p²/3` would give 7/12). -/
example :
    ((3 / 4 : ℝ) * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 / 1 * 1 + 3 * 1 ^ 2 / 6) / (3 * 1 * 1 ^ 2 * 1 / 1) <
      1 * 1 / 2 :=
  (sisyphus_recoil_modified_threshold 1 1 1 1 1 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example :
    ((3 / 4 : ℝ) * 1 ^ 2 * 1 ^ 2 * 1 ^ 2 / 1 * 1 + 3 * 1 ^ 2 / 6) / (3 * 1 * 1 ^ 2 * 1 / 1) =
      5 / 12 := by
  norm_num

/-- Known answer for the recoil floor: at s = 0 the temperature D/A equals
R p² Γ / (18 ℏ k² d). -/
example (ℏ k d Γ p R : ℝ) (hℏ : 0 < ℏ) (hk : 0 < k) (hd : 0 < d) (hΓ : 0 < Γ) :
    (3 / 4 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * 0 + R * p ^ 2 / 6) / (3 * ℏ * k ^ 2 * d / Γ) =
      R * p ^ 2 * Γ / (18 * ℏ * k ^ 2 * d) := by
  field_simp [hℏ.ne', hk.ne', hd.ne', hΓ.ne']
  ring

end Coelestis.AMOPhysics
