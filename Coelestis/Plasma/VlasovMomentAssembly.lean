import Coelestis.Plasma.VlasovMomentBound

/-! PL-15 assembly: the moment estimate is uniform over the prescribed interval.
-/
set_option autoImplicit false
namespace Coelestis.Plasma

theorem vlasov_moment_uniform_bound
    (m : ℕ) (A T : ℝ) (U U' : ℝ → ℝ) (hm : m ≠ 0)
    (hU : ∀ t ∈ Icc 0 T, 0 < U t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt U (U' t) t)
    (hRate : ∀ t ∈ Icc 0 T, deriv (fun s ↦ U s ^ m) t ≤
      (m : ℝ) * A * U t ^ (m - 1)) :
    ∀ t ∈ Icc 0 T, U t ^ m ≤ (U 0 + A * t) ^ m := by
  intro t ht
  exact vlasov_moment_le_pow_of_rate m A T U U' hm hU hd hRate t ht

end Coelestis.Plasma
