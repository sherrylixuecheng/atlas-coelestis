import BoltzmannGaussian.WindingCorrection
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Abstract Gaussian-envelope consequence

This file formalizes the final real-variable implication from an eventual mild lower
bound to the non-improvability of the quadratic Gaussian exponent. The construction of
the lower bound along Boltzmann characteristics remains an external analytic input.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- An eventual lower bound by a Gaussian with a subquadratic loss forces every
slightly weaker normalized exponent lower bound eventually. This is the filter-level
form of the `liminf ≥ -a` conclusion used in Paper A. -/
theorem gaussianLowerBoundForcesExponent
    {F : ℝ → ℝ} {a b c p : ℝ} (hp : p < 2)
    (hF : ∀ᶠ x : ℝ in atTop,
      Real.exp (c - a * x ^ (2 : ℝ) - b * x ^ p) ≤ F x)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, -a - η ≤ Real.log (F x) / x ^ (2 : ℝ) := by
  have hlimit := normalizedGaussianLowerExponent (a := a) (b := b) (c := c) hp
  have hnear : ∀ᶠ x : ℝ in atTop,
      -a - η < (c - a * x ^ (2 : ℝ) - b * x ^ p) / x ^ (2 : ℝ) :=
    hlimit.eventually (Ioi_mem_nhds (sub_lt_self (-a) hη))
  filter_upwards [hF, hnear, eventually_gt_atTop (0 : ℝ)] with x hxF hxnear hx
  let q := c - a * x ^ (2 : ℝ) - b * x ^ p
  have hlog : q ≤ Real.log (F x) := by
    have := Real.log_le_log (Real.exp_pos q) hxF
    simpa [q] using this
  have hx2 : 0 < x ^ (2 : ℝ) := Real.rpow_pos_of_pos hx _
  have hdiv : q / x ^ (2 : ℝ) ≤ Real.log (F x) / x ^ (2 : ℝ) :=
    (div_le_div_iff_of_pos_right hx2).mpr hlog
  exact (le_of_lt hxnear).trans hdiv

/-- Sequence form of the Gaussian-envelope implication. It applies directly when `G m`
is the positive essential supremum on the `m`-th transported product neighborhood. -/
theorem transportedGaussianExponentEventually {r G : ℕ → ℝ} {a b c p : ℝ}
    (hr : Tendsto r atTop atTop) (hp : p < 2)
    (hG : ∀ᶠ m : ℕ in atTop,
      Real.exp (c - a * r m ^ (2 : ℝ) - b * r m ^ p) ≤ G m)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      -a - η ≤ Real.log (G m) / r m ^ (2 : ℝ) := by
  have hlimit := (normalizedGaussianLowerExponent
    (a := a) (b := b) (c := c) hp).comp hr
  have hnear : ∀ᶠ m : ℕ in atTop,
      -a - η < (c - a * r m ^ (2 : ℝ) - b * r m ^ p) / r m ^ (2 : ℝ) :=
    hlimit.eventually (Ioi_mem_nhds (sub_lt_self (-a) hη))
  have hrpos : ∀ᶠ m : ℕ in atTop, 0 < r m := hr.eventually (eventually_gt_atTop 0)
  filter_upwards [hG, hnear, hrpos] with m hmG hmnear hmpos
  let q := c - a * r m ^ (2 : ℝ) - b * r m ^ p
  have hlog : q ≤ Real.log (G m) := by
    have := Real.log_le_log (Real.exp_pos q) hmG
    simpa [q] using this
  have hr2 : 0 < r m ^ (2 : ℝ) := Real.rpow_pos_of_pos hmpos _
  exact (le_of_lt hmnear).trans ((div_le_div_iff_of_pos_right hr2).mpr hlog)

/-- Exact real `liminf` form of the abstract transported Gaussian-envelope theorem.
The eventual upper bound is the mild boundedness input ensuring that the real-valued
conditional liminf is in its nondegenerate regime. -/
theorem transportedGaussianExponentLiminf {r G : ℕ → ℝ} {a b c p : ℝ}
    (hr : Tendsto r atTop atTop) (hp : p < 2)
    (hG : ∀ᶠ m : ℕ in atTop,
      Real.exp (c - a * r m ^ (2 : ℝ) - b * r m ^ p) ≤ G m)
    (hupper : ∃ B : ℝ, ∀ᶠ m : ℕ in atTop,
      Real.log (G m) / r m ^ (2 : ℝ) ≤ B) :
    -a ≤ liminf (fun m => Real.log (G m) / r m ^ (2 : ℝ)) atTop := by
  let u : ℕ → ℝ := fun m => Real.log (G m) / r m ^ (2 : ℝ)
  have hlower : ∀ᶠ m : ℕ in atTop, -a - 1 ≤ u m := by
    exact transportedGaussianExponentEventually hr hp hG one_pos
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) u := ⟨-a - 1, hlower⟩
  obtain ⟨B, hB⟩ := hupper
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) u :=
    isCoboundedUnder_ge_of_eventually_le atTop hB
  rw [le_liminf_iff' hcob hbdd]
  intro y hy
  have heta : 0 < (-a - y) / 2 := by linarith
  have hevent := transportedGaussianExponentEventually hr hp hG heta
  filter_upwards [hevent] with m hm
  change y ≤ u m
  change -a - ((-a - y) / 2) ≤ u m at hm
  linarith

end BoltzmannGaussian
