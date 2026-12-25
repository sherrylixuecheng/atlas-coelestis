import CoelestisStatements.RateTheory.InstantonPeriodicGYLimit
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# Global solutions of the Jacobi equation (RT-13)

Theory. The Gel'fand–Yaglom theorems use solutions of the Jacobi equation `m ÿ = W(τ) y` with
prescribed `y(0)`, `ẏ(0)`. For continuous `W` the equation is linear, so its solutions exist on
the whole line. This module proves that and removes the existence hypotheses from the Dirichlet
(`gelfand_yaglom`) and periodic (`periodic_gelfand_yaglom`) theorems.

Setting and assumptions: `m > 0`, `W : ℝ → ℝ` continuous. The equation is written as the
first-order system `jacobiField` for `(y, ẏ) ∈ ℝ × ℝ` (sup norm).

Proof sketch. On `[−T, T]` the field is clipped, `(clip_R ẏ, W(clip_T τ) clip_R y/m)`, which is
globally bounded and Lipschitz, so the Picard–Lindelöf theorem of Mathlib gives a solution on all
of `[−T, T]`. A Gronwall bound (forwards, and backwards after reflecting time) shows that the
solution stays in the ball of radius `R = ‖x₀‖ e^{KT}`, where clipping is inactive, so it solves
the Jacobi system. Solutions for `T = n + 1` agree on overlaps by Mathlib's uniqueness theorem and
are glued into one solution on `ℝ`.

Contents.
* `clip` with `abs_clip_sub_clip`, `abs_clip_le`, `abs_clip_le_self`, `clip_of_abs_le`.
* `jacobi_local_exists`: a solution on `[−T, T]`.
* `jacobi_global_exists`: a solution on `ℝ` of the first-order system.
* `jacobi_solution_exists`: `y`, `ẏ` on `ℝ` with `m ÿ = W y` and any data `y(0) = a`,
  `ẏ(0) = b`.
* `gelfand_yaglom_of_continuous`, `periodic_gelfand_yaglom_of_continuous`: the two
  Gel'fand–Yaglom limits with the solutions constructed rather than assumed.

Not covered: uniqueness on `ℝ` is used only on bounded intervals; dependence on parameters.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Filter Topology Matrix
open scoped NNReal

namespace Coelestis.RateTheory

/-- Clipping to `[−R, R]`. -/
def clip (R x : ℝ) : ℝ := max (-R) (min R x)

theorem abs_clip_sub_clip (R x y : ℝ) : |clip R x - clip R y| ≤ |x - y| := by
  sorry

theorem abs_clip_le_self (R x : ℝ) (hR : 0 ≤ R) : |clip R x| ≤ |x| := by
  sorry

theorem abs_clip_le (R x : ℝ) (hR : 0 ≤ R) : |clip R x| ≤ R := by
  sorry

theorem clip_of_abs_le (R x : ℝ) (hx : |x| ≤ R) : clip R x = x := by
  sorry

/-- The Jacobi equation `m ÿ = W y` as a first-order system for `(y, ẏ)`. -/
noncomputable def jacobiField (m : ℝ) (W : ℝ → ℝ) (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, W t * x.1 / m)

theorem norm_prod_le_of (x : ℝ × ℝ) (r : ℝ) (h1 : |x.1| ≤ r) (h2 : |x.2| ≤ r) : ‖x‖ ≤ r := by
  sorry

theorem abs_fst_le_norm (x : ℝ × ℝ) : |x.1| ≤ ‖x‖ := by
  sorry

theorem abs_snd_le_norm (x : ℝ × ℝ) : |x.2| ≤ ‖x‖ := by
  sorry

/-- Lipschitz bound of the Jacobi field where `|W| ≤ C`. -/
theorem jacobiField_dist_le (m C t : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hC : |W t| ≤ C)
    (x y : ℝ × ℝ) :
    dist (jacobiField m W t x) (jacobiField m W t y) ≤ max 1 (C / m) * dist x y := by
  sorry

/-- **Local existence on `[−T, T]`** for the Jacobi system with continuous `W`. -/
theorem jacobi_local_exists (m : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hW : Continuous W)
    (x₀ : ℝ × ℝ) (T : ℝ) (hT : 0 < T) :
    ∃ α : ℝ → ℝ × ℝ, α 0 = x₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt α (jacobiField m W t (α t)) (Icc (-T) T) t := by
  sorry

/-- **Global existence** for the Jacobi system with continuous `W`. -/
theorem jacobi_global_exists (m : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hW : Continuous W)
    (x₀ : ℝ × ℝ) :
    ∃ α : ℝ → ℝ × ℝ, α 0 = x₀ ∧ ∀ t, HasDerivAt α (jacobiField m W t (α t)) t := by
  sorry

/-- **Solutions of the Jacobi equation** `m ÿ = W y` exist on `ℝ` for every initial data. -/
theorem jacobi_solution_exists (m : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hW : Continuous W)
    (a b : ℝ) :
    ∃ y y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (W t * y t / m) t) ∧
      y 0 = a ∧ y' 0 = b := by
  sorry

/-- **Gel'fand–Yaglom theorem for continuous `W`**, with the Jacobi solution constructed:
there is `y` with `m ÿ = W y`, `y(0) = 0`, `ẏ(0) = 1`, and the Dirichlet determinant ratio
tends to `y(L)/L`. -/
theorem gelfand_yaglom_of_continuous (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) :
    ∃ y y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧ (∀ t, HasDerivAt y' (W t * y t / m) t) ∧
      y 0 = 0 ∧ y' 0 = 1 ∧
      Tendsto (fun N : ℕ => (jacobiMatrix N m (L / (N + 1)) W).det /
        (jacobiMatrix N m (L / (N + 1)) (fun _ => 0)).det) atTop (𝓝 (y L / L)) := by
  sorry

/-- **Periodic Gel'fand–Yaglom theorem for continuous `W`**, with the fundamental solutions
constructed: the normalised periodic determinant tends to `tr M(L) − 2`. -/
theorem periodic_gelfand_yaglom_of_continuous (m L : ℝ) (W : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (hW : Continuous W) :
    ∃ u u' v v' : ℝ → ℝ, (∀ t, HasDerivAt u (u' t) t) ∧
      (∀ t, HasDerivAt u' (W t * u t / m) t) ∧ u 0 = 1 ∧ u' 0 = 0 ∧
      (∀ t, HasDerivAt v (v' t) t) ∧ (∀ t, HasDerivAt v' (W t * v t / m) t) ∧
      v 0 = 0 ∧ v' 0 = 1 ∧
      Tendsto (fun N : ℕ => (((L / (N + 3)) ^ 2 / m) ^ (N + 3) *
        (periodicJacobiMatrix (N + 3) m (L / (N + 3)) W).det)) atTop
        (𝓝 ((monodromy u u' v v' L).trace - 2)) := by
  sorry

end Coelestis.RateTheory
