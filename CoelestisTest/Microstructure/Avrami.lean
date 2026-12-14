import Coelestis.Microstructure.Avrami

/-!
# Tests for MK-01 · Kolmogorov–Johnson–Mehl–Avrami kinetics

1. **The hypotheses can hold together** (the statements are not vacuous): with `X_ext(t) = t`,
   `Q(t) = exp(−t)` and `X = 1 − Q` the Poisson input holds; `X = 1 − exp(−t)` is continuous and
   solves `dX/dt = (1 − X) · 1` on `(0, 1)` with `X(0) = X_ext(0) = 0`, so the uniqueness theorem
   applies; `X_ext(t) = t → ∞` and the completion theorem gives `X → 1`.
2. **Known answers**: `X_ext = ln 2` gives `X = 1/2`; constant nucleation with `I = 3/π`, `G = 1`
   gives `X_ext(2) = 16`; site saturation with `N₀ = 3/(4π)`, `G = 2` gives `X_ext(1) = 8`; the
   Avrami plot of `1 − exp(−t⁴)` (`K = 1`) at `t = e` is `ln 1 + 4 ln e = 4`.
-/

namespace Coelestis.Microstructure.Test.KJMA

open Real Set Filter Topology Coelestis.Microstructure

/-- Witness for the Poisson input: `X_ext(t) = t`. -/
example : ∀ t, (fun s => 1 - Real.exp (-s)) t = avramiFraction t :=
  kjma_of_poisson (fun s => 1 - Real.exp (-s)) (fun s => Real.exp (-s)) id
    (fun _ => rfl) (fun _ => rfl)

/-- Witness for uniqueness: `X = 1 − exp(−t)`, `X_ext = t` on `[0, 1]`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, avramiFraction (id t) = avramiFraction (id t) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => avramiFraction (id s))
      ((1 - avramiFraction (id t)) * 1) t := fun t => hasDerivAt_avramiFraction (hasDerivAt_id t)
  refine avrami_ode_unique (fun s => avramiFraction (id s)) id (fun _ => 1) ?_ ?_ ?_ ?_ ?_ rfl
  · exact fun t _ => (hd t).continuousAt.continuousWithinAt
  · exact continuousOn_id
  · exact fun t _ => hasDerivAt_id t
  · exact fun t _ => hd t
  · simp [avramiFraction]

/-- Witness for completion: `X_ext(t) = t → ∞` gives `X → 1`. -/
example : Tendsto (fun t => avramiFraction (id t)) atTop (𝓝 1) :=
  tendsto_avramiFraction_one tendsto_id

/-- Known answer: `X_ext = ln 2` gives `X = 1/2`. -/
example : avramiFraction (Real.log 2) = 1 / 2 := by
  rw [avramiFraction, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- Known answer: `X ∈ [0, 1)` at `X_ext = 5`. -/
example : avramiFraction 5 ∈ Ico 0 1 := avramiFraction_mem_Ico (by norm_num)

/-- Known answer: constant nucleation, `I = 3/π`, `G = 1`, `t = 2`: `X_ext = (π/3)(3/π) 2⁴ = 16`. -/
example : extendedVolume 0 (3 / π) 1 2 = 16 := by
  rw [extendedVolume_constant_rate]; field_simp; norm_num

/-- Known answer: site saturation, `N₀ = 3/(4π)`, `G = 2`, `t = 1`: `X_ext = 2³ = 8`. -/
example : extendedVolume (3 / (4 * π)) 0 2 1 = 8 := by
  rw [extendedVolume_site_saturated]; field_simp; norm_num

/-- Known answer: the Avrami plot of `1 − exp(−t⁴)` at `t = e` equals `4`. -/
example : Real.log (-Real.log (1 - avramiLaw 1 4 (Real.exp 1))) = 4 := by
  rw [avrami_plot one_pos (Real.exp_pos 1), Real.log_one, Real.log_exp]; norm_num

/-- Known answer: the exponent-4 law with `I = 3/π`, `G = 1` is `1 − exp(−t⁴)`. -/
example (t : ℝ) : avramiFraction (extendedVolume 0 (3 / π) 1 t) = avramiLaw 1 4 t := by
  rw [avrami_exponent_four]; congr 1; field_simp

end Coelestis.Microstructure.Test.KJMA
