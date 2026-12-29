import CoelestisShared.Graetz.HilbertSchmidt
import Coelestis.ChemicalEngineering.GraetzSeriesNusselt

/-!
# CE-10 · Hilbert–Schmidt bound for the Graetz eigenvalues: `∑ 1/qₖ² ≤ 1`

Theory. The radial Graetz eigenproblem `(r R')' = −q r (1 − r²) R`, regular at the axis,
`R(1) = 0`. Its inverse is the integral operator with the symmetric logarithmic kernel
`k(r,s) = −log max(r,s)` against the weight `w(s) = s (1 − s²)`. Each regular mode satisfies
`∫₀¹ w(s) k(r,s) R(s) ds = R(r) / q` (`graetz_mode_kernel_identity`, proved by integrating the
flux from the axis and integrating by parts; no Fubini is needed).

Hilbert–Schmidt argument. For fixed `r ∈ (0,1]`, Bessel's inequality in the weighted inner
product (`graetz_weighted_bessel`, proved from `0 ≤ ∫ w (g − ∑ aₖ eₖ)²` and orthogonality of
distinct modes) applied to `g = k(r,·)` gives `∑ R_q(r)² / (q² ‖R_q‖²) ≤ ∫ w k(r,·)² ≤ 4`,
using `log² m ≤ 4/m` on `(0,1]`. Integrating against `w(r)` gives, for every finite set of
distinct Graetz eigenvalues, `∑ 1/q² ≤ 1` (`graetz_inv_sq_sum_le`).

Consequences. For any injective family of eigenvalues `∑ 1/qᵢ²` converges and `∑ e^{−qᵢ z}`
converges for every `z > 0`; there are at most `Q²` eigenvalues not exceeding `Q`, so the
eigenvalues have no finite accumulation point and the eigenvalues below any bound form a
finite set; each normalized mode satisfies `R_q(r)² ≤ 4 q² ‖R_q‖²` on `(0,1]`.

Setting and assumptions: eigenvalues are the zeros of the wall value `Y(1; q)` of the CE-16
series, with profiles `graetzMode q`. No hypothesis beyond the eigenvalue equation.

Not covered: completeness of the modes (the Hilbert–Schmidt identity with equality), existence
of infinitely many eigenvalues, the bounds on the slopes outside `[0,1]` that the majorants of
CE-10.6/CE-10.8 also require, and Sturm oscillation (zero counting).

Catalogue id: CE-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.ChemicalEngineering

/-- Distinct Graetz eigenvalues are square-summably sparse: `∑ 1/qᵢ²` converges. -/
theorem graetz_eigenvalue_summable_inv_sq {ι : Type*} (q : ι → ℝ) (hInj : Function.Injective q)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) : Summable fun i => (q i ^ 2)⁻¹ := by
  classical
  refine summable_of_sum_le (c := 1) (fun i => inv_nonneg.2 (sq_nonneg _)) fun u => ?_
  rw [← Finset.sum_image (f := fun x : ℝ => (x ^ 2)⁻¹) (fun x _ y _ h => hInj h)]
  exact graetz_inv_sq_sum_le _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hWall i

/-- For `z > 0` the exponentials `e^{−qᵢ z}` of distinct eigenvalues are summable. -/
theorem graetz_eigenvalue_exp_summable {ι : Type*} (q : ι → ℝ) (hInj : Function.Injective q)
    (hWall : ∀ i, graetzSeries (q i) 1 = 0) {z : ℝ} (hz : 0 < z) :
    Summable fun i => Real.exp (-(q i * z)) := by
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) (fun i => ?_)
    ((graetz_eigenvalue_summable_inv_sq q hInj hWall).mul_left (2 / z ^ 2))
  have hq : 0 < q i := by linarith [graetz_series_eigenvalue_gt (q i) (hWall i)]
  have hx : 0 < q i * z := mul_pos hq hz
  have hexp := Real.quadratic_le_exp_of_nonneg hx.le
  have hE : (q i * z) ^ 2 / 2 ≤ Real.exp (q i * z) := by nlinarith
  rw [Real.exp_neg]
  have hpos : 0 < (q i * z) ^ 2 := by positivity
  calc (Real.exp (q i * z))⁻¹ ≤ ((q i * z) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hE
    _ = 2 / z ^ 2 * (q i ^ 2)⁻¹ := by field_simp

/-- Sup bound of a mode by its weighted norm: `R_q(r)² ≤ 4 q² ‖R_q‖²` on `(0,1]`. -/
theorem graetz_mode_sq_le (q : ℝ) (hWall : graetzSeries q 1 = 0) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    graetzMode q r ^ 2 ≤
      4 * q ^ 2 * ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 := by
  have h := graetz_pointwise_bessel {q} (by simpa using hWall) hr
  rw [Finset.sum_singleton] at h
  have hq0 : q ≠ 0 := by linarith [graetz_series_eigenvalue_gt q hWall]
  have hD : 0 < q ^ 2 * ∫ s in (0 : ℝ)..1, graetzRadialWeight s * graetzMode q s ^ 2 :=
    mul_pos (by positivity) (graetz_mode_norm_pos q)
  rw [div_le_iff₀ hD] at h
  linarith

end Coelestis.ChemicalEngineering
