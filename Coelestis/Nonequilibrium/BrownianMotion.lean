import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# NE-02 · Einstein theory of Brownian motion (proof)

Proofs of the statements in `CoelestisStatements/Nonequilibrium/BrownianMotion.lean`, under the
same names. Catalogue id NE-02.

**Proof sketch.** The one-dimensional kernel is Mathlib's Gaussian density
`gaussianPDFReal 0 (2Dt)` (mean `0`, variance `2Dt`). Normalization is
`integral_gaussianPDFReal_eq_one`; the mean and second moment come from Mathlib's
`integral_id_gaussianReal` and `variance_fun_id_gaussianReal` through
`integral_gaussianReal_eq_integral_smul` (for a mean-zero law the variance is the second moment).
The diffusion equation is a direct computation: `∂ₓ p = −x/(2Dt) · p`,
`∂ₓ² p = (x²/(4D²t²) − 1/(2Dt)) · p` and `∂ₜ p = (x²/(4Dt²) − 1/(2t)) · p = D ∂ₓ² p`.
In `d` dimensions `‖r‖² = Σᵢ rᵢ²` makes the kernel a product of one-dimensional kernels; after
the measure-preserving identification of `EuclideanSpace ℝ (Fin d)` with `Fin d → ℝ`, Fubini
for products (`integral_fintype_prod_volume_eq_prod`) gives mass `1` and, axis by axis,
`⟨‖r‖²⟩ = Σᵢ ⟨rᵢ²⟩ = d · 2Dt`.
-/

namespace Coelestis.Nonequilibrium

open Real MeasureTheory ProbabilityTheory

/-- The one-dimensional diffusion (heat) kernel
`p(x, t) = exp(−x² / (4 D t)) / √(4 π D t)`: the probability density of the displacement `x` of a
Brownian particle with diffusion coefficient `D` after time `t`, started at the origin. -/
noncomputable def heatKernel (D t x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (4 * D * t)) / Real.sqrt (4 * π * D * t)

/-- The `d`-dimensional diffusion kernel
`p(r, t) = exp(−‖r‖² / (4 D t)) / (4 π D t)^{d/2}` on Euclidean space `ℝ^d` (written with
`(√(4 π D t))^d`). For `d = 3` this is the density of the displacement of a Brownian particle in
space. -/
noncomputable def heatKernelEuclid (d : ℕ) (D t : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖r‖ ^ 2 / (4 * D * t)) / Real.sqrt (4 * π * D * t) ^ d

private lemma heatKernel_eq_gaussianPDFReal {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    heatKernel D t = gaussianPDFReal 0 (Real.toNNReal (2 * D * t)) := by
  funext x
  have h : ((Real.toNNReal (2 * D * t) : NNReal) : ℝ) = 2 * D * t :=
    Real.coe_toNNReal _ (by positivity)
  rw [gaussianPDFReal, h, heatKernel, div_eq_inv_mul, sub_zero]
  congr 2
  · ring_nf
  · ring_nf

private lemma var_ne_zero {D t : ℝ} (hD : 0 < D) (ht : 0 < t) : Real.toNNReal (2 * D * t) ≠ 0 := by
  simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity

/-- The diffusion kernel is a strictly positive function. -/
theorem heatKernel_pos {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) : 0 < heatKernel D t x := by
  unfold heatKernel; have : 0 < 4 * π * D * t := by positivity
  positivity

theorem heatKernel_integral {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x, heatKernel D t x = 1 := by
  rw [heatKernel_eq_gaussianPDFReal hD ht]
  exact integral_gaussianPDFReal_eq_one 0 (var_ne_zero hD ht)

theorem heatKernel_mean {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x, x * heatKernel D t x = 0 := by
  have := integral_gaussianReal_eq_integral_smul (μ := 0) (f := fun x : ℝ => x) (var_ne_zero hD ht)
  rw [heatKernel_eq_gaussianPDFReal hD ht]
  simp only [smul_eq_mul] at this
  simp_rw [mul_comm _ (gaussianPDFReal _ _ _)]
  rw [← this]
  simp

theorem heatKernel_msd {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x, x ^ 2 * heatKernel D t x = 2 * D * t := by
  have := integral_gaussianReal_eq_integral_smul (μ := 0) (f := fun x : ℝ => x ^ 2)
    (var_ne_zero hD ht)
  rw [heatKernel_eq_gaussianPDFReal hD ht]
  simp only [smul_eq_mul] at this
  simp_rw [mul_comm _ (gaussianPDFReal _ _ _)]
  rw [← this]
  have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 (Real.toNNReal (2 * D * t)))
    (X := fun x : ℝ => x) measurable_id.aemeasurable (by simp)
  rw [variance_fun_id_gaussianReal, Real.coe_toNNReal _ (by positivity)] at hv
  exact hv.symm


private lemma heatKernel_hasDerivAt_x {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (heatKernel D t) (-y / (2 * D * t) * heatKernel D t y) y := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * D * t)) (-(2 * y) / (4 * D * t)) y := by
    have := ((hasDerivAt_pow 2 y).neg).div_const (4 * D * t)
    simpa using this
  have h2 := (h1.exp).div_const (Real.sqrt (4 * π * D * t))
  refine h2.congr_deriv ?_
  simp only [heatKernel]
  field_simp
  ring

private lemma deriv_heatKernel_x {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (heatKernel D t) = fun y => -y / (2 * D * t) * heatKernel D t y :=
  funext fun y => (heatKernel_hasDerivAt_x hD ht y).deriv

private lemma heatKernel_hasDerivAt_xx {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (heatKernel D t))
      ((x ^ 2 / (4 * D ^ 2 * t ^ 2) - 1 / (2 * D * t)) * heatKernel D t x) x := by
  rw [deriv_heatKernel_x hD ht]
  have h1 : HasDerivAt (fun y : ℝ => -y / (2 * D * t)) (-1 / (2 * D * t)) x := by
    simpa using ((hasDerivAt_id x).neg).div_const (2 * D * t)
  convert h1.mul (heatKernel_hasDerivAt_x hD ht x) using 1
  field_simp
  ring

private lemma heatKernel_hasDerivAt_t {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatKernel D s x)
      ((x ^ 2 / (4 * D * t ^ 2) - 1 / (2 * t)) * heatKernel D t x) t := by
  have hc : 0 < 4 * π * D * t := by positivity
  have h1 : HasDerivAt (fun s : ℝ => -x ^ 2 / (4 * D * s)) (x ^ 2 / (4 * D * t ^ 2)) t := by
    have := (hasDerivAt_inv ht.ne').const_mul (-x ^ 2 / (4 * D))
    convert this using 1
    · funext s; rw [div_mul_eq_div_div, div_eq_mul_inv _ s]
    · field_simp
  have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (4 * π * D * s))
      ((4 * π * D) / (2 * Real.sqrt (4 * π * D * t))) t := by
    have := ((hasDerivAt_id t).const_mul (4 * π * D)).sqrt (by simpa [mul_assoc] using hc.ne')
    convert this using 1
    · funext s; simp [mul_assoc]
    · simp [mul_assoc]
  have hs : 0 < Real.sqrt (4 * π * D * t) := Real.sqrt_pos.mpr hc
  have h3 := (h1.exp).div h2 hs.ne'
  have e : (fun s => heatKernel D s x) = fun s => rexp (-x ^ 2 / (4 * D * s)) / √(4 * π * D * s) :=
    rfl
  rw [e]
  convert h3 using 1
  simp only [heatKernel]
  have hsq : Real.sqrt (4 * D * t * π) ^ 2 = 4 * D * t * π := Real.sq_sqrt (by positivity)
  field_simp
  rw [hsq]
  ring

theorem heatKernel_diffusion_equation {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (heatKernel D t) ∧
      HasDerivAt (fun s => heatKernel D s x) (D * deriv (deriv (heatKernel D t)) x) t := by
  refine ⟨?_, ?_⟩
  · unfold heatKernel; fun_prop
  · rw [(heatKernel_hasDerivAt_xx hD ht x).deriv]
    convert heatKernel_hasDerivAt_t hD ht x using 1
    field_simp


private lemma heatKernelEuclid_toLp {d : ℕ} (D t : ℝ) (x : Fin d → ℝ) :
    heatKernelEuclid d D t (WithLp.toLp 2 x) = ∏ i, heatKernel D t (x i) := by
  rw [heatKernelEuclid, EuclideanSpace.real_norm_sq_eq]
  simp only [heatKernel, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

theorem heatKernelEuclid_integral (d : ℕ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ r, heatKernelEuclid d D t r = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp_rw [heatKernelEuclid_toLp]
  rw [integral_fintype_prod_volume_eq_pow, heatKernel_integral hD ht, one_pow]

private lemma integrable_heatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Integrable (heatKernel D t) :=
  Integrable.of_integral_ne_zero (by rw [heatKernel_integral hD ht]; exact one_ne_zero)

private lemma integrable_sq_mul_heatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Integrable (fun x => x ^ 2 * heatKernel D t x) :=
  Integrable.of_integral_ne_zero (by rw [heatKernel_msd hD ht]; positivity)

theorem heatKernelEuclid_msd (d : ℕ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ r, ‖r‖ ^ 2 * heatKernelEuclid d D t r = 2 * d * D * t := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let f : Fin d → Fin d → ℝ → ℝ := fun i j y => if j = i then y ^ 2 * heatKernel D t y
    else heatKernel D t y
  have hpt : ∀ x : Fin d → ℝ, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
      heatKernelEuclid d D t (WithLp.toLp 2 x) = ∑ i, ∏ j, f i j (x j) := by
    intro x
    rw [heatKernelEuclid_toLp, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ j, f i j (x j) = (if j = i then x j ^ 2 else 1) * heatKernel D t (x j) := by
      intro j; simp only [f]; split_ifs <;> simp
    simp_rw [this, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hpt]
  have hfi : ∀ i j, Integrable (f i j) := by
    intro i j; simp only [f]; split_ifs
    · exact integrable_sq_mul_heatKernel hD ht
    · exact integrable_heatKernel hD ht
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x : Fin d → ℝ => ∏ j, f i j (x j)) := fun i _ =>
    Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ)) (hfi i)
  rw [integral_finsetSum _ hint]
  have hi : ∀ i j, ∫ y, f i j y = if j = i then 2 * D * t else 1 := by
    intro i j; simp only [f]; split_ifs
    · exact heatKernel_msd hD ht
    · exact heatKernel_integral hD ht
  simp_rw [integral_fintype_prod_volume_eq_prod, hi, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem heatKernel3_msd {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ r, ‖r‖ ^ 2 * heatKernelEuclid 3 D t r = 6 * D * t := by
  rw [heatKernelEuclid_msd 3 hD ht]; push_cast; ring

end Coelestis.Nonequilibrium
