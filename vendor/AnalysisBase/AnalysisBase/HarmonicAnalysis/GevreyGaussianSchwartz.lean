import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth
import AnalysisBase.FunctionSpaces.GevreyGaussianScalar
import AnalysisBase.FunctionSpaces.GevreyScalarInequalities
import AnalysisBase.HarmonicAnalysis.GaussianSchwartz
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight

/-!
# A Gaussian absorbs the Sobolev–Gevrey weight: the product is a Schwartz function

The Sobolev–Gevrey weight `W_{σ,λ,s}(k, η) = ⟨k, η⟩^σ · exp(λ⟨k, η⟩^s)` is **not** a
temperate-growth multiplier when `λ ≠ 0`: for `λ > 0` it grows faster than every polynomial, which
is exactly why Mathlib's Fourier-multiplier construction
(`Mathlib/Analysis/Distribution/FourierMultiplier.lean`) asks for `Function.HasTemperateGrowth`.
That obstruction is a true fact about the weight, not a gap to be closed, and no lemma can remove
it.

What *is* true, and is what this file builds, runs the other way: **a Gaussian absorbs the weight.**
For `0 ≤ s < 2`, every real `σ` and `λ`, and every `τ > 0`, the product

`η ↦ ⟨k, η⟩^σ · exp(λ⟨k, η⟩^s) · exp(-τ‖η‖²)`

is a `SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ` at each fixed lattice mode `k`
(`CylinderFourier.sobolevGevreyGaussianSchwartz`), and hence — a fortiori — a function of temperate
growth (`CylinderFourier.hasTemperateGrowth_sobolevGevreyWeight_mul_gaussian`). So a consumer that
needs the weight to act on velocity profiles can get everything it wants by taking the profiles
Gaussian, at arbitrary Gevrey radius, rather than by weakening to `λ = 0`.

## Why `s < 2`, and where it enters

`⟨k, η⟩ = √(1 + |k|² + ‖η‖²)`, so `⟨k, η⟩^s = (c + ‖η‖²)^{s/2}` with `c = 1 + |k|²` depending only
on the fixed mode. The Gevrey exponent is therefore *sub-linear in `‖η‖²`* precisely when `s/2 < 1`,
which is `s < 2`; the Gaussian `exp(-τ‖η‖²)` then wins with room to spare, and the leftover half
`exp(-(τ/2)‖η‖²)` kills the polynomial factors that the iterated derivatives produce. The scalar
form of this is `GevreyGaussianScalar.exists_exp_rpow_mul_gaussian_le`.

## The proof route, and why it is short

The expensive-looking part — control of *every* iterated Fréchet derivative — is not done by hand.
Mathlib's `norm_iteratedFDeriv_comp_le` bounds `‖D^m (g ∘ f)(η)‖` by `m! · C · D^m` given a bound
`C` on `g`'s derivatives at `f η` and bounds `‖D^i f η‖ ≤ D^i`. Taking

* `g = exp (λ ·)`, whose derivatives are exactly `λ^i e^{λv}` (`iteratedDeriv_exp_const_mul`), and
* `f = (c + ‖·‖²)^ρ`, which has **temperate growth**
  (`hasTemperateGrowth_const_add_norm_sq_rpow`, a rescaling of Mathlib's Bessel-potential lemma
  `Function.hasTemperateGrowth_one_add_norm_sq_rpow`), so `‖D^i f η‖ ≤ C(1 + ‖η‖)^k` *uniformly*
  over `i ≤ m` by `Function.HasTemperateGrowth.norm_iteratedFDeriv_le_uniform`,

gives the whole tower in one step (`exists_norm_iteratedFDeriv_exp_comp_le`). The same lemma covers
the Gaussian factor as well, since `exp(-τ‖η‖²)` is `exp (λ · f)` at `λ = -τ` and `f = ‖·‖²`, which
is temperate by `Function.hasTemperateGrowth_norm_sq`; a Leibniz step
(`norm_iteratedFDeriv_mul_le`) then closes the product.

`Real.sqrt` never appears in the analysis: `mixedBracket_rpow_eq_radicand_rpow` moves to `rpow` of a
radicand bounded below by `1` before any calculus happens. In particular smoothness of the weight is
*not* the expensive step — it arrives free as the first field of the temperate-growth statement.

## No hypotheses on `σ` and `λ`

The construction is uniform in the sign of both the Sobolev exponent and the Gevrey radius. This is
deliberate and is stronger than needed downstream: the sign case-split is avoided once by
`lam * u ≤ |lam| * u`, and Mathlib's Bessel-potential lemma holds at every real exponent. Only
`0 ≤ s`, `s < 2` and `0 < τ` are assumed.

## Main declarations

* `GevreyGaussian.hasTemperateGrowth_const_add_norm_sq_rpow`, `contDiff_const_add_norm_sq_rpow`.
* `GevreyGaussian.exists_norm_iteratedFDeriv_exp_comp_le` — the pivot: the exponential of a
  temperate-growth function has every iterated derivative bounded by a polynomial times itself.
* `GevreyGaussian.gevreyGaussianCore`, `gevreyGaussianCoreSchwartz`, `gevreyGaussianSchwartz`.
* `CylinderFourier.sobolevGevreyGaussianSchwartz` (`ℝ`) and `sobolevGevreyGaussianSchwartzC` (`ℂ`),
  with `_apply` certificates in `sobolevGevreyWeight` spelling.
* `CylinderFourier.hasTemperateGrowth_sobolevGevreyWeight_mul_gaussian`.
* `CylinderFourier.integrable_pow_mul_sobolevGevreyWeight_mul_gaussian` — all velocity moments.
-/

open scoped ContDiff

namespace GevreyGaussian

variable {n : ℕ}

/-! ## The sub-linear Gevrey exponent is a temperate-growth function -/

/-- **A shifted Bessel potential has temperate growth.**  For `c > 0` and any real `ρ`,

`η ↦ (c + ‖η‖²)^ρ`

has temperate growth on `EuclideanSpace ℝ (Fin n)`.

This is Mathlib's `Function.hasTemperateGrowth_one_add_norm_sq_rpow` transported along the dilation
`L = (√c)⁻¹ • id`, which is a continuous linear map and therefore itself temperate:
`c + ‖η‖² = c · (1 + ‖L η‖²)`.  The constant `c` is `1 + |k|²` in the application, i.e. it depends
only on the frozen lattice mode.

Note that no hypothesis is placed on `ρ`: Mathlib's lemma holds at every real exponent, so the
Sobolev exponent `σ` downstream is unconstrained in sign. -/
theorem hasTemperateGrowth_const_add_norm_sq_rpow (c ρ : ℝ) (hc : 0 < c) :
    Function.HasTemperateGrowth (fun η : EuclideanSpace ℝ (Fin n) => (c + ‖η‖ ^ 2) ^ ρ) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hcne : c ≠ 0 := hc.ne'
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Real.sqrt c)⁻¹ • ContinuousLinearMap.id ℝ _ with hLdef
  have hfun : (fun η : EuclideanSpace ℝ (Fin n) => (c + ‖η‖ ^ 2) ^ ρ)
      = fun η : EuclideanSpace ℝ (Fin n) => c ^ ρ * (1 + ‖L η‖ ^ 2) ^ ρ := by
    funext η
    have hnorm : ‖L η‖ = (Real.sqrt c)⁻¹ * ‖η‖ := by
      rw [hLdef]
      simp [norm_smul]
    have hn : ‖L η‖ ^ 2 = ‖η‖ ^ 2 / c := by
      rw [hnorm, mul_pow, inv_pow, hsq]
      ring
    rw [hn, ← Real.mul_rpow hc.le (by positivity)]
    congr 1
    field_simp
  rw [hfun]
  exact (Function.HasTemperateGrowth.const (c ^ ρ)).mul
    ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n)) ρ).comp
      L.hasTemperateGrowth)

/-- **Smoothness of the shifted Bessel potential**, the first field of
`hasTemperateGrowth_const_add_norm_sq_rpow`.

This is the whole answer to "is `ContDiff` of the Gevrey weight the expensive part?" — it is not.
`Real.sqrt` is singular at `0`, but the radicand `c + ‖η‖²` is bounded below by `c > 0`, and after
`mixedBracket_rpow_eq_radicand_rpow` the weight is a `Real.rpow` of that radicand, so smoothness is
inherited from Mathlib rather than proved. -/
theorem contDiff_const_add_norm_sq_rpow (c ρ : ℝ) (hc : 0 < c) :
    ContDiff ℝ ∞ (fun η : EuclideanSpace ℝ (Fin n) => (c + ‖η‖ ^ 2) ^ ρ) :=
  (hasTemperateGrowth_const_add_norm_sq_rpow c ρ hc).1

/-! ## The pivot: derivatives of the exponential of a temperate-growth function -/

/-- The iterated derivatives of `v ↦ exp (λ v)` on `ℝ`, in closed form: `λ^i · exp (λ v)`. -/
theorem iteratedDeriv_exp_const_mul (lam : ℝ) (i : ℕ) :
    iteratedDeriv i (fun v : ℝ => Real.exp (lam * v))
      = fun v => lam ^ i * Real.exp (lam * v) := by
  induction i with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext v
    have hd : deriv (fun v : ℝ => Real.exp (lam * v)) v = lam * Real.exp (lam * v) := by
      simpa only [mul_comm (Real.exp (lam * v)) lam] using
        (hasDerivAt_const_mul (x := v) lam).exp.deriv
    rw [deriv_const_mul_field, hd]
    ring

/-- **The pivot.**  If `f` has temperate growth then, for each order `m`, there are `kk` and `C ≥ 0`
with

`‖D^i (exp (λ ∘ f)) η‖ ≤ C · (1 + ‖η‖)^kk · exp (λ · f η)`   for every `i ≤ m` and every `η`.

That is: the exponential of a temperate function reproduces *itself* at every order, up to a
polynomial factor — even though it is not itself of temperate growth.  Both factors of the
Gevrey/Gaussian product below are of this shape, so this single lemma does all the derivative work.

Proof: `norm_iteratedFDeriv_comp_le` at `g = exp (λ ·)` and the given `f`.  The outer bound is
exact (`iteratedDeriv_exp_const_mul`), and the inner bound `‖D^i f η‖ ≤ D^i` is supplied by
`Function.HasTemperateGrowth.norm_iteratedFDeriv_le_uniform` after enlarging its majorant to
`D = (1 + C)(1 + ‖η‖)^k ≥ 1`, which is legitimate exactly because `D ≥ 1`.  Uniformity over `i ≤ m`
is then free: `i ! ≤ m !` and `D^i ≤ D^m`. -/
theorem exists_norm_iteratedFDeriv_exp_comp_le (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Function.HasTemperateGrowth f) (m : ℕ) :
    ∃ (kk : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i ≤ m, ∀ η : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ i (fun η => Real.exp (lam * f η)) η‖
        ≤ C * (1 + ‖η‖) ^ kk * Real.exp (lam * f η) := by
  obtain ⟨k, C, hC0, hC⟩ := hf.norm_iteratedFDeriv_le_uniform m
  have hlam0 : (0 : ℝ) ≤ |lam| := abs_nonneg lam
  have hgC : ContDiff ℝ ∞ (fun v : ℝ => Real.exp (lam * v)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  refine ⟨k * m, (m.factorial : ℝ) * (1 + |lam|) ^ m * (1 + C) ^ m, ?_, fun i him η => ?_⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (pow_nonneg (by linarith) m)
  set D : ℝ := (1 + C) * (1 + ‖η‖) ^ k with hD
  have h1x : (1 : ℝ) ≤ 1 + ‖η‖ := by linarith [norm_nonneg η]
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hD]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h1x)
  have houter : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (fun v : ℝ => Real.exp (lam * v)) (f η)‖
      ≤ (1 + |lam|) ^ m * Real.exp (lam * f η) := by
    intro j hj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (le_trans (pow_le_pow_left₀ hlam0 (by linarith) j)
        (pow_le_pow_right₀ (by linarith) (le_trans hj him))) (Real.exp_pos _).le
  have hinner : ∀ j : ℕ, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j f η‖ ≤ D ^ j := by
    intro j hj1 hji
    refine le_trans (hC j (le_trans hji him) η) (le_trans ?_ (le_self_pow₀ hD1 (by omega)))
    rw [hD]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hmain := norm_iteratedFDeriv_comp_le hgC hf.1 (by exact_mod_cast le_top) η houter hinner
  refine le_trans hmain ?_
  have hfac : ((i.factorial : ℝ)) ≤ (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le him
  have hDi : D ^ i ≤ D ^ m := pow_le_pow_right₀ hD1 him
  have hDm : D ^ m = (1 + C) ^ m * (1 + ‖η‖) ^ (k * m) := by
    rw [hD, mul_pow, ← pow_mul]
  have hnn : (0 : ℝ) ≤ (1 + |lam|) ^ m * Real.exp (lam * f η) := by positivity
  have hstep : (i.factorial : ℝ) * ((1 + |lam|) ^ m * Real.exp (lam * f η)) * D ^ i
      ≤ (m.factorial : ℝ) * ((1 + |lam|) ^ m * Real.exp (lam * f η)) * D ^ m := by
    have hD0 : (0 : ℝ) ≤ D ^ i := pow_nonneg (by linarith) i
    exact mul_le_mul (mul_le_mul_of_nonneg_right hfac hnn) hDi hD0
      (mul_nonneg (Nat.cast_nonneg _) hnn)
  refine le_trans hstep (le_of_eq ?_)
  rw [hDm]
  ring

/-! ## The Gevrey/Gaussian core -/

/-- The **Gevrey/Gaussian core**: the Gevrey exponential times the Gaussian, with the Sobolev factor
`(c + ‖η‖²)^a` split off (it is reattached in `gevreyGaussianSchwartz`, by `smulLeftCLM`, because it
*is* of temperate growth while the Gevrey exponential is not). -/
noncomputable def gevreyGaussianCore (c lam ρ τ : ℝ) (η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ) * Real.exp (-τ * ‖η‖ ^ 2)

theorem contDiff_gevreyGaussianExp (c lam ρ : ℝ) (hc : 0 < c) :
    ContDiff ℝ ∞ (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const_add_norm_sq_rpow c ρ hc))

theorem contDiff_gaussianExp (τ : ℝ) :
    ContDiff ℝ ∞ (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-τ * ‖η‖ ^ 2)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))

theorem contDiff_gevreyGaussianCore (c lam ρ τ : ℝ) (hc : 0 < c) :
    ContDiff ℝ ∞ (fun η : EuclideanSpace ℝ (Fin n) => gevreyGaussianCore c lam ρ τ η) :=
  (contDiff_gevreyGaussianExp c lam ρ hc).mul (contDiff_gaussianExp τ)

/-- **Every iterated derivative of the core is a polynomial times the core itself.**

Leibniz (`norm_iteratedFDeriv_mul_le`) against two applications of the pivot
`exists_norm_iteratedFDeriv_exp_comp_le`: once at `f = (c + ‖·‖²)^ρ` (temperate by
`hasTemperateGrowth_const_add_norm_sq_rpow`) for the Gevrey factor, once at `f = ‖·‖²` (temperate by
Mathlib's `Function.hasTemperateGrowth_norm_sq`) for the Gaussian factor.  Summing the binomial
coefficients contributes the harmless constant `2^m` (`Nat.sum_range_choose`). -/
theorem exists_norm_iteratedFDeriv_gevreyGaussianCore_le (c lam ρ τ : ℝ) (hc : 0 < c) (m : ℕ) :
    ∃ (kk : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ η : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ m (fun η => gevreyGaussianCore c lam ρ τ η) η‖
        ≤ C * (1 + ‖η‖) ^ kk *
            (Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ) * Real.exp (-τ * ‖η‖ ^ 2)) := by
  obtain ⟨k₁, C₁, hC₁0, hC₁⟩ := exists_norm_iteratedFDeriv_exp_comp_le (n := n) lam
    (hasTemperateGrowth_const_add_norm_sq_rpow c ρ hc) m
  obtain ⟨k₂, C₂, hC₂0, hC₂⟩ := exists_norm_iteratedFDeriv_exp_comp_le (n := n) (-τ)
    (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin n))) m
  refine ⟨k₁ + k₂, 2 ^ m * (C₁ * C₂), by positivity, fun η => ?_⟩
  have h1x : (1 : ℝ) ≤ 1 + ‖η‖ := by linarith [norm_nonneg η]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
    (f := fun η : EuclideanSpace ℝ (Fin n) => Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ))
    (g := fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-τ * ‖η‖ ^ 2))
    (contDiff_gevreyGaussianExp c lam ρ hc) (contDiff_gaussianExp τ) η
    (n := m) (by exact_mod_cast le_top)
  refine le_trans hleib ?_
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (↑(m.choose i) : ℝ)
          * ‖iteratedFDeriv ℝ i
              (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ)) η‖
          * ‖iteratedFDeriv ℝ (m - i)
              (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-τ * ‖η‖ ^ 2)) η‖
        ≤ (↑(m.choose i) : ℝ) * (C₁ * C₂ * (1 + ‖η‖) ^ (k₁ + k₂) *
            (Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ) * Real.exp (-τ * ‖η‖ ^ 2))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hb₁ := hC₁ i (by omega) η
    have hb₂ := hC₂ (m - i) (by omega) η
    have hb₂' : ‖iteratedFDeriv ℝ (m - i)
        (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-τ * ‖η‖ ^ 2)) η‖
        ≤ C₂ * (1 + ‖η‖) ^ k₂ * Real.exp (-τ * ‖η‖ ^ 2) := by
      simpa using hb₂
    have hprod : ‖iteratedFDeriv ℝ i
          (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ)) η‖
        * ‖iteratedFDeriv ℝ (m - i)
            (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-τ * ‖η‖ ^ 2)) η‖
        ≤ (C₁ * (1 + ‖η‖) ^ k₁ * Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ))
            * (C₂ * (1 + ‖η‖) ^ k₂ * Real.exp (-τ * ‖η‖ ^ 2)) :=
      mul_le_mul hb₁ hb₂' (norm_nonneg _) (by positivity)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans hprod (le_of_eq ?_)) (Nat.cast_nonneg _)
    rw [pow_add]
    ring
  refine le_trans (Finset.sum_le_sum hterm) (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

/-- **The Schwartz decay estimate for the core.**  Combines the derivative bound with the scalar
absorption `GevreyGaussianScalar.exists_exp_rpow_mul_gaussian_le` (which trades the Gevrey factor
for half the Gaussian) and `GaussianSchwartz.exists_pow_mul_poly_mul_gaussian_bound` (which kills
the remaining polynomial against the other half). -/
theorem exists_decay_gevreyGaussianCore (c lam ρ τ : ℝ) (hc : 0 < c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hτ : 0 < τ) (k m : ℕ) :
    ∃ C : ℝ, ∀ η : EuclideanSpace ℝ (Fin n),
      ‖η‖ ^ k * ‖iteratedFDeriv ℝ m (fun η => gevreyGaussianCore c lam ρ τ η) η‖ ≤ C := by
  obtain ⟨kk, C₀, hC₀0, hC₀⟩ := exists_norm_iteratedFDeriv_gevreyGaussianCore_le
    (n := n) c lam ρ τ hc m
  obtain ⟨K, hK0, hK⟩ := GevreyGaussianScalar.exists_exp_rpow_mul_gaussian_le
    (c := c) (lam := lam) (ρ := ρ) (τ := τ) hc.le hρ0 hρ1 hτ
  have hPcoeff : ∀ i, 0 ≤ ((Polynomial.X + 1 : Polynomial ℝ) ^ kk).coeff i := by
    intro i
    rw [Polynomial.coeff_X_add_one_pow]
    exact Nat.cast_nonneg _
  obtain ⟨C₁, hC₁⟩ := GaussianSchwartz.exists_pow_mul_poly_mul_gaussian_bound (τ / 2)
    (by linarith) k ((Polynomial.X + 1 : Polynomial ℝ) ^ kk) hPcoeff
  refine ⟨C₀ * K * C₁, fun η => ?_⟩
  have hx0 : (0 : ℝ) ≤ ‖η‖ := norm_nonneg η
  have hev : ((Polynomial.X + 1 : Polynomial ℝ) ^ kk).eval ‖η‖ = (‖η‖ + 1) ^ kk := by
    simp
  have hstep1 : ‖η‖ ^ k * ‖iteratedFDeriv ℝ m
        (fun η : EuclideanSpace ℝ (Fin n) => gevreyGaussianCore c lam ρ τ η) η‖
      ≤ ‖η‖ ^ k * (C₀ * (1 + ‖η‖) ^ kk *
          (Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ) * Real.exp (-τ * ‖η‖ ^ 2))) :=
    mul_le_mul_of_nonneg_left (hC₀ η) (pow_nonneg hx0 k)
  have hstep2 : ‖η‖ ^ k * (C₀ * (1 + ‖η‖) ^ kk *
        (Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ) * Real.exp (-τ * ‖η‖ ^ 2)))
      ≤ ‖η‖ ^ k * (C₀ * (1 + ‖η‖) ^ kk * (K * Real.exp (-(τ / 2) * ‖η‖ ^ 2))) := by
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hK ‖η‖) (mul_nonneg hC₀0 (by positivity)))
      (pow_nonneg hx0 k)
  have hstep3 : ‖η‖ ^ k * (C₀ * (1 + ‖η‖) ^ kk * (K * Real.exp (-(τ / 2) * ‖η‖ ^ 2)))
      = C₀ * K * (‖η‖ ^ k * ((Polynomial.X + 1 : Polynomial ℝ) ^ kk).eval ‖η‖
          * Real.exp (-(τ / 2) * ‖η‖ ^ 2)) := by
    rw [hev, add_comm (1 : ℝ) ‖η‖]
    ring
  refine le_trans hstep1 (le_trans hstep2 ?_)
  rw [hstep3]
  exact mul_le_mul_of_nonneg_left (hC₁ ‖η‖ hx0) (mul_nonneg hC₀0 hK0.le)

/-- **The core is a Schwartz function.**  `0 ≤ ρ < 1` is the sub-linearity of the Gevrey exponent
(`ρ = s/2`, so `s < 2`); `0 < τ` is the Gaussian.  There is **no hypothesis on the Gevrey radius
`lam`**. -/
noncomputable def gevreyGaussianCoreSchwartz (c lam ρ τ : ℝ) (hc : 0 < c) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hτ : 0 < τ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ where
  toFun η := gevreyGaussianCore c lam ρ τ η
  smooth' := contDiff_gevreyGaussianCore c lam ρ τ hc
  decay' k m := exists_decay_gevreyGaussianCore c lam ρ τ hc hρ0 hρ1 hτ k m

@[simp] theorem gevreyGaussianCoreSchwartz_apply (c lam ρ τ : ℝ) (hc : 0 < c) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hτ : 0 < τ) (η : EuclideanSpace ℝ (Fin n)) :
    gevreyGaussianCoreSchwartz c lam ρ τ hc hρ0 hρ1 hτ η
      = Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ) * Real.exp (-τ * ‖η‖ ^ 2) := rfl

/-- **The full Gevrey/Gaussian profile as a Schwartz function**, Sobolev factor included:

`η ↦ (c + ‖η‖²)^a · exp (lam · (c + ‖η‖²)^ρ) · exp (-τ‖η‖²)`.

The Sobolev factor is reattached by `SchwartzMap.smulLeftCLM`, which is available precisely because
`(c + ‖·‖²)^a` — unlike the Gevrey exponential — *is* of temperate growth.  No hypothesis on `a`. -/
noncomputable def gevreyGaussianSchwartz (a c lam ρ τ : ℝ) (hc : 0 < c) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hτ : 0 < τ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ :=
  SchwartzMap.smulLeftCLM ℝ (fun η : EuclideanSpace ℝ (Fin n) => (c + ‖η‖ ^ 2) ^ a)
    (gevreyGaussianCoreSchwartz c lam ρ τ hc hρ0 hρ1 hτ)

@[simp] theorem gevreyGaussianSchwartz_apply (a c lam ρ τ : ℝ) (hc : 0 < c) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hτ : 0 < τ) (η : EuclideanSpace ℝ (Fin n)) :
    gevreyGaussianSchwartz a c lam ρ τ hc hρ0 hρ1 hτ η
      = (c + ‖η‖ ^ 2) ^ a *
          (Real.exp (lam * (c + ‖η‖ ^ 2) ^ ρ) * Real.exp (-τ * ‖η‖ ^ 2)) := by
  rw [gevreyGaussianSchwartz,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_const_add_norm_sq_rpow c a hc),
    smul_eq_mul, gevreyGaussianCoreSchwartz_apply]

end GevreyGaussian

/-! ## The bridge to the Sobolev–Gevrey weight -/

namespace CylinderFourier

variable {d n : ℕ}

/-- **The bracket, in `rpow`-of-radicand spelling.**  `⟨k, η⟩^σ = (1 + |k|² + ‖η‖²)^{σ/2}`.

This is the step that removes `Real.sqrt` — and with it the only smoothness obstruction — from
every analytic statement about the weight; it is `GevreyScalarInequalities.sqrt_rpow` applied to
`mixedBracket`'s defining radicand.  Both exponents are `Real.rpow`. -/
theorem mixedBracket_rpow_eq_radicand_rpow (σ : ℝ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k η ^ σ = (1 + latticeNorm k ^ 2 + ‖η‖ ^ 2) ^ (σ / 2) := by
  rw [mixedBracket, GevreyScalarInequalities.sqrt_rpow (by positivity)]

/-- The frozen-mode constant `c = 1 + |k|²` is positive. -/
theorem zero_lt_one_add_latticeNorm_sq (k : Fin d → ℤ) : 0 < 1 + latticeNorm k ^ 2 := by
  positivity

/-- **The Sobolev–Gevrey weight times a Gaussian is a Schwartz function**, at each fixed lattice
mode `k`, for every real Sobolev exponent `σ` and every real Gevrey radius `lam`, on the whole
Gevrey range `0 ≤ s < 2`.

This is the object the Landau-damping nonvacuity programme needs: it lets a consumer keep a
Gaussian velocity profile and an arbitrary Gevrey radius at the same time, instead of retreating to
`lam = 0`.  Its defining formula is `sobolevGevreyGaussianSchwartz_apply`. -/
noncomputable def sobolevGevreyGaussianSchwartz (σ lam s τ : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (hτ : 0 < τ) (k : Fin d → ℤ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ :=
  GevreyGaussian.gevreyGaussianSchwartz (σ / 2) (1 + latticeNorm k ^ 2) lam (s / 2) τ
    (zero_lt_one_add_latticeNorm_sq k) (by linarith) (by linarith) hτ

/-- **The certificate**: `sobolevGevreyGaussianSchwartz` really is the weight times the Gaussian,
written in the consumer's own spelling. -/
@[simp] theorem sobolevGevreyGaussianSchwartz_apply (σ lam s τ : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (hτ : 0 < τ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyGaussianSchwartz σ lam s τ hs0 hs2 hτ k η
      = sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2) := by
  rw [sobolevGevreyGaussianSchwartz, GevreyGaussian.gevreyGaussianSchwartz_apply,
    sobolevGevreyWeight, mixedBracket_rpow_eq_radicand_rpow,
    mixedBracket_rpow_eq_radicand_rpow]
  ring

/-- The `ℂ`-valued form, for consumers whose velocity profiles are complex. -/
noncomputable def sobolevGevreyGaussianSchwartzC (σ lam s τ : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (hτ : 0 < τ) (k : Fin d → ℤ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
    (sobolevGevreyGaussianSchwartz σ lam s τ hs0 hs2 hτ k)

@[simp] theorem sobolevGevreyGaussianSchwartzC_apply (σ lam s τ : ℝ) (hs0 : 0 ≤ s) (hs2 : s < 2)
    (hτ : 0 < τ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyGaussianSchwartzC σ lam s τ hs0 hs2 hτ k η
      = ((sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2) : ℝ) : ℂ) := by
  rw [sobolevGevreyGaussianSchwartzC, SchwartzMap.postcompCLM_apply,
    sobolevGevreyGaussianSchwartz_apply]
  rfl

/-- **The temperate-growth statement the deferral register asked for**, obtained as a corollary of
Schwartz membership rather than proved directly:

`η ↦ W_{σ,λ,s}(k, η) · exp (-τ‖η‖²)` has temperate growth.

The weight *alone* does not, for `λ ≠ 0`; the Gaussian is what makes the statement true, and no
hypothesis on `σ` or `λ` is needed. -/
theorem hasTemperateGrowth_sobolevGevreyWeight_mul_gaussian (σ lam s τ : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (hτ : 0 < τ) (k : Fin d → ℤ) :
    Function.HasTemperateGrowth (fun η : EuclideanSpace ℝ (Fin n) =>
      sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2)) := by
  have h := (sobolevGevreyGaussianSchwartz (n := n) σ lam s τ hs0 hs2 hτ k).hasTemperateGrowth
  have heq : ⇑(sobolevGevreyGaussianSchwartz (n := n) σ lam s τ hs0 hs2 hτ k)
      = fun η : EuclideanSpace ℝ (Fin n) =>
        sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2) := by
    funext η
    exact sobolevGevreyGaussianSchwartz_apply σ lam s τ hs0 hs2 hτ k η
  rwa [heq] at h

/-- The weight times a Gaussian is continuous in the velocity frequency. -/
theorem continuous_sobolevGevreyWeight_mul_gaussian (σ lam s τ : ℝ) (k : Fin d → ℤ) :
    Continuous fun η : EuclideanSpace ℝ (Fin n) =>
      sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2) :=
  (continuous_sobolevGevreyWeight σ lam s k).mul
    (Real.continuous_exp.comp (by fun_prop))

/-- **All velocity moments are integrable.**  For every `p : ℕ`,

`η ↦ ‖η‖^p · ‖W_{σ,λ,s}(k, η) · exp(-τ‖η‖²)‖`

is integrable on `EuclideanSpace ℝ (Fin n)`.  This is the surface the Landau-damping profile-slice
bundles ask for (`ProfileSliceRegular.coeff_integrable` and the velocity-moment hypotheses), and it
is a corollary of Schwartz membership: multiplying by the temperate weight `(1 + ‖η‖²)^p` keeps the
function Schwartz, hence integrable, and `‖η‖^p ≤ (1 + ‖η‖²)^p` dominates. -/
theorem integrable_pow_mul_sobolevGevreyWeight_mul_gaussian (σ lam s τ : ℝ) (hs0 : 0 ≤ s)
    (hs2 : s < 2) (hτ : 0 < τ) (k : Fin d → ℤ) (p : ℕ) :
    MeasureTheory.Integrable fun η : EuclideanSpace ℝ (Fin n) =>
      ‖η‖ ^ p * ‖sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2)‖ := by
  set Φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ :=
    sobolevGevreyGaussianSchwartz σ lam s τ hs0 hs2 hτ k with hΦ
  set u : EuclideanSpace ℝ (Fin n) → ℝ := fun η => (1 + ‖η‖ ^ 2) ^ (p : ℝ) with hu
  have hut : Function.HasTemperateGrowth u :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin n)) (p : ℝ)
  set Ψ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ := SchwartzMap.smulLeftCLM ℝ u Φ with hΨ
  have hΨint : MeasureTheory.Integrable fun η : EuclideanSpace ℝ (Fin n) => ‖Ψ η‖ :=
    Ψ.integrable.norm
  refine hΨint.mono ?_ (Filter.Eventually.of_forall fun η => ?_)
  · exact ((continuous_norm.pow p).mul
      (continuous_sobolevGevreyWeight_mul_gaussian σ lam s τ k).norm).aestronglyMeasurable
  · have hun : u η = (1 + ‖η‖ ^ 2) ^ p := by
      simp only [hu, Real.rpow_natCast]
    have hdom : ‖η‖ ^ p ≤ u η := by
      rw [hun]
      exact pow_le_pow_left₀ (norm_nonneg η) (by nlinarith [sq_nonneg (‖η‖ - 1)]) p
    have hΨη : ‖Ψ η‖ = u η * ‖sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2)‖ := by
      rw [hΨ, SchwartzMap.smulLeftCLM_apply_apply hut, smul_eq_mul, norm_mul,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), hΦ,
        sobolevGevreyGaussianSchwartz_apply]
    have hlhs : ‖‖η‖ ^ p * ‖sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2)‖‖
        = ‖η‖ ^ p * ‖sobolevGevreyWeight σ lam s k η * Real.exp (-τ * ‖η‖ ^ 2)‖ :=
      Real.norm_of_nonneg (by positivity)
    have hrhs : ‖‖Ψ η‖‖ = ‖Ψ η‖ := Real.norm_of_nonneg (norm_nonneg _)
    rw [hlhs, hrhs, hΨη]
    exact mul_le_mul_of_nonneg_right hdom (norm_nonneg _)

end CylinderFourier
