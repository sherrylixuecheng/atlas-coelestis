import Coelestis.RateTheory.InstantonBarrierSaddle

/-!
# The `N`-dimensional (ring-polymer) Im F rate with the barrier contribution from the action (RT-13)

Theory. `InstantonRingPolymer` evaluates the `N`-bead Im F rate with the barrier contribution
`Z_b` **prescribed** as a closed Gaussian in free parameters `Sb` and `H` (RT-13.18, RT-13.19).
`InstantonBarrierSaddle` takes `Z_b` from the action itself, but only in one dimension
(RT-13.69, RT-13.70). This module does the `N`-dimensional version: `Z_b` is the integral of
`e^{−F/ħ}` over the contour through the barrier saddle `x_b` on which every negative-curvature
eigen-direction of the Hessian is rotated `y ↦ −i y`, with one half kept. Here `F` is an entire
continuation of the action `f`, so `Sb = f(x_b)` and the Hessian `H` at `x_b` are derived from `f`.

Setting (all explicit hypotheses):
* `f : ℝᴺ → ℝ` with derivative `f'` everywhere; a separated nondegenerate global minimum `x₀`
  with positive-definite Hessian `A` and `e^{−(f − f(x₀))}` integrable, as in
  `ringPolymerImF_asymptotic`;
* a critical point `x_b` of `f` at which `f'` has derivative `f_b''` with
  `f_b''(h)(h) = hᵀ H h`;
* real orthonormal eigenvectors `v i` of `H` with eigenvalues `κ i ≠ 0`, exactly one of them
  negative (the eigenbasis is part of the data, so the contour is explicit);
* an entire continuation `F : ℂᴺ → ℂ` of `f` (`F x = f x` on `ℝᴺ`, complex differentiable
  everywhere with derivative `F'`, and `F'` complex differentiable at `x_b`);
* on the rotated contour `z(y) = x_b + Σᵢ rᵢ yᵢ vᵢ` (`rᵢ = −i` for `κᵢ < 0`, else `1`), `Re F`
  exceeds `f(x_b)` by a positive amount away from `y = 0`, and `e^{−(Re F − f(x_b))}` is
  integrable. `Im F` on the contour is unrestricted, so the integrand oscillates; the contour
  is not assumed to be a steepest-descent surface.

Contents.
* `laplace_asymptotic_pi_complex_phase_of_taylor` and `laplace_asymptotic_pi_complex_phase`:
  Laplace's method in `ℝᴺ` for `∫ e^{−(R + iP)/ħ}`, with `R` having a separated nondegenerate
  minimum (Hessian `A ≻ 0`) and `P` stationary to second order there: the ratio to
  `√((2πħ)ᴺ/det A)` tends to `1`. The first takes second-order Taylor bounds, the second
  derivative hypotheses (the `N`-dimensional analogue of RT-13.66).
* `saddleContourIntegral F x_b v κ ħ = ½ ∫_{ℝᴺ} e^{−F(z(y))/ħ} ∏ᵢ rᵢ dy`.
* `saddleContourIntegral_asymptotic`:
  `Z_b / (½ √((2πħ)ᴺ/|det H|) e^{−f(x_b)/ħ}) → −i`, the value of the prescription
  `rotatedSaddleIntegral_eq` (RT-13.18) with `Sb = f(x_b)` and `H` the Hessian of `f`. The
  Hessian of `Re F` along the contour (`diag |κᵢ|`) and the vanishing of the second-order
  imaginary phase are derived from the Cauchy–Riemann identification `F' = f'`, `F'' = f''`
  on `ℝᴺ`.
* `saddleContourImFRate_asymptotic`: `Γ = −2 arg(Z₀ + Z_b)` satisfies
  `Γ / (√(det A/|det H|) e^{−(f(x_b) − f(x₀))/ħ}) → 1`. The barrier height
  `f(x_b) − f(x₀) > 0` is derived (the two Hessians differ, so `x_b ≠ x₀`).

Version: finite `N`, leading order. The factor `½`, the rotation of the negative-curvature
direction into the lower half plane and the unit Jacobian of the orthonormal eigen-coordinates
are the Langer/Callan–Coleman prescription, written into `saddleContourIntegral` exactly as in
`rotatedSaddleIntegral`.

Not covered: a derivation of the `½` and of the lower-half-plane choice beyond the quadratic
model; the identification of `f(x_b)` with the continuum bounce action `S₀` and of `H` with the
fluctuation operator at the sampled bounce; the near-zero translation mode as `N → ∞`; an
`N`-dimensional error bound; field theory and the finite-temperature crossover.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set Matrix

namespace Coelestis.RateTheory

/-- Real part of the rotated displacement: the eigen-coordinates of nonnegative curvature,
`Σ_{κᵢ ≥ 0} yᵢ vᵢ`. -/
noncomputable def saddleContourRe {ι : Type*} [Fintype ι] (v : ι → ι → ℝ) (κ : ι → ℝ)
    (y : ι → ℝ) : ι → ℝ :=
  ∑ i, (if κ i < 0 then 0 else y i) • v i

/-- Imaginary part of the rotated displacement: the negative-curvature eigen-coordinates
rotated `yᵢ ↦ −i yᵢ`, `−Σ_{κᵢ < 0} yᵢ vᵢ`. -/
noncomputable def saddleContourIm {ι : Type*} [Fintype ι] (v : ι → ι → ℝ) (κ : ι → ℝ)
    (y : ι → ℝ) : ι → ℝ :=
  ∑ i, (if κ i < 0 then -y i else 0) • v i

/-- The point `z(y) = x_b + Σᵢ rᵢ yᵢ vᵢ` of the rotated contour through the barrier saddle,
`rᵢ = rotationFactor κᵢ`. -/
noncomputable def saddleContourPoint {ι : Type*} [Fintype ι] (xb : ι → ℝ) (v : ι → ι → ℝ)
    (κ : ι → ℝ) (y : ι → ℝ) : ι → ℂ :=
  fun j => ((xb j + saddleContourRe v κ y j : ℝ) : ℂ) + Complex.I * (saddleContourIm v κ y j : ℂ)

/-- **Barrier contribution of the action in `N` dimensions.** One half of `∫ e^{−F(z)/ħ} dz`
over the rotated contour `z(y)`, with `dz = ∏ᵢ rᵢ dy` in the orthonormal eigen-coordinates.
The half and the rotation are the Langer/Callan–Coleman prescription, as in
`rotatedSaddleIntegral`; the integrand is the action, not its quadratic model. -/
noncomputable def saddleContourIntegral {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℂ)
    (xb : ι → ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ) (ħ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ y : ι → ℝ, Complex.exp (-F (saddleContourPoint xb v κ y) / ħ) *
    ∏ i, rotationFactor (κ i)

/-- The `N`-bead rate `Γ = (2/ħ) Im F = −2 arg(Z₀ + Z_b)` with the barrier contribution taken
from the continued action `F`. -/
noncomputable def saddleContourImFRate {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (F : (ι → ℂ) → ℂ) (xb : ι → ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ) (ħ : ℝ) : ℝ :=
  -2 * Complex.arg ((ringPolymerPartition f ħ : ℂ) + saddleContourIntegral F xb v κ ħ)

/-! ### Laplace's method with a complex phase in `ℝᴺ` -/

/-- The modulus of `e^{−(A + iB)/ħ}` is `e^{−A/ħ}`. -/
private theorem norm_exp_phase_pi (A B ħ : ℝ) :
    ‖Complex.exp (-((A : ℂ) + (B : ℂ) * Complex.I) / ħ)‖ = Real.exp (-A / ħ) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show -((A : ℂ) + (B : ℂ) * Complex.I) / (ħ : ℂ) =
      ((-A / ħ : ℝ) : ℂ) + ((-B / ħ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp

/-- The sup norm squared is at most `hᵀh`. -/
private theorem norm_sq_le_dotProduct_pi {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    ‖h‖ ^ 2 ≤ h ⬝ᵥ h := by
  have hNonneg : 0 ≤ h ⬝ᵥ h := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hLe : ‖h‖ ≤ Real.sqrt (h ⬝ᵥ h) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    simp only [dotProduct, sq]
    exact Finset.single_le_sum (f := fun j => h j * h j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  calc ‖h‖ ^ 2 ≤ Real.sqrt (h ⬝ᵥ h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLe 2
    _ = h ⬝ᵥ h := Real.sq_sqrt hNonneg

/-- `e^{−η/ħ} / (√ħ)ᴺ → 0` as `ħ → 0⁺`. -/
private theorem tendsto_exp_neg_div_div_sqrt_pow_pi (η : ℝ) (hη : 0 < η) (n : ℕ) :
    Tendsto (fun ħ : ℝ => Real.exp (-η / ħ) / Real.sqrt ħ ^ n) (𝓝[>] 0) (𝓝 0) := by
  have hBase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 / 2) * n) η hη).comp
    tendsto_inv_nhdsGT_zero
  refine hBase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  simp only [Function.comp]
  rw [Real.rpow_mul_natCast (inv_nonneg.2 hħ'.le), ← Real.sqrt_eq_rpow, Real.sqrt_inv,
    inv_pow, div_eq_mul_inv, mul_comm, div_eq_mul_inv, neg_mul]

/-- `ℝᴺ`-Gaussian `e^{−a hᵀh}` is integrable for `a > 0`. -/
private theorem integrable_exp_neg_dotProduct_pi {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 < a) :
    Integrable (fun y : ι → ℝ => Real.exp (-a * (y ⬝ᵥ y))) := by
  have h := Integrable.fintype_prod (f := fun (_ : ι) (t : ℝ) => Real.exp (-a * t ^ 2))
    (μ := fun _ => (volume : Measure ℝ)) (fun _ => integrable_exp_neg_mul_sq ha)
  rw [← volume_pi] at h
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [dotProduct, Finset.mul_sum, ← Real.exp_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- A second-order Taylor bound gives the limit of the rescaled increment:
`(g(x₀ + √ħ y) − g(x₀))/ħ → yᵀBy/2`. -/
private theorem tendsto_div_of_taylor_pi {ι : Type*} [Fintype ι] (g : (ι → ℝ) → ℝ)
    (x₀ : ι → ℝ) (B : Matrix ι ι ℝ)
    (hTay : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
      |g (x₀ + h) - g x₀ - h ⬝ᵥ (B *ᵥ h) / 2| ≤ ε * ‖h‖ ^ 2) (y : ι → ℝ) :
    Tendsto (fun ħ : ℝ => (g (x₀ + Real.sqrt ħ • y) - g x₀) / ħ) (𝓝[>] 0)
      (𝓝 ((y ⬝ᵥ (B *ᵥ y)) / 2)) := by
  have hArg : Tendsto (fun ħ : ℝ => Real.sqrt ħ • y) (𝓝[>] 0) (𝓝 0) := by
    have hC : Continuous fun ħ : ℝ => Real.sqrt ħ • y := by fun_prop
    simpa using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  set ε' : ℝ := ε / (2 * (‖y‖ ^ 2 + 1)) with hε'
  have hε'pos : 0 < ε' := by positivity
  obtain ⟨δ', hδ', hT'⟩ := hTay ε' hε'pos
  have hSmall : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖Real.sqrt ħ • y‖ < δ' :=
    (continuous_norm.tendsto 0 |>.comp hArg |>.eventually
      (gt_mem_nhds (by rw [norm_zero]; exact hδ')))
  filter_upwards [hSmall, self_mem_nhdsWithin] with ħ hSm hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  have hTT := hT' _ hSm
  have hQf : (Real.sqrt ħ • y) ⬝ᵥ (B *ᵥ (Real.sqrt ħ • y)) = ħ * (y ⬝ᵥ (B *ᵥ y)) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt hħ'.le]
  have hNs : ‖Real.sqrt ħ • y‖ ^ 2 = ħ * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hħ'.le]
  rw [hQf, hNs] at hTT
  rw [Real.dist_eq]
  have hEq : (g (x₀ + Real.sqrt ħ • y) - g x₀) / ħ - (y ⬝ᵥ (B *ᵥ y)) / 2 =
      (g (x₀ + Real.sqrt ħ • y) - g x₀ - ħ * (y ⬝ᵥ (B *ᵥ y)) / 2) / ħ := by
    field_simp
  rw [hEq, abs_div, abs_of_pos hħ', div_lt_iff₀ hħ']
  have hk : ε' * ‖y‖ ^ 2 < ε := by
    have hy : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
    rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_lt_mul_of_pos_left hk hħ']

/-- **Laplace's method with a complex phase in `ℝᴺ` (Taylor form).** Let `R` have a separated
global minimum at `x₀` with second-order expansion `R(x₀ + h) = R(x₀) + hᵀAh/2 + o(‖h‖²)`,
`A` positive definite, and let `P(x₀ + h) = P(x₀) + o(‖h‖²)`. Then
`∫ e^{−((R − R(x₀)) + i(P − P(x₀)))/ħ} / √((2πħ)ᴺ/det A) → 1` as `ħ → 0⁺`. -/
theorem laplace_asymptotic_pi_complex_phase_of_taylor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R P : (ι → ℝ) → ℝ) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (hRCont : Continuous R) (hPCont : Continuous P)
    (hRTay : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
      |R (x₀ + h) - R x₀ - h ⬝ᵥ (A *ᵥ h) / 2| ≤ ε * ‖h‖ ^ 2)
    (hPTay : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ → |P (x₀ + h) - P x₀| ≤ ε * ‖h‖ ^ 2)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → R x₀ + η ≤ R x)
    (hInt : Integrable (fun x => Real.exp (-(R x - R x₀)))) :
    Tendsto (fun ħ : ℝ => (∫ x, Complex.exp (-(((R x - R x₀ : ℝ) : ℂ) +
        ((P x - P x₀ : ℝ) : ℂ) * Complex.I) / ħ)) /
      ((Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  set n := Fintype.card ι with hn
  have hMin : ∀ x, R x₀ ≤ R x := by
    intro x
    rcases eq_or_ne x x₀ with rfl | hne
    · exact le_rfl
    · obtain ⟨η, hη, hFar⟩ := hSep ‖x - x₀‖ (norm_pos_iff.2 (sub_ne_zero.2 hne))
      linarith [hFar x le_rfl]
  have hDet : 0 < A.det := hA.det_pos
  obtain ⟨c, hc, hLowA⟩ := posDef_dotProduct_lower A hA
  obtain ⟨δ, hδ, hTayδ⟩ := hRTay (c / 4) (by positivity)
  have hQuad : ∀ h : ι → ℝ, ‖h‖ < δ → c / 4 * (h ⬝ᵥ h) ≤ R (x₀ + h) - R x₀ := by
    intro h hh
    have h1 := hTayδ h hh
    have h2 := hLowA h
    have h3 := norm_sq_le_dotProduct_pi h
    have h4 := (abs_le.1 h1).1
    nlinarith
  obtain ⟨η, hη, hFar⟩ := hSep δ hδ
  set S : Set (ι → ℝ) := Metric.ball x₀ δ with hS
  have hSMeas : MeasurableSet S := measurableSet_ball
  set φ : ℝ → (ι → ℝ) → ℂ := fun ħ x => Complex.exp (-(((R x - R x₀ : ℝ) : ℂ) +
    ((P x - P x₀ : ℝ) : ℂ) * Complex.I) / ħ) with hφ
  have hφCont : ∀ ħ, Continuous (φ ħ) := fun ħ => by
    simp only [hφ]
    fun_prop
  have hφNorm : ∀ ħ x, ‖φ ħ x‖ = Real.exp (-(R x - R x₀) / ħ) := fun ħ x =>
    norm_exp_phase_pi _ _ _
  have hφInt : ∀ ħ, 0 < ħ → ħ ≤ 1 → Integrable (φ ħ) := by
    intro ħ hħ hħ1
    refine hInt.mono' (hφCont ħ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hu : 0 ≤ R x - R x₀ := sub_nonneg.2 (hMin x)
    rw [hφNorm]
    apply Real.exp_le_exp.2
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hħ]
    nlinarith
  set Fn : ℝ → (ι → ℝ) → ℂ := fun ħ y => S.indicator (φ ħ) (x₀ + Real.sqrt ħ • y) with hFn
  set Nn : ℝ → ℂ := fun ħ => ∫ y, Fn ħ y with hNn
  set far : ℝ → ℂ := fun ħ => ∫ x in Sᶜ, φ ħ x with hfar
  have hDetQ : 0 < (2 * π) ^ n / A.det := by positivity
  -- Splitting and rescaling.
  have hSplit : ∀ ħ, 0 < ħ → ħ ≤ 1 →
      (∫ x, φ ħ x) / ((Real.sqrt ((2 * π * ħ) ^ n / A.det) : ℝ) : ℂ) =
        (Nn ħ + far ħ / ((Real.sqrt ħ ^ n : ℝ) : ℂ)) /
          ((Real.sqrt ((2 * π) ^ n / A.det) : ℝ) : ℂ) := by
    intro ħ hħ hħ1
    have hsq : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
    have hsqn : 0 < Real.sqrt ħ ^ n := pow_pos hsq n
    have hNear : ∫ x in S, φ ħ x = ((Real.sqrt ħ ^ n : ℝ) : ℂ) * Nn ħ := by
      rw [← integral_indicator hSMeas]
      simp only [hNn, hFn]
      rw [Measure.integral_comp_smul volume (fun z => S.indicator (φ ħ) (x₀ + z)) (Real.sqrt ħ),
        integral_add_left_eq_self, Module.finrank_fintype_fun_eq_card, ← hn,
        abs_of_pos (inv_pos.2 hsqn), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hsqn.ne', Complex.ofReal_one, one_mul]
    have hSqrt : Real.sqrt ((2 * π * ħ) ^ n / A.det) =
        Real.sqrt ħ ^ n * Real.sqrt ((2 * π) ^ n / A.det) := by
      have hPow : Real.sqrt (ħ ^ n) = Real.sqrt ħ ^ n := by
        rw [← Real.sqrt_sq (pow_nonneg hsq.le n), ← pow_mul, mul_comm, pow_mul,
          Real.sq_sqrt hħ.le]
      rw [← hPow, ← Real.sqrt_mul (pow_nonneg hħ.le n)]
      congr 1
      rw [mul_pow]
      ring
    rw [← integral_add_compl hSMeas (hφInt ħ hħ hħ1), hNear, hSqrt]
    have hc' : 0 < Real.sqrt ((2 * π) ^ n / A.det) := Real.sqrt_pos.2 hDetQ
    have h1 : ((Real.sqrt ħ ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsqn.ne'
    have h2 : ((Real.sqrt ((2 * π) ^ n / A.det) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 hc'.ne'
    rw [Complex.ofReal_mul]
    field_simp
    rfl
  -- Dominated convergence for the near region.
  have hNlim : Tendsto Nn (𝓝[>] 0)
      (𝓝 (∫ y, ((Real.exp (-(y ⬝ᵥ (A *ᵥ y)) / (2 * 1)) : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => Real.exp (-(c / 4) * (y ⬝ᵥ y))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ħ =>
        (((hφCont ħ).measurable.indicator hSMeas).comp
          (by fun_prop : Measurable fun y : ι → ℝ => x₀ + Real.sqrt ħ • y)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
      refine Eventually.of_forall fun y => ?_
      simp only [hFn]
      by_cases hIn : x₀ + Real.sqrt ħ • y ∈ S
      · rw [indicator_of_mem hIn, hφNorm]
        have hh : ‖Real.sqrt ħ • y‖ < δ := by
          simpa [hS, Metric.mem_ball, dist_eq_norm] using hIn
        have hLow := hQuad _ hh
        have hDot : (Real.sqrt ħ • y) ⬝ᵥ (Real.sqrt ħ • y) = ħ * (y ⬝ᵥ y) := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            Real.mul_self_sqrt hħ.1.le]
        rw [hDot] at hLow
        apply Real.exp_le_exp.2
        rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hħ.1]
        linarith
      · rw [indicator_of_notMem hIn, norm_zero]
        positivity
    · exact integrable_exp_neg_dotProduct_pi (c / 4) (by positivity)
    · refine Eventually.of_forall fun y => ?_
      have hArg : Tendsto (fun ħ : ℝ => Real.sqrt ħ • y) (𝓝[>] 0) (𝓝 0) := by
        have hC : Continuous fun ħ : ℝ => Real.sqrt ħ • y := by fun_prop
        simpa using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
      have hExpoR := tendsto_div_of_taylor_pi R x₀ A hRTay y
      have hPTay0 : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
          |P (x₀ + h) - P x₀ - h ⬝ᵥ ((0 : Matrix ι ι ℝ) *ᵥ h) / 2| ≤ ε * ‖h‖ ^ 2 := by
        intro ε hε
        obtain ⟨δ', hδ', h'⟩ := hPTay ε hε
        exact ⟨δ', hδ', fun h hh => by simpa using h' h hh⟩
      have hExpoP := tendsto_div_of_taylor_pi P x₀ 0 hPTay0 y
      simp only [zero_mulVec, dotProduct_zero, zero_div] at hExpoP
      have hC : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-(((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I)) := by
        fun_prop
      have hLim := (hC.tendsto ((y ⬝ᵥ (A *ᵥ y)) / 2, 0)).comp (hExpoR.prodMk_nhds hExpoP)
      have hTarget : Complex.exp (-((((y ⬝ᵥ (A *ᵥ y)) / 2 : ℝ) : ℂ) +
          ((0 : ℝ) : ℂ) * Complex.I)) =
          ((Real.exp (-(y ⬝ᵥ (A *ᵥ y)) / (2 * 1)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hTarget] at hLim
      refine hLim.congr' ?_
      have hSmall : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖Real.sqrt ħ • y‖ < δ :=
        (continuous_norm.tendsto 0 |>.comp hArg |>.eventually
          (gt_mem_nhds (by rw [norm_zero]; exact hδ)))
      filter_upwards [hSmall, self_mem_nhdsWithin] with ħ hSm hħ
      have hħ' : (0 : ℝ) < ħ := hħ
      have hIn : x₀ + Real.sqrt ħ • y ∈ S := by
        simpa [hS, Metric.mem_ball, dist_eq_norm] using hSm
      simp only [hFn, indicator_of_mem hIn, hφ, Function.comp]
      congr 1
      push_cast
      ring
  -- The far region is exponentially small.
  set K : ℝ := ∫ x, Real.exp (-(R x - R x₀)) with hK
  have hFarBound : ∀ ħ, 0 < ħ → ħ ≤ 1 →
      ‖far ħ / ((Real.sqrt ħ ^ n : ℝ) : ℂ)‖ ≤
        Real.exp η * K * (Real.exp (-η / ħ) / Real.sqrt ħ ^ n) := by
    intro ħ hħ hħ1
    have hBoundInt : Integrable (fun x => Real.exp η * Real.exp (-η / ħ) *
        Real.exp (-(R x - R x₀))) := hInt.const_mul _
    have hFarLe : ‖far ħ‖ ≤ Real.exp η * Real.exp (-η / ħ) * K := by
      calc ‖far ħ‖ ≤ ∫ x in Sᶜ, Real.exp η * Real.exp (-η / ħ) *
              Real.exp (-(R x - R x₀)) := by
            refine norm_integral_le_of_norm_le hBoundInt.integrableOn ?_
            refine (ae_restrict_iff' hSMeas.compl).2 (Eventually.of_forall fun x hx => ?_)
            have hxFar : δ ≤ ‖x - x₀‖ := by
              simpa [hS, Metric.mem_ball, dist_eq_norm] using hx
            have hu := hFar x hxFar
            rw [hφNorm, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.2
            have hw : 1 ≤ ħ⁻¹ := one_le_inv_iff₀.2 ⟨hħ, hħ1⟩
            simp only [div_eq_mul_inv]
            nlinarith [mul_nonneg (sub_nonneg.2 (show η ≤ R x - R x₀ by linarith))
              (sub_nonneg.2 hw)]
        _ ≤ ∫ x, Real.exp η * Real.exp (-η / ħ) * Real.exp (-(R x - R x₀)) :=
            setIntegral_le_integral hBoundInt
              (Eventually.of_forall fun x => by positivity)
        _ = Real.exp η * Real.exp (-η / ħ) * K := by
            rw [integral_const_mul]
    have hsqn : 0 < Real.sqrt ħ ^ n := pow_pos (Real.sqrt_pos.2 hħ) n
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsqn.le, div_le_iff₀ hsqn]
    calc ‖far ħ‖ ≤ Real.exp η * Real.exp (-η / ħ) * K := hFarLe
      _ = Real.exp η * K * (Real.exp (-η / ħ) / Real.sqrt ħ ^ n) * Real.sqrt ħ ^ n := by
        field_simp
  have hFarLim : Tendsto (fun ħ => far ħ / ((Real.sqrt ħ ^ n : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hMaj := (tendsto_exp_neg_div_div_sqrt_pow_pi η hη n).const_mul (Real.exp η * K)
    rw [mul_zero] at hMaj
    refine squeeze_zero_norm' ?_ hMaj
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
    exact hFarBound ħ hħ.1 hħ.2.le
  -- Combine.
  have hc' : ((Real.sqrt ((2 * π) ^ n / A.det) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hDetQ).ne'
  have hGauss : ∫ y, ((Real.exp (-(y ⬝ᵥ (A *ᵥ y)) / (2 * 1)) : ℝ) : ℂ) =
      ((Real.sqrt ((2 * π) ^ n / A.det) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, gaussian_integral_posDef A hA 1 one_pos, mul_one]
  have hAll := (hNlim.add hFarLim).div_const ((Real.sqrt ((2 * π) ^ n / A.det) : ℝ) : ℂ)
  rw [hGauss, add_zero, div_self hc'] at hAll
  refine hAll.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
  exact (hSplit ħ hħ.1 hħ.2.le).symm

/-- **Laplace's method with a complex phase in `ℝᴺ`.** Let `R` have derivative `R'`
everywhere, `R'` derivative `R''` at a separated global minimum `x₀` with
`R''(h)(h) = hᵀAh`, `A ≻ 0`, and `e^{−(R − R(x₀))}` integrable; let `P` have derivative `P'`
everywhere with `P'(x₀) = 0` and `P'` derivative `P''` at `x₀` with `P''(h)(h) = 0`. Then
`∫ e^{−((R − R(x₀)) + i(P − P(x₀)))/ħ} / √((2πħ)ᴺ/det A) → 1` as `ħ → 0⁺`. This is the
`N`-dimensional analogue of `laplace_asymptotic_complex_phase`. -/
theorem laplace_asymptotic_pi_complex_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R P : (ι → ℝ) → ℝ) (R' P' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (R'' P'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ)
    (hRDeriv : ∀ x, HasFDerivAt R (R' x) x) (hR'Deriv : HasFDerivAt R' R'' x₀)
    (hHess : ∀ h, R'' h h = h ⬝ᵥ (A *ᵥ h)) (hA : A.PosDef)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → R x₀ + η ≤ R x)
    (hInt : Integrable (fun x => Real.exp (-(R x - R x₀))))
    (hPDeriv : ∀ x, HasFDerivAt P (P' x) x) (hP'Deriv : HasFDerivAt P' P'' x₀)
    (hPHess : ∀ h, P'' h h = 0) (hPCrit : P' x₀ = 0) :
    Tendsto (fun ħ : ℝ => (∫ x, Complex.exp (-(((R x - R x₀ : ℝ) : ℂ) +
        ((P x - P x₀ : ℝ) : ℂ) * Complex.I) / ħ)) /
      ((Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  have hMin : ∀ x, R x₀ ≤ R x := by
    intro x
    rcases eq_or_ne x x₀ with rfl | hne
    · exact le_rfl
    · obtain ⟨η, hη, hFar⟩ := hSep ‖x - x₀‖ (norm_pos_iff.2 (sub_ne_zero.2 hne))
      linarith [hFar x le_rfl]
  have hRCrit : R' x₀ = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall hMin) (hRDeriv x₀)
  have hRTay : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
      |R (x₀ + h) - R x₀ - h ⬝ᵥ (A *ᵥ h) / 2| ≤ ε * ‖h‖ ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := taylor_second_order_pi R R' R'' x₀ hRDeriv hR'Deriv hRCrit ε hε
    exact ⟨δ, hδ, fun k hk => by simpa [hHess] using h k hk⟩
  have hPTay : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ → |P (x₀ + h) - P x₀| ≤ ε * ‖h‖ ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := taylor_second_order_pi P P' P'' x₀ hPDeriv hP'Deriv hPCrit ε hε
    exact ⟨δ, hδ, fun k hk => by simpa [hPHess] using h k hk⟩
  exact laplace_asymptotic_pi_complex_phase_of_taylor R P x₀ A hA
    (continuous_iff_continuousAt.2 fun x => (hRDeriv x).continuousAt)
    (continuous_iff_continuousAt.2 fun x => (hPDeriv x).continuousAt) hRTay hPTay hSep hInt

/-! ### Second-order Taylor bound for a holomorphic function on `ℂᴺ` -/

/-- If `F' z₀ = 0` and `F'` has complex derivative `F''` at `z₀`, then
`F(z₀ + h) − F(z₀) − F''(h)(h)/2 = o(‖h‖²)`. -/
private theorem taylor_second_order_complex_pi {ι : Type*} [Fintype ι] (F : (ι → ℂ) → ℂ)
    (F' : (ι → ℂ) → ((ι → ℂ) →L[ℂ] ℂ)) (F'' : (ι → ℂ) →L[ℂ] ((ι → ℂ) →L[ℂ] ℂ))
    (z₀ : ι → ℂ) (hFDeriv : ∀ z, HasFDerivAt F (F' z) z) (hF'Deriv : HasFDerivAt F' F'' z₀)
    (hCrit : F' z₀ = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℂ, ‖h‖ < δ →
      ‖F (z₀ + h) - F z₀ - F'' h h / 2‖ ≤ ε * ‖h‖ ^ 2 := by
  intro ε hε
  have hO := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hF'Deriv).def hε
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.1 hO
  refine ⟨δ, hδ, fun h hh => ?_⟩
  set φ : ℝ → ℂ := fun t => F (z₀ + (t : ℂ) • h) - ((t ^ 2 / 2 : ℝ) : ℂ) * F'' h h with hφ
  set φ' : ℝ → ℂ := fun t => F' (z₀ + (t : ℂ) • h) h - (t : ℂ) * F'' h h with hφ'
  have hφDeriv : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have hPath : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) • h) h t := by
      have h0 := ((hasDerivAt_id t).ofReal_comp.smul_const h).const_add z₀
      simpa using h0
    have h1 := ((hFDeriv (z₀ + (t : ℂ) • h)).restrictScalars ℝ).comp_hasDerivAt t hPath
    have h2 := (((hasDerivAt_pow 2 t).div_const 2).ofReal_comp).mul_const (F'' h h)
    refine (h1.sub h2).congr_deriv ?_
    simp only [hφ', ContinuousLinearMap.coe_restrictScalars']
    push_cast
    ring
  have hBound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ ε * ‖h‖ ^ 2 := by
    intro t ht
    have hth : ‖(t : ℂ) • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have hd : dist ((t : ℂ) • h) 0 < δ := by rw [dist_zero_right]; exact hth.trans_lt hh
    have hT := hBall hd
    rw [hCrit, sub_zero] at hT
    have hEq : φ' t = (F' (z₀ + (t : ℂ) • h) - F'' ((t : ℂ) • h)) h := by
      simp [hφ']
    rw [hEq]
    calc ‖(F' (z₀ + (t : ℂ) • h) - F'' ((t : ℂ) • h)) h‖
        ≤ ‖F' (z₀ + (t : ℂ) • h) - F'' ((t : ℂ) • h)‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖(t : ℂ) • h‖ * ‖h‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ ≤ ε * ‖h‖ * ‖h‖ := by gcongr
      _ = ε * ‖h‖ ^ 2 := by ring
  have hMVT := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hφDeriv t).hasDerivWithinAt) hBound 1 ⟨zero_le_one, le_rfl⟩
  have hRw : φ 1 - φ 0 = F (z₀ + h) - F z₀ - F'' h h / 2 := by
    simp only [hφ, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]
    push_cast
    ring
  rw [hRw, sub_zero, mul_one] at hMVT
  exact hMVT

/-! ### The rotated contour and the eigen-data -/

/-- `x ↦ (x : ℂᴺ)` as a real continuous linear map. -/
private noncomputable def ofRealVecCLM (ι : Type*) [Fintype ι] : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

private theorem ofRealVecCLM_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ofRealVecCLM ι x = fun j => (x j : ℂ) := rfl

/-- Quadratic form in orthonormal eigen-coordinates:
`(Σ cᵢ vᵢ)ᵀ H (Σ dᵢ vᵢ) = Σ cᵢ dᵢ κᵢ`. -/
private theorem eigen_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ)
    (hOrth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hEig : ∀ i, H *ᵥ v i = κ i • v i) (c d : ι → ℝ) :
    (∑ i, c i • v i) ⬝ᵥ (H *ᵥ ∑ i, d i • v i) = ∑ i, c i * d i * κ i := by
  rw [mulVec_sum]
  simp only [mulVec_smul, hEig, smul_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
    dotProduct_smul, hOrth, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- A combination with coefficients bounded by `M` has sup norm at most `M Σ ‖vᵢ‖`. -/
private theorem norm_sum_smul_le {ι : Type*} [Fintype ι] (v : ι → ι → ℝ) (c : ι → ℝ) (M : ℝ)
    (hc : ∀ i, |c i| ≤ M) : ‖∑ i, c i • v i‖ ≤ M * ∑ i, ‖v i‖ := by
  calc ‖∑ i, c i • v i‖ ≤ ∑ i, ‖c i • v i‖ := norm_sum_le _ _
    _ = ∑ i, |c i| * ‖v i‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, M * ‖v i‖ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
    _ = M * ∑ i, ‖v i‖ := by rw [Finset.mul_sum]

/-- `det H = ∏ κᵢ` for an orthonormal eigenbasis. -/
private theorem det_eq_prod_of_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ)
    (hOrth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hEig : ∀ i, H *ᵥ v i = κ i • v i) : H.det = ∏ i, κ i := by
  set V : Matrix ι ι ℝ := Matrix.of fun j i => v i j with hV
  have hVV : Vᵀ * V = 1 := by
    ext i k
    have h := hOrth i k
    simp only [dotProduct] at h
    simp only [hV, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact h
  have hHV : H * V = V * diagonal κ := by
    ext j i
    have h := congrFun (hEig i) j
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_diagonal]
    simp only [hV, Matrix.mul_apply, Matrix.of_apply]
    rw [h]
    ring
  have hdetV : V.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hVV
    rw [det_mul, det_transpose, det_one, h0, mul_zero] at h
    exact zero_ne_one h
  have h := congrArg Matrix.det hHV
  rw [det_mul, det_mul, det_diagonal] at h
  exact mul_right_cancel₀ hdetV (h.trans (mul_comm _ _))

/-- The contour point is `x_b` plus the displacement `a + i b`. -/
private theorem saddleContourPoint_eq {ι : Type*} [Fintype ι] (xb : ι → ℝ) (v : ι → ι → ℝ)
    (κ : ι → ℝ) (y : ι → ℝ) :
    saddleContourPoint xb v κ y = (fun j => (xb j : ℂ)) +
      fun j => ((saddleContourRe v κ y j : ℝ) : ℂ) + Complex.I * (saddleContourIm v κ y j : ℂ) := by
  funext j
  simp only [saddleContourPoint, Pi.add_apply]
  push_cast
  ring

private theorem saddleContourRe_zero {ι : Type*} [Fintype ι] (v : ι → ι → ℝ) (κ : ι → ℝ) :
    saddleContourRe v κ 0 = 0 := by
  simp [saddleContourRe]

private theorem saddleContourIm_zero {ι : Type*} [Fintype ι] (v : ι → ι → ℝ) (κ : ι → ℝ) :
    saddleContourIm v κ 0 = 0 := by
  simp [saddleContourIm]

private theorem continuous_saddleContourPoint {ι : Type*} [Fintype ι] (xb : ι → ℝ)
    (v : ι → ι → ℝ) (κ : ι → ℝ) : Continuous (saddleContourPoint xb v κ) := by
  have hRe : Continuous (saddleContourRe v κ) := by
    unfold saddleContourRe
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases h : κ i < 0
    · simp only [h, ite_true, zero_smul]; exact continuous_const
    · simp only [h, ite_false]; fun_prop
  have hIm : Continuous (saddleContourIm v κ) := by
    unfold saddleContourIm
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases h : κ i < 0
    · simp only [h, ite_true]; fun_prop
    · simp only [h, ite_false, zero_smul]; exact continuous_const
  unfold saddleContourPoint
  refine continuous_pi fun j => ?_
  have h1 : Continuous fun y => saddleContourRe v κ y j := (continuous_apply j).comp hRe
  have h2 : Continuous fun y => saddleContourIm v κ y j := (continuous_apply j).comp hIm
  fun_prop

/-! ### Cauchy–Riemann identification of the continued action -/

/-- On real vectors the complex derivative of the continuation is the real derivative. -/
private theorem continuation_deriv_real {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ)) (F : (ι → ℂ) → ℂ) (F' : (ι → ℂ) → ((ι → ℂ) →L[ℂ] ℂ))
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hExt : ∀ x : ι → ℝ, F (fun j => (x j : ℂ)) = f x)
    (hFDeriv : ∀ z, HasFDerivAt F (F' z) z) (x h : ι → ℝ) :
    F' (fun j => (x j : ℂ)) (fun j => (h j : ℂ)) = (f' x h : ℂ) := by
  have h1 : HasFDerivAt (fun y => F (ofRealVecCLM ι y))
      (((F' (ofRealVecCLM ι x)).restrictScalars ℝ).comp (ofRealVecCLM ι)) x :=
    ((hFDeriv _).restrictScalars ℝ).comp x (ofRealVecCLM ι).hasFDerivAt
  have h2 : HasFDerivAt (fun y => F (ofRealVecCLM ι y)) (Complex.ofRealCLM.comp (f' x)) x := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp x (hfDeriv x)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Function.comp, ofRealVecCLM_apply, hExt, Complex.ofRealCLM_apply]
  have h3 := congrArg (fun L : (ι → ℝ) →L[ℝ] ℂ => L h) (h1.unique h2)
  simpa [ofRealVecCLM_apply] using h3

/-- On real vectors the second complex derivative of the continuation is the real one. -/
private theorem continuation_second_deriv_real {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ)) (fb'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (xb : ι → ℝ)
    (F : (ι → ℂ) → ℂ) (F' : (ι → ℂ) → ((ι → ℂ) →L[ℂ] ℂ))
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Barrier : HasFDerivAt f' fb'' xb)
    (hExt : ∀ x : ι → ℝ, F (fun j => (x j : ℂ)) = f x)
    (hFDeriv : ∀ z, HasFDerivAt F (F' z) z)
    (hF'Diff : DifferentiableAt ℂ F' (fun j => (xb j : ℂ))) (k h : ι → ℝ) :
    fderiv ℂ F' (fun j => (xb j : ℂ)) (fun j => (k j : ℂ)) (fun j => (h j : ℂ)) =
      (fb'' k h : ℂ) := by
  set e : ((ι → ℂ) →L[ℂ] ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.apply ℂ ℂ (ofRealVecCLM ι h)).restrictScalars ℝ with he
  have d1 : HasFDerivAt (fun y => e (F' (ofRealVecCLM ι y)))
      (e.comp (((fderiv ℂ F' (ofRealVecCLM ι xb)).restrictScalars ℝ).comp (ofRealVecCLM ι)))
      xb :=
    e.hasFDerivAt.comp xb ((hF'Diff.hasFDerivAt.restrictScalars ℝ).comp xb
      (ofRealVecCLM ι).hasFDerivAt)
  have d2 : HasFDerivAt (fun y => e (F' (ofRealVecCLM ι y)))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ h).comp fb'')) xb := by
    have d := Complex.ofRealCLM.hasFDerivAt.comp xb
      ((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp xb hf'Barrier)
    refine d.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [he, Function.comp, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, ofRealVecCLM_apply, Complex.ofRealCLM_apply]
    exact continuation_deriv_real f f' F F' hfDeriv hExt hFDeriv y h
  have h3 := congrArg (fun L : (ι → ℝ) →L[ℝ] ℂ => L k) (d1.unique d2)
  simpa [he, ofRealVecCLM_apply] using h3

/-- A complex-linear form on `ℂᴺ` vanishing on real vectors vanishes. -/
private theorem clm_eq_zero_of_real {ι : Type*} [Fintype ι] (L : (ι → ℂ) →L[ℂ] ℂ)
    (hL : ∀ x : ι → ℝ, L (fun j => (x j : ℂ)) = 0) : L = 0 := by
  ext1 z
  have hz : z = (fun j => ((z j).re : ℂ)) + Complex.I • fun j => ((z j).im : ℂ) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im (z j)).symm
  rw [hz, map_add, map_smul, hL, hL, smul_zero, add_zero, zero_apply]

/-- The second complex derivative on the contour displacement `a + i b`:
`F''(a + ib)(a + ib) = Σ |κᵢ| yᵢ²`. -/
private theorem second_deriv_on_contour {ι : Type*} [Fintype ι] [DecidableEq ι]
    (fb'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (H : Matrix ι ι ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ)
    (hHessB : ∀ h, fb'' h h = h ⬝ᵥ (H *ᵥ h))
    (hOrth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hEig : ∀ i, H *ᵥ v i = κ i • v i)
    (B : (ι → ℂ) →L[ℂ] ((ι → ℂ) →L[ℂ] ℂ))
    (hB : ∀ k h : ι → ℝ, B (fun j => (k j : ℂ)) (fun j => (h j : ℂ)) = (fb'' k h : ℂ))
    (y : ι → ℝ) :
    B (fun j => ((saddleContourRe v κ y j : ℝ) : ℂ) + Complex.I * (saddleContourIm v κ y j : ℂ))
      (fun j => ((saddleContourRe v κ y j : ℝ) : ℂ) + Complex.I * (saddleContourIm v κ y j : ℂ)) =
      ((∑ i, |κ i| * y i ^ 2 : ℝ) : ℂ) := by
  set a := saddleContourRe v κ y with ha
  set b := saddleContourIm v κ y with hb
  set ca : ι → ℝ := fun i => if κ i < 0 then 0 else y i with hca
  set cb : ι → ℝ := fun i => if κ i < 0 then -y i else 0 with hcb
  have haSum : a = ∑ i, ca i • v i := rfl
  have hbSum : b = ∑ i, cb i • v i := rfl
  have hz : (fun j => ((a j : ℝ) : ℂ) + Complex.I * (b j : ℂ)) =
      (fun j => (a j : ℂ)) + Complex.I • fun j => (b j : ℂ) := by
    funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- polarization: the cross term `B a b + B b a` is real and equals `2 aᵀHb = 0`.
  have hCross : fb'' a b + fb'' b a = 0 := by
    have hpol : fb'' a b + fb'' b a = fb'' (a + b) (a + b) - fb'' a a - fb'' b b := by
      simp only [map_add, add_apply]; ring
    have hsum : a + b = ∑ i, (ca i + cb i) • v i := by
      rw [haSum, hbSum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
    rw [hpol, hHessB, hHessB, hHessB, hsum, haSum, hbSum, eigen_quadratic H v κ hOrth hEig,
      eigen_quadratic H v κ hOrth hEig, eigen_quadratic H v κ hOrth hEig,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [hca, hcb]
    split_ifs <;> ring
  have hDiag : fb'' a a - fb'' b b = ∑ i, |κ i| * y i ^ 2 := by
    rw [hHessB, hHessB, haSum, hbSum, eigen_quadratic H v κ hOrth hEig,
      eigen_quadratic H v κ hOrth hEig, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hca, hcb]
    split_ifs with hneg
    · rw [abs_of_neg hneg]; ring
    · rw [abs_of_nonneg (not_lt.1 hneg)]; ring
  rw [hz]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hB]
  have hCrossC : (fb'' a b : ℂ) + (fb'' b a : ℂ) = 0 := by exact_mod_cast hCross
  rw [← hDiag]
  push_cast
  linear_combination Complex.I * hCrossC + (fb'' b b : ℂ) * Complex.I_sq

/-! ### The barrier contribution and the rate -/

/-- **Steepest-descent asymptotics of the `N`-dimensional barrier contribution of the action.**
For a critical point `x_b` of `f` whose Hessian `H` has an orthonormal eigenbasis `vᵢ` with
eigenvalues `κᵢ ≠ 0`, exactly one negative, and an entire continuation `F` of `f` whose real
part on the rotated contour has a separated minimum at `y = 0`,
`Z_b(ħ) / (½ √((2πħ)ᴺ/|det H|) e^{−f(x_b)/ħ}) → −i` as `ħ → 0⁺`. -/
theorem saddleContourIntegral_asymptotic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (fb'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (xb : ι → ℝ)
    (H : Matrix ι ι ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ)
    (F : (ι → ℂ) → ℂ) (F' : (ι → ℂ) → ((ι → ℂ) →L[ℂ] ℂ))
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Barrier : HasFDerivAt f' fb'' xb)
    (hCritB : f' xb = 0) (hHessB : ∀ h, fb'' h h = h ⬝ᵥ (H *ᵥ h))
    (hOrth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hEig : ∀ i, H *ᵥ v i = κ i • v i) (hκ : ∀ i, κ i ≠ 0)
    (hOneNeg : (Finset.univ.filter fun i => κ i < 0).card = 1)
    (hExt : ∀ x : ι → ℝ, F (fun j => (x j : ℂ)) = f x)
    (hFDeriv : ∀ z, HasFDerivAt F (F' z) z)
    (hF'Diff : DifferentiableAt ℂ F' (fun j => (xb j : ℂ)))
    (hSepC : ∀ δ > 0, ∃ η > 0, ∀ y : ι → ℝ, δ ≤ ‖y‖ →
      f xb + η ≤ (F (saddleContourPoint xb v κ y)).re)
    (hIntC : Integrable (fun y : ι → ℝ =>
      Real.exp (-((F (saddleContourPoint xb v κ y)).re - f xb)))) :
    Tendsto (fun ħ => saddleContourIntegral F xb v κ ħ /
      ((1 / 2 * Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / |H.det|) *
        Real.exp (-f xb / ħ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (-Complex.I)) := by
  set xbC : ι → ℂ := fun j => (xb j : ℂ) with hxbC
  set B := fderiv ℂ F' xbC with hBdef
  have hB : ∀ k h : ι → ℝ, B (fun j => (k j : ℂ)) (fun j => (h j : ℂ)) = (fb'' k h : ℂ) :=
    continuation_second_deriv_real f f' fb'' xb F F' hfDeriv hf'Barrier hExt hFDeriv hF'Diff
  have hCritC : F' xbC = 0 := by
    refine clm_eq_zero_of_real _ fun x => ?_
    rw [hxbC, continuation_deriv_real f f' F F' hfDeriv hExt hFDeriv, hCritB]
    simp
  have hTayC := fun ε hε => taylor_second_order_complex_pi F F' B xbC hFDeriv
    hF'Diff.hasFDerivAt hCritC ε hε
  -- The diagonal Hessian of the real part along the contour.
  set D : Matrix ι ι ℝ := diagonal fun i => |κ i| with hD
  have hDpos : D.PosDef := Matrix.posDef_diagonal_iff.2 fun i => abs_pos.2 (hκ i)
  have hDetH : H.det = ∏ i, κ i := det_eq_prod_of_eigen H v κ hOrth hEig
  have hDetD : D.det = |H.det| := by
    rw [hD, det_diagonal, hDetH, Finset.abs_prod]
  have hQuadD : ∀ y : ι → ℝ, y ⬝ᵥ (D *ᵥ y) = ∑ i, |κ i| * y i ^ 2 := by
    intro y
    simp only [hD, mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ => by ring
  set Φ : (ι → ℝ) → ℂ := fun y => F (saddleContourPoint xb v κ y) with hΦ
  set R : (ι → ℝ) → ℝ := fun y => (Φ y).re with hR
  set P : (ι → ℝ) → ℝ := fun y => (Φ y).im with hP
  have hPt0 : saddleContourPoint xb v κ 0 = xbC := by
    rw [saddleContourPoint_eq, saddleContourRe_zero, saddleContourIm_zero]
    funext j
    simp [hxbC]
  have hΦ0 : Φ 0 = f xb := by simp only [hΦ, hPt0, hxbC, hExt]
  have hR0 : R 0 = f xb := by simp only [hR, hΦ0, Complex.ofReal_re]
  have hP0 : P 0 = 0 := by simp only [hP, hΦ0, Complex.ofReal_im]
  have hFCont : Continuous F := continuous_iff_continuousAt.2 fun z => (hFDeriv z).continuousAt
  have hΦCont : Continuous Φ := hFCont.comp (continuous_saddleContourPoint xb v κ)
  -- Norm of the contour displacement.
  set Kv : ℝ := 2 * ∑ i, ‖v i‖ + 1 with hKv
  have hKvpos : 0 < Kv := by positivity
  have hDispNorm : ∀ y : ι → ℝ, ‖(fun j => ((saddleContourRe v κ y j : ℝ) : ℂ) +
      Complex.I * (saddleContourIm v κ y j : ℂ))‖ ≤ Kv * ‖y‖ := by
    intro y
    have hcoef : ∀ i, |(if κ i < 0 then (0 : ℝ) else y i)| ≤ ‖y‖ := by
      intro i; split_ifs
      · simp
      · exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm y i)
    have hcoef' : ∀ i, |(if κ i < 0 then -y i else (0 : ℝ))| ≤ ‖y‖ := by
      intro i; split_ifs
      · rw [abs_neg]; exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm y i)
      · simp
    have hA := norm_sum_smul_le v _ _ hcoef
    have hBn := norm_sum_smul_le v _ _ hcoef'
    have hS : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    calc ‖((saddleContourRe v κ y j : ℝ) : ℂ) + Complex.I * (saddleContourIm v κ y j : ℂ)‖
        ≤ ‖((saddleContourRe v κ y j : ℝ) : ℂ)‖ +
            ‖Complex.I * (saddleContourIm v κ y j : ℂ)‖ := norm_add_le _ _
      _ = |saddleContourRe v κ y j| + |saddleContourIm v κ y j| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖saddleContourRe v κ y‖ + ‖saddleContourIm v κ y‖ := by
          gcongr
          · exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (saddleContourRe v κ y) j)
          · exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (saddleContourIm v κ y) j)
      _ ≤ ‖y‖ * ∑ i, ‖v i‖ + ‖y‖ * ∑ i, ‖v i‖ := add_le_add hA hBn
      _ ≤ Kv * ‖y‖ := by
          rw [hKv]; nlinarith [norm_nonneg y]
  -- Second-order expansion of the phase on the contour.
  have hΦTay : ∀ ε > 0, ∃ δ > 0, ∀ y : ι → ℝ, ‖y‖ < δ →
      ‖Φ y - f xb - ((∑ i, |κ i| * y i ^ 2 : ℝ) : ℂ) / 2‖ ≤ ε * ‖y‖ ^ 2 := by
    intro ε hε
    obtain ⟨δ', hδ', h'⟩ := hTayC (ε / Kv ^ 2) (by positivity)
    refine ⟨δ' / Kv, by positivity, fun y hy => ?_⟩
    set z : ι → ℂ := fun j => ((saddleContourRe v κ y j : ℝ) : ℂ) +
      Complex.I * (saddleContourIm v κ y j : ℂ) with hz
    have hzn : ‖z‖ ≤ Kv * ‖y‖ := hDispNorm y
    have hzδ : ‖z‖ < δ' := by
      calc ‖z‖ ≤ Kv * ‖y‖ := hzn
        _ < Kv * (δ' / Kv) := mul_lt_mul_of_pos_left hy hKvpos
        _ = δ' := by field_simp
    have hT := h' z hzδ
    have hEq : Φ y - f xb - ((∑ i, |κ i| * y i ^ 2 : ℝ) : ℂ) / 2 =
        F (xbC + z) - F xbC - B z z / 2 := by
      rw [second_deriv_on_contour fb'' H v κ hHessB hOrth hEig B hB y]
      simp only [hΦ, saddleContourPoint_eq, hxbC, hExt, ← hz]
    rw [hEq]
    calc ‖F (xbC + z) - F xbC - B z z / 2‖ ≤ ε / Kv ^ 2 * ‖z‖ ^ 2 := hT
      _ ≤ ε / Kv ^ 2 * (Kv * ‖y‖) ^ 2 := by gcongr
      _ = ε * ‖y‖ ^ 2 := by field_simp
  have hRTay : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
      |R (0 + h) - R 0 - h ⬝ᵥ (D *ᵥ h) / 2| ≤ ε * ‖h‖ ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hΦTay ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have hre : R (0 + y) - R 0 - y ⬝ᵥ (D *ᵥ y) / 2 =
        (Φ y - f xb - ((∑ i, |κ i| * y i ^ 2 : ℝ) : ℂ) / 2).re := by
      simp only [zero_add, hR, hΦ0, hQuadD, Complex.sub_re, Complex.ofReal_re,
        Complex.div_ofNat_re]
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans (h y hy)
  have hPTay : ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
      |P (0 + h) - P 0| ≤ ε * ‖h‖ ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hΦTay ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have him : P (0 + y) - P 0 =
        (Φ y - f xb - ((∑ i, |κ i| * y i ^ 2 : ℝ) : ℂ) / 2).im := by
      simp only [zero_add, hP, hΦ0, Complex.sub_im, Complex.ofReal_im, Complex.div_ofNat_im,
        zero_div, sub_zero]
    rw [him]
    exact (Complex.abs_im_le_norm _).trans (h y hy)
  have hSep : ∀ δ > 0, ∃ η > 0, ∀ y, δ ≤ ‖y - 0‖ → R 0 + η ≤ R y := by
    intro δ hδ
    obtain ⟨η, hη, h⟩ := hSepC δ hδ
    exact ⟨η, hη, fun y hy => by rw [hR0]; exact h y (by simpa using hy)⟩
  have hInt : Integrable (fun y => Real.exp (-(R y - R 0))) := by
    rw [hR0]; exact hIntC
  have hLap := laplace_asymptotic_pi_complex_phase_of_taylor R P 0 D hDpos
    (Complex.continuous_re.comp hΦCont) (Complex.continuous_im.comp hΦCont) hRTay hPTay hSep
    hInt
  rw [hDetD] at hLap
  have hLim := hLap.const_mul (-Complex.I)
  rw [mul_one] at hLim
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  have hProdR : ∏ i, rotationFactor (κ i) = -Complex.I := by
    unfold rotationFactor
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hOneNeg, pow_one]
  have hPt : ∀ y : ι → ℝ, Complex.exp (-F (saddleContourPoint xb v κ y) / ħ) *
      ∏ i, rotationFactor (κ i) =
      ((Real.exp (-f xb / ħ) : ℝ) : ℂ) *
        Complex.exp (-(((R y - R 0 : ℝ) : ℂ) + ((P y - P 0 : ℝ) : ℂ) * Complex.I) / ħ) *
        (-Complex.I) := by
    intro y
    rw [hProdR]
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hz : F (saddleContourPoint xb v κ y) = ((R y : ℝ) : ℂ) + ((P y : ℝ) : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    rw [hz, hR0, hP0]
    push_cast
    ring
  have hsq : 0 < Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / |H.det|) := by
    have hdet : 0 < |H.det| := by rw [← hDetD]; exact hDpos.det_pos
    exact Real.sqrt_pos.2 (by positivity)
  have hsqC : ((Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / |H.det|) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hsq.ne'
  have heC : ((Real.exp (-f xb / ħ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  unfold saddleContourIntegral
  simp_rw [hPt]
  rw [integral_mul_const, integral_const_mul]
  push_cast
  field_simp

/-- Algebra of the argument: for `Z₀ + c·Re w > 0`,
`arg(Z₀ + c w) = −arctan(c (−Im w) / (Z₀ + c Re w))`. -/
private theorem arg_add_real_mul_pi (Z₀ c : ℝ) (w : ℂ) (hpos : 0 < Z₀ + c * w.re) :
    Complex.arg ((Z₀ : ℂ) + (c : ℂ) * w) = -Real.arctan (c * (-w.im) / (Z₀ + c * w.re)) := by
  set z : ℂ := (Z₀ : ℂ) + (c : ℂ) * w with hz
  have hre : z.re = Z₀ + c * w.re := by simp [hz]
  have him : z.im = c * w.im := by simp [hz]
  have hBound : |Complex.arg z| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact hpos))
  have hTan : Real.tan (Complex.arg z) = -(c * (-w.im) / (Z₀ + c * w.re)) := by
    rw [Complex.tan_arg, hre, him]; ring
  have h := Real.arctan_eq_of_tan_eq hTan ⟨(abs_lt.1 hBound).1, (abs_lt.1 hBound).2⟩
  rw [Real.arctan_neg] at h
  linarith

/-- **`N`-dimensional (ring-polymer) Im F rate with the barrier contribution from the
action.** With the reactant well a separated nondegenerate minimum `x₀` of `f` (Hessian
`A ≻ 0`), a barrier critical point `x_b` whose Hessian `H` has an orthonormal eigenbasis with
eigenvalues `κᵢ ≠ 0`, exactly one negative, and the barrier contribution the rotated-contour
integral of the entire continuation `F` of `f`,
`Γ(ħ) / (√(det A/|det H|) e^{−(f(x_b) − f(x₀))/ħ}) → 1` as `ħ → 0⁺`. Here `Sb = f(x_b)` and
`H` are derived from `f`, and `f(x_b) > f(x₀)` follows from the separation. -/
theorem saddleContourImFRate_asymptotic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ)
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hHess : ∀ h, f'' h h = h ⬝ᵥ (A *ᵥ h)) (hA : A.PosDef)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (fb'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (xb : ι → ℝ)
    (H : Matrix ι ι ℝ) (v : ι → ι → ℝ) (κ : ι → ℝ)
    (F : (ι → ℂ) → ℂ) (F' : (ι → ℂ) → ((ι → ℂ) →L[ℂ] ℂ))
    (hf'Barrier : HasFDerivAt f' fb'' xb)
    (hCritB : f' xb = 0) (hHessB : ∀ h, fb'' h h = h ⬝ᵥ (H *ᵥ h))
    (hOrth : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (hEig : ∀ i, H *ᵥ v i = κ i • v i) (hκ : ∀ i, κ i ≠ 0)
    (hOneNeg : (Finset.univ.filter fun i => κ i < 0).card = 1)
    (hExt : ∀ x : ι → ℝ, F (fun j => (x j : ℂ)) = f x)
    (hFDeriv : ∀ z, HasFDerivAt F (F' z) z)
    (hF'Diff : DifferentiableAt ℂ F' (fun j => (xb j : ℂ)))
    (hSepC : ∀ δ > 0, ∃ η > 0, ∀ y : ι → ℝ, δ ≤ ‖y‖ →
      f xb + η ≤ (F (saddleContourPoint xb v κ y)).re)
    (hIntC : Integrable (fun y : ι → ℝ =>
      Real.exp (-((F (saddleContourPoint xb v κ y)).re - f xb)))) :
    Tendsto (fun ħ => saddleContourImFRate f F xb v κ ħ /
      (Real.sqrt (A.det / |H.det|) * Real.exp (-(f xb - f x₀) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  set n := Fintype.card ι with hn
  -- The barrier lies above the well: the Hessians differ, so `x_b ≠ x₀`.
  have hne : xb ≠ x₀ := by
    rintro rfl
    have hEq : f'' = fb'' := hf'Deriv.unique hf'Barrier
    obtain ⟨k, hk⟩ : (Finset.univ.filter fun i => κ i < 0).Nonempty :=
      Finset.card_pos.1 (by rw [hOneNeg]; exact one_pos)
    have hkneg : κ k < 0 := (Finset.mem_filter.1 hk).2
    obtain ⟨c, hc, hLow⟩ := posDef_dotProduct_lower A hA
    have hvv : v k ⬝ᵥ v k = 1 := by rw [hOrth]; simp
    have h1 := hLow (v k)
    rw [← hHess, hEq, hHessB, hEig, dotProduct_smul, smul_eq_mul, hvv] at h1
    linarith
  have hBarrier : f x₀ < f xb := by
    obtain ⟨η, hη, h⟩ := hSep ‖xb - x₀‖ (norm_pos_iff.2 (sub_ne_zero.2 hne))
    linarith [h xb le_rfl]
  have hDetH : H.det = ∏ i, κ i := det_eq_prod_of_eigen H v κ hOrth hEig
  have hAbsH : 0 < |H.det| := by
    rw [hDetH]
    exact abs_pos.2 (Finset.prod_ne_zero_iff.2 fun i _ => hκ i)
  have hDetA : 0 < A.det := hA.det_pos
  -- Laplace asymptotics of the well integral.
  set J : ℝ → ℝ := fun ħ => ∫ x, Real.exp (-(f x - f x₀) / ħ) with hJ
  set L : ℝ → ℝ := fun ħ => J ħ / Real.sqrt ((2 * π * ħ) ^ n / A.det) with hLdef
  have hL : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    have h := laplace_asymptotic_pi f (fun _ => 1) f' f'' x₀ A 1 hfDeriv hf'Deriv hHess hA hSep
      hInt continuous_const (fun _ => by simp)
    simpa only [one_mul] using h
  -- Barrier asymptotics.
  set c : ℝ → ℝ := fun ħ => 1 / 2 * Real.sqrt ((2 * π * ħ) ^ n / |H.det|) * Real.exp (-f xb / ħ)
    with hcdef
  set w : ℝ → ℂ := fun ħ => saddleContourIntegral F xb v κ ħ / (c ħ : ℂ) with hwdef
  have hw : Tendsto w (𝓝[>] 0) (𝓝 (-Complex.I)) :=
    saddleContourIntegral_asymptotic f f' fb'' xb H v κ F F' hfDeriv hf'Barrier hCritB hHessB
      hOrth hEig hκ hOneNeg hExt hFDeriv hF'Diff hSepC hIntC
  set a : ℝ → ℝ := fun ħ => (w ħ).re with ha
  set b : ℝ → ℝ := fun ħ => -(w ħ).im with hb
  have haLim : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto _).comp hw
    rw [show (-Complex.I).re = 0 by simp] at h
    exact h
  have hbLim : Tendsto b (𝓝[>] 0) (𝓝 1) := by
    have h := ((Complex.continuous_im.tendsto _).comp hw).neg
    rw [show -(-Complex.I).im = 1 by simp] at h
    exact h
  -- The exponential scale.
  set E : ℝ → ℝ := fun ħ => Real.sqrt (A.det / |H.det|) * Real.exp (-(f xb - f x₀) / ħ) with hE
  have hEpos : ∀ ħ, 0 < E ħ := fun ħ =>
    mul_pos (Real.sqrt_pos.2 (div_pos hDetA hAbsH)) (Real.exp_pos _)
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hInv : Tendsto (fun ħ : ℝ => (f xb - f x₀) * ħ⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.2 hBarrier)
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hInv
    have h := hExp.const_mul (Real.sqrt (A.det / |H.det|))
    rw [mul_zero] at h
    refine h.congr fun ħ => ?_
    simp only [hE, Function.comp, div_eq_mul_inv, neg_mul]
  set ρ : ℝ → ℝ := fun ħ => E ħ / (2 * L ħ) with hρ
  have hLpos : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < L ħ := hL.eventually (lt_mem_nhds one_pos)
  have hρ0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    have h := hE0.div (hL.const_mul 2) (by norm_num)
    rw [zero_div] at h
    exact h
  have hDen : Tendsto (fun ħ => 1 + ρ ħ * a ħ) (𝓝[>] 0) (𝓝 1) := by
    have h := (hρ0.mul haLim).const_add 1
    simpa using h
  set u : ℝ → ℝ := fun ħ => ρ ħ * b ħ / (1 + ρ ħ * a ħ) with hu
  have hbpos : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < b ħ := hbLim.eventually (lt_mem_nhds one_pos)
  have hDenpos : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < 1 + ρ ħ * a ħ :=
    hDen.eventually (lt_mem_nhds one_pos)
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (hρ0.mul hbLim).div hDen one_ne_zero
      rw [zero_mul, zero_div] at h
      exact h
    · filter_upwards [hLpos, hbpos, hDenpos] with ħ hLp hbp hDp
      have hρp : 0 < ρ ħ := div_pos (hEpos ħ) (by linarith)
      exact (div_pos (mul_pos hρp hbp) hDp).ne'
  have hArctan : Tendsto (fun x : ℝ => Real.arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_arctan 0)
    simp only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul] at h
    norm_num at h
    refine h.congr fun x => ?_
    rw [div_eq_inv_mul]
  have hLim := (hArctan.comp hu0).mul ((hbLim.div hDen one_ne_zero).div hL one_ne_zero)
  rw [div_one, div_one, mul_one] at hLim
  refine hLim.congr' ?_
  filter_upwards [hLpos, hbpos, hDenpos, self_mem_nhdsWithin] with ħ hLp hbp hDp hħ
  have hħ' : (0 : ℝ) < ħ := hħ
  have hsqA : 0 < Real.sqrt ((2 * π * ħ) ^ n / A.det) := Real.sqrt_pos.2 (by positivity)
  have hJpos : 0 < J ħ := by
    have := mul_pos hLp hsqA
    simpa [hLdef, div_mul_cancel₀ _ hsqA.ne'] using this
  have hZ0 : ringPolymerPartition f ħ = Real.exp (-f x₀ / ħ) * J ħ := by
    unfold ringPolymerPartition
    rw [hJ, ← integral_const_mul]
    congr 1
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  set Z₀ : ℝ := ringPolymerPartition f ħ with hZ0def
  have hZ0pos : 0 < Z₀ := by rw [hZ0]; exact mul_pos (Real.exp_pos _) hJpos
  have hcpos : 0 < c ħ := by
    simp only [hcdef]
    have : 0 < Real.sqrt ((2 * π * ħ) ^ n / |H.det|) := Real.sqrt_pos.2 (by positivity)
    positivity
  -- `c = ρ Z₀`.
  have hcρ : c ħ = ρ ħ * Z₀ := by
    have hSplitSqrt : Real.sqrt ((2 * π * ħ) ^ n / |H.det|) =
        Real.sqrt (A.det / |H.det|) * Real.sqrt ((2 * π * ħ) ^ n / A.det) := by
      rw [← Real.sqrt_mul (div_pos hDetA hAbsH).le]
      congr 1
      field_simp
    have hExpSplit : Real.exp (-f xb / ħ) =
        Real.exp (-(f xb - f x₀) / ħ) * Real.exp (-f x₀ / ħ) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hcdef, hρ, hE, hLdef, hZ0, hSplitSqrt, hExpSplit]
    field_simp
  have hρpos : 0 < ρ ħ := div_pos (hEpos ħ) (by linarith)
  -- `Z_b = c w`.
  have hZb : saddleContourIntegral F xb v κ ħ = (c ħ : ℂ) * w ħ := by
    simp only [hwdef]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hcpos.ne')]
  have hRe : 0 < Z₀ + c ħ * (w ħ).re := by
    rw [hcρ]
    have : Z₀ + ρ ħ * Z₀ * (w ħ).re = Z₀ * (1 + ρ ħ * a ħ) := by simp only [ha]; ring
    rw [this]; exact mul_pos hZ0pos hDp
  have hArg := arg_add_real_mul_pi Z₀ (c ħ) (w ħ) hRe
  have hvEq : c ħ * (-(w ħ).im) / (Z₀ + c ħ * (w ħ).re) = u ħ := by
    simp only [hu, ha, hb, hcρ]
    field_simp
  have hEeq : Real.sqrt (A.det / |H.det|) * Real.exp (-(f xb - f x₀) / ħ) = 2 * L ħ * ρ ħ := by
    have h2L : 2 * L ħ ≠ 0 := by positivity
    simp only [hρ, hE]
    rw [mul_div_cancel₀ _ h2L]
  have hupos : 0 < u ħ := div_pos (mul_pos hρpos hbp) hDp
  have hbu : b ħ / (1 + ρ ħ * a ħ) = u ħ / ρ ħ := by
    simp only [hu]
    field_simp
  simp only [saddleContourImFRate, ← hZ0def, hZb, hArg, hvEq, Function.comp, hEeq,
    Pi.div_apply]
  rw [hbu]
  field_simp

end Coelestis.RateTheory
