import Coelestis.RateTheory.InstantonRateLaplace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Multidimensional steepest descent and the ring-polymer Im F rate (RT-13)

Theory. A discretised (ring-polymer) imaginary-time path integral is an integral over `ℝᴺ`,
`Z = ∫ e^{−S_N(q)/ħ} dq`. Its semiclassical evaluation is the `N`-dimensional Laplace method:
about a nondegenerate minimum `x₀` with Hessian `A`,
`∫ g e^{−(S − S(x₀))/ħ} ~ g(x₀) √((2πħ)ᴺ / det A)`. At a barrier saddle with one negative
Hessian eigenvalue the Gaussian integral is defined by rotating that eigen-direction into the
complex plane (the Im F prescription), and the rate is `Γ = (2/ħ) Im F` with `F = −ħ log Z`.

Contents and assumptions (all explicit hypotheses):
* `taylor_second_order_pi`: if `f` has derivative `f'` everywhere, `f'(x₀) = 0` and `f'` has
  derivative `f''` at `x₀`, then `|f(x₀ + h) − f(x₀) − f''(h)(h)/2| ≤ ε ‖h‖²` for small `h`
  (proved by the mean value inequality along the segment).
* `posDef_dotProduct_lower`: a positive-definite matrix satisfies `hᵀAh ≥ c hᵀh`, `c > 0`.
* `laplace_asymptotic_pi` (`N`-dimensional Laplace method): `f` differentiable with derivative
  `f'`, `f'` differentiable at `x₀` with second derivative `f''`, `f''(h)(h) = hᵀAh` for a
  positive-definite `A`; separation (for every `δ > 0` an `η > 0` with `f ≥ f(x₀) + η` when
  `‖x − x₀‖ ≥ δ`); `e^{−(f − f(x₀))}` integrable; `g` continuous and bounded. Conclusion:
  `∫ g e^{−(f − f(x₀))/ħ} / √((2πħ)ᴺ / det A) → g(x₀)` as `ħ → 0⁺`.
* `rotatedSaddleIntegral` is a **definition (the prescription)**: one half of the Gaussian
  integral about a saddle with symmetric Hessian `H`, in the eigenbasis of `H`, with every
  negative-curvature eigen-coordinate rotated `y ↦ −i y`. `rotatedSaddleIntegral_eq` evaluates
  it, for `H` with exactly one negative eigenvalue and `det H ≠ 0`, as
  `−i · ½ √((2πħ)ᴺ / |det H|) e^{−Sb/ħ}`.
* `ringPolymerImF_asymptotic`: with `Z = Z₀ + Z_b`, `Z₀ = ∫_{ℝᴺ} e^{−f/ħ}` (reactant, by the
  Laplace method) and `Z_b` the prescription, `Γ = −2 arg Z` satisfies
  `Γ / (√(det A / |det H|) e^{−(Sb − f(x₀))/ħ}) → 1` as `ħ → 0⁺`. `ringPolymerAction` is the
  discretised Euclidean action of a ring of `N` beads, to which the theorem applies.

Version: finite `N`, leading order. The barrier Hessian is assumed nondegenerate with exactly
one negative eigenvalue.

Not covered: a barrier contribution computed from `f` itself (here `Sb` and `H` are free
parameters of the prescription; the one-dimensional version from the action is
`contourImFreeEnergyRate_asymptotic` in `InstantonBarrierSaddle`); the justification of the
rotation prescription (a definition here; derived for the quadratic model only in
`InstantonContourContinuation`); the
continuum limit `N → ∞` and the time-translation zero mode of the continuum instanton (for a
finite ring the corresponding mode is a small but nonzero eigenvalue, absorbed into `det H`);
verification of the hypotheses for a particular potential; error terms.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Real Set Matrix

namespace Coelestis.RateTheory

/-- **Second-order Taylor bound.** If `f' x₀ = 0` and `f'` has derivative `f''` at `x₀`, then
`f(x₀ + h) − f(x₀) − f''(h)(h)/2 = o(‖h‖²)`. -/
theorem taylor_second_order_pi {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ)) (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ))
    (x₀ : ι → ℝ) (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hCrit : f' x₀ = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ι → ℝ, ‖h‖ < δ →
      |f (x₀ + h) - f x₀ - f'' h h / 2| ≤ ε * ‖h‖ ^ 2 := by
  intro ε hε
  have hO := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf'Deriv).def hε
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.1 hO
  refine ⟨δ, hδ, fun h hh => ?_⟩
  set φ : ℝ → ℝ := fun t => f (x₀ + t • h) - t ^ 2 / 2 * f'' h h with hφ
  set φ' : ℝ → ℝ := fun t => f' (x₀ + t • h) h - t * f'' h h with hφ'
  have hφDeriv : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have hPath : HasDerivAt (fun s : ℝ => x₀ + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x₀
    have h1 := (hfDeriv (x₀ + t • h)).comp_hasDerivAt t hPath
    have h2 := ((hasDerivAt_pow 2 t).div_const 2).mul_const (f'' h h)
    refine (h1.sub h2).congr_deriv ?_
    simp only [hφ']
    push_cast
    ring
  have hBound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ ε * ‖h‖ ^ 2 := by
    intro t ht
    have hth : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have hd : dist (t • h) 0 < δ := by rw [dist_zero_right]; exact hth.trans_lt hh
    have hT := hBall hd
    rw [hCrit, sub_zero] at hT
    have hEq : φ' t = (f' (x₀ + t • h) - f'' (t • h)) h := by
      simp [hφ']
    rw [hEq]
    calc ‖(f' (x₀ + t • h) - f'' (t • h)) h‖
        ≤ ‖f' (x₀ + t • h) - f'' (t • h)‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖t • h‖ * ‖h‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
      _ ≤ ε * ‖h‖ * ‖h‖ := by gcongr
      _ = ε * ‖h‖ ^ 2 := by ring
  have hMVT := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hφDeriv t).hasDerivWithinAt) hBound 1 ⟨zero_le_one, le_rfl⟩
  simp only [hφ, one_smul, zero_smul, add_zero, Real.norm_eq_abs] at hMVT
  have hRw : f (x₀ + h) - 1 ^ 2 / 2 * f'' h h - (f x₀ - 0 ^ 2 / 2 * f'' h h) =
      f (x₀ + h) - f x₀ - f'' h h / 2 := by ring
  rw [hRw] at hMVT
  linarith

/-- A positive-definite matrix is bounded below by a positive multiple of `hᵀh`. -/
theorem posDef_dotProduct_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ c > 0, ∀ h : ι → ℝ, c * (h ⬝ᵥ h) ≤ h ⬝ᵥ (A *ᵥ h) := by
  set U : Matrix ι ι ℝ := (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  set ev : ι → ℝ := hA.1.eigenvalues with hev
  have hSpec : A = U * diagonal ev * Uᵀ := by
    conv_lhs => rw [hA.1.spectral_theorem]
    simp [hU, hev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  have hQuad : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) = ∑ i, ev i * (Uᵀ *ᵥ x) i ^ 2 := by
    intro x
    rw [hSpec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hUU : U * Uᵀ = 1 := by
    have h := (mem_unitaryGroup_iff.1 (hA.1.eigenvectorUnitary).2)
    simpa [hU, star_eq_conjTranspose] using h
  have hNorm : ∀ x : ι → ℝ, ∑ i, (Uᵀ *ᵥ x) i ^ 2 = x ⬝ᵥ x := by
    intro x
    have h1 : ∑ i, (Uᵀ *ᵥ x) i ^ 2 = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
      simp only [dotProduct, sq]
    rw [h1]
    calc (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := by
          rw [dotProduct_mulVec x U, mulVec_transpose]
      _ = x ⬝ᵥ x := by rw [mulVec_mulVec, hUU, one_mulVec]
  have hPos : ∀ i, 0 < ev i := fun i => hA.eigenvalues_pos i
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨1, one_pos, fun h => ?_⟩
    simp [dotProduct]
  · obtain ⟨i₀, _, hMin⟩ := Finset.exists_min_image Finset.univ ev Finset.univ_nonempty
    refine ⟨ev i₀, hPos i₀, fun h => ?_⟩
    rw [hQuad, ← hNorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hMin i (Finset.mem_univ i)) (sq_nonneg _)

/-- The sup norm squared is at most `hᵀh`. -/
private theorem norm_sq_le_dotProduct {ι : Type*} [Fintype ι] (h : ι → ℝ) :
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
private theorem tendsto_exp_neg_div_div_sqrt_pow (η : ℝ) (hη : 0 < η) (n : ℕ) :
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
private theorem integrable_exp_neg_dotProduct {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 < a) :
    Integrable (fun y : ι → ℝ => Real.exp (-a * (y ⬝ᵥ y))) := by
  have h := Integrable.fintype_prod (f := fun (_ : ι) (t : ℝ) => Real.exp (-a * t ^ 2))
    (μ := fun _ => (volume : Measure ℝ)) (fun _ => integrable_exp_neg_mul_sq ha)
  rw [← volume_pi] at h
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [dotProduct, Finset.mul_sum, ← Real.exp_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Laplace's method in `N` dimensions.** For a nondegenerate separated minimum `x₀` of `f`
with Hessian `A` (positive definite) and a bounded continuous amplitude `g`,
`∫ g e^{−(f − f(x₀))/ħ} / √((2πħ)ᴺ / det A) → g(x₀)` as `ħ → 0⁺`. -/
theorem laplace_asymptotic_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ) (G : ℝ)
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hHess : ∀ h, f'' h h = h ⬝ᵥ (A *ᵥ h)) (hA : A.PosDef)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (hgCont : Continuous g) (hgBound : ∀ x, |g x| ≤ G) :
    Tendsto (fun ħ => (∫ x, g x * Real.exp (-(f x - f x₀) / ħ)) /
      Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / A.det)) (𝓝[>] 0) (𝓝 (g x₀)) := by
  set n := Fintype.card ι with hn
  have hfCont : Continuous f :=
    continuous_iff_continuousAt.2 fun x => (hfDeriv x).continuousAt
  have hMin : ∀ x, f x₀ ≤ f x := by
    intro x
    rcases eq_or_ne x x₀ with rfl | hne
    · exact le_rfl
    · obtain ⟨η, hη, hFar⟩ := hSep ‖x - x₀‖ (norm_pos_iff.2 (sub_ne_zero.2 hne))
      linarith [hFar x le_rfl]
  have hCrit : f' x₀ = 0 :=
    IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall hMin) (hfDeriv x₀)
  have hDet : 0 < A.det := hA.det_pos
  obtain ⟨c, hc, hLowA⟩ := posDef_dotProduct_lower A hA
  have hTay := taylor_second_order_pi f f' f'' x₀ hfDeriv hf'Deriv hCrit
  obtain ⟨δ, hδ, hTayδ⟩ := hTay (c / 4) (by positivity)
  have hQuad : ∀ h : ι → ℝ, ‖h‖ < δ → c / 4 * (h ⬝ᵥ h) ≤ f (x₀ + h) - f x₀ := by
    intro h hh
    have h1 := hTayδ h hh
    have h2 := hLowA h
    have h3 := norm_sq_le_dotProduct h
    rw [hHess] at h1
    have h4 := (abs_le.1 h1).1
    nlinarith
  obtain ⟨η, hη, hFar⟩ := hSep δ hδ
  have hG : 0 ≤ G := (abs_nonneg _).trans (hgBound x₀)
  set S : Set (ι → ℝ) := Metric.ball x₀ δ with hS
  have hSMeas : MeasurableSet S := measurableSet_ball
  set φ : ℝ → (ι → ℝ) → ℝ := fun ħ x => g x * Real.exp (-(f x - f x₀) / ħ) with hφ
  have hφCont : ∀ ħ, Continuous (φ ħ) := fun ħ => by simp only [hφ]; fun_prop
  have hφInt : ∀ ħ, 0 < ħ → ħ ≤ 1 → Integrable (φ ħ) := by
    intro ħ hħ hħ1
    refine (hInt.const_mul G).mono' (hφCont ħ).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hu : 0 ≤ f x - f x₀ := sub_nonneg.2 (hMin x)
    have hExp : Real.exp (-(f x - f x₀) / ħ) ≤ Real.exp (-(f x - f x₀)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hħ]
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hgBound x) hExp (Real.exp_pos _).le hG
  set F : ℝ → (ι → ℝ) → ℝ := fun ħ y => S.indicator (φ ħ) (x₀ + Real.sqrt ħ • y) with hF
  set Nn : ℝ → ℝ := fun ħ => ∫ y, F ħ y with hNn
  set far : ℝ → ℝ := fun ħ => ∫ x in Sᶜ, φ ħ x with hfar
  have hDetQ : 0 < (2 * π) ^ n / A.det := by positivity
  -- Splitting and rescaling.
  have hSplit : ∀ ħ, 0 < ħ → ħ ≤ 1 →
      (∫ x, φ ħ x) / Real.sqrt ((2 * π * ħ) ^ n / A.det) =
        (Nn ħ + far ħ / Real.sqrt ħ ^ n) / Real.sqrt ((2 * π) ^ n / A.det) := by
    intro ħ hħ hħ1
    have hsq : 0 < Real.sqrt ħ := Real.sqrt_pos.2 hħ
    have hsqn : 0 < Real.sqrt ħ ^ n := pow_pos hsq n
    have hNear : ∫ x in S, φ ħ x = Real.sqrt ħ ^ n * Nn ħ := by
      rw [← integral_indicator hSMeas]
      simp only [hNn, hF]
      rw [Measure.integral_comp_smul volume (fun z => S.indicator (φ ħ) (x₀ + z)) (Real.sqrt ħ),
        integral_add_left_eq_self, Module.finrank_fintype_fun_eq_card, ← hn,
        abs_of_pos (inv_pos.2 hsqn), smul_eq_mul, mul_inv_cancel_left₀ hsqn.ne']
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
    field_simp
    rfl
  -- Dominated convergence for the near region.
  have hNlim : Tendsto Nn (𝓝[>] 0)
      (𝓝 (∫ y, g x₀ * Real.exp (-(y ⬝ᵥ (A *ᵥ y)) / (2 * 1)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => G * Real.exp (-(c / 4) * (y ⬝ᵥ y))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ħ =>
        (((hφCont ħ).measurable.indicator hSMeas).comp
          (by fun_prop : Measurable fun y : ι → ℝ => x₀ + Real.sqrt ħ • y)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
      refine Eventually.of_forall fun y => ?_
      simp only [hF]
      by_cases hIn : x₀ + Real.sqrt ħ • y ∈ S
      · rw [indicator_of_mem hIn]
        simp only [hφ]
        have hh : ‖Real.sqrt ħ • y‖ < δ := by
          simpa [hS, Metric.mem_ball, dist_eq_norm] using hIn
        have hLow := hQuad _ hh
        have hDot : (Real.sqrt ħ • y) ⬝ᵥ (Real.sqrt ħ • y) = ħ * (y ⬝ᵥ y) := by
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            Real.mul_self_sqrt hħ.1.le]
        rw [hDot] at hLow
        have hExp : Real.exp (-(f (x₀ + Real.sqrt ħ • y) - f x₀) / ħ) ≤
            Real.exp (-(c / 4) * (y ⬝ᵥ y)) := by
          apply Real.exp_le_exp.2
          rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ hħ.1]
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hgBound _) hExp (Real.exp_pos _).le hG
      · rw [indicator_of_notMem hIn, norm_zero]
        positivity
    · exact (integrable_exp_neg_dotProduct (c / 4) (by positivity)).const_mul G
    · refine Eventually.of_forall fun y => ?_
      have hArg : Tendsto (fun ħ : ℝ => Real.sqrt ħ • y) (𝓝[>] 0) (𝓝 0) := by
        have hC : Continuous fun ħ : ℝ => Real.sqrt ħ • y := by fun_prop
        simpa using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
      have hgLim : Tendsto (fun ħ : ℝ => g (x₀ + Real.sqrt ħ • y)) (𝓝[>] 0) (𝓝 (g x₀)) := by
        have h := (tendsto_const_nhds (x := x₀)).add hArg
        rw [add_zero] at h
        exact (hgCont.tendsto x₀).comp h
      -- The exponent converges to the quadratic form.
      have hExpo : Tendsto (fun ħ : ℝ => (f (x₀ + Real.sqrt ħ • y) - f x₀) / ħ) (𝓝[>] 0)
          (𝓝 ((y ⬝ᵥ (A *ᵥ y)) / 2)) := by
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
        rw [hHess] at hTT
        have hQf : (Real.sqrt ħ • y) ⬝ᵥ (A *ᵥ (Real.sqrt ħ • y)) = ħ * (y ⬝ᵥ (A *ᵥ y)) := by
          rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            ← mul_assoc, Real.mul_self_sqrt hħ'.le]
        have hNs : ‖Real.sqrt ħ • y‖ ^ 2 = ħ * ‖y‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hħ'.le]
        rw [hQf, hNs] at hTT
        rw [Real.dist_eq]
        have hEq : (f (x₀ + Real.sqrt ħ • y) - f x₀) / ħ - (y ⬝ᵥ (A *ᵥ y)) / 2 =
            (f (x₀ + Real.sqrt ħ • y) - f x₀ - ħ * (y ⬝ᵥ (A *ᵥ y)) / 2) / ħ := by
          field_simp
        rw [hEq, abs_div, abs_of_pos hħ', div_lt_iff₀ hħ']
        have hk : ε' * ‖y‖ ^ 2 < ε := by
          have hy : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
          rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        nlinarith [mul_lt_mul_of_pos_left hk hħ']
      have hLim := hgLim.mul ((Real.continuous_exp.tendsto _).comp hExpo.neg)
      have hTarget : g x₀ * Real.exp (-((y ⬝ᵥ (A *ᵥ y)) / 2)) =
          g x₀ * Real.exp (-(y ⬝ᵥ (A *ᵥ y)) / (2 * 1)) := by
        rw [mul_one, neg_div]
      rw [hTarget] at hLim
      refine hLim.congr' ?_
      have hSmall : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖Real.sqrt ħ • y‖ < δ :=
        (continuous_norm.tendsto 0 |>.comp hArg |>.eventually
          (gt_mem_nhds (by rw [norm_zero]; exact hδ)))
      filter_upwards [hSmall] with ħ hSm
      have hIn : x₀ + Real.sqrt ħ • y ∈ S := by
        simpa [hS, Metric.mem_ball, dist_eq_norm] using hSm
      simp only [hF, indicator_of_mem hIn, hφ, Function.comp]
      rw [neg_div]
  -- The far region.
  set K : ℝ := ∫ x, Real.exp (-(f x - f x₀)) with hK
  have hFarBound : ∀ ħ, 0 < ħ → ħ ≤ 1 →
      ‖far ħ / Real.sqrt ħ ^ n‖ ≤
        G * Real.exp η * K * (Real.exp (-η / ħ) / Real.sqrt ħ ^ n) := by
    intro ħ hħ hħ1
    have hBoundInt : Integrable (fun x => G * Real.exp η * Real.exp (-η / ħ) *
        Real.exp (-(f x - f x₀))) := hInt.const_mul _
    have hFarLe : ‖far ħ‖ ≤ G * Real.exp η * Real.exp (-η / ħ) * K := by
      calc ‖far ħ‖ ≤ ∫ x in Sᶜ, G * Real.exp η * Real.exp (-η / ħ) *
              Real.exp (-(f x - f x₀)) := by
            refine norm_integral_le_of_norm_le hBoundInt.integrableOn ?_
            refine (ae_restrict_iff' hSMeas.compl).2 (Eventually.of_forall fun x hx => ?_)
            have hxFar : δ ≤ ‖x - x₀‖ := by
              simpa [hS, Metric.mem_ball, dist_eq_norm] using hx
            have hu := hFar x hxFar
            have hExp : Real.exp (-(f x - f x₀) / ħ) ≤
                Real.exp η * Real.exp (-η / ħ) * Real.exp (-(f x - f x₀)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.2
              have hw : 1 ≤ ħ⁻¹ := one_le_inv_iff₀.2 ⟨hħ, hħ1⟩
              simp only [div_eq_mul_inv]
              nlinarith [mul_nonneg (sub_nonneg.2 (show η ≤ f x - f x₀ by linarith))
                (sub_nonneg.2 hw)]
            simp only [hφ]
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            calc |g x| * Real.exp (-(f x - f x₀) / ħ)
                ≤ G * (Real.exp η * Real.exp (-η / ħ) * Real.exp (-(f x - f x₀))) :=
                  mul_le_mul (hgBound x) hExp (Real.exp_pos _).le hG
              _ = _ := by ring
        _ ≤ ∫ x, G * Real.exp η * Real.exp (-η / ħ) * Real.exp (-(f x - f x₀)) :=
            setIntegral_le_integral hBoundInt
              (Eventually.of_forall fun x => by positivity)
        _ = G * Real.exp η * Real.exp (-η / ħ) * K := by
            rw [integral_const_mul]
    have hsqn : 0 < Real.sqrt ħ ^ n := pow_pos (Real.sqrt_pos.2 hħ) n
    rw [norm_div, Real.norm_of_nonneg hsqn.le, div_le_iff₀ hsqn]
    calc ‖far ħ‖ ≤ G * Real.exp η * Real.exp (-η / ħ) * K := hFarLe
      _ = G * Real.exp η * K * (Real.exp (-η / ħ) / Real.sqrt ħ ^ n) * Real.sqrt ħ ^ n := by
        field_simp
  have hFarLim : Tendsto (fun ħ => far ħ / Real.sqrt ħ ^ n) (𝓝[>] 0) (𝓝 0) := by
    have hMaj := (tendsto_exp_neg_div_div_sqrt_pow η hη n).const_mul (G * Real.exp η * K)
    rw [mul_zero] at hMaj
    refine squeeze_zero_norm' ?_ hMaj
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
    exact hFarBound ħ hħ.1 hħ.2.le
  -- Combine.
  have hc' : Real.sqrt ((2 * π) ^ n / A.det) ≠ 0 := (Real.sqrt_pos.2 hDetQ).ne'
  have hGauss : ∫ y, g x₀ * Real.exp (-(y ⬝ᵥ (A *ᵥ y)) / (2 * 1)) =
      g x₀ * Real.sqrt ((2 * π) ^ n / A.det) := by
    rw [integral_const_mul, gaussian_integral_posDef A hA 1 one_pos, mul_one]
  have hAll := (hNlim.add hFarLim).div_const (Real.sqrt ((2 * π) ^ n / A.det))
  rw [hGauss, add_zero, mul_div_cancel_right₀ _ hc'] at hAll
  refine hAll.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ħ hħ
  exact (hSplit ħ hħ.1 hħ.2.le).symm

/-- Contour factor of one eigen-coordinate: a negative-curvature direction is rotated,
`y ↦ −i y`; a positive one is left on the real axis. -/
noncomputable def rotationFactor (κ : ℝ) : ℂ :=
  if κ < 0 then -Complex.I else 1

/-- **Prescription (an explicit definition, not a theorem).** One half of the Gaussian integral
about a saddle of action `Sb` with symmetric Hessian `H`, written in the eigenbasis of `H`
(eigenvalues `κᵢ`), with each eigen-coordinate `yᵢ` replaced by `rᵢ yᵢ` and `dyᵢ` by `rᵢ dyᵢ`,
`rᵢ = rotationFactor κᵢ`. -/
noncomputable def rotatedSaddleIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (Sb ħ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ∫ y : ι → ℝ,
    Complex.exp (-((Sb : ℂ) + ∑ i, (hH.eigenvalues i : ℂ) *
      (rotationFactor (hH.eigenvalues i) * y i) ^ 2 / 2) / ħ) *
    ∏ i, rotationFactor (hH.eigenvalues i)

/-- Evaluation of the prescription: for a nondegenerate saddle with exactly one negative
eigenvalue, `Z_b = −i · ½ √((2πħ)ᴺ / |det H|) e^{−Sb/ħ}`. -/
theorem rotatedSaddleIntegral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (Sb ħ : ℝ) (hħ : 0 < ħ) (hDet : H.det ≠ 0)
    (hOneNeg : (Finset.univ.filter fun i => hH.eigenvalues i < 0).card = 1) :
    rotatedSaddleIntegral H hH Sb ħ = -Complex.I *
      ((1 / 2 * Real.sqrt ((2 * π * ħ) ^ Fintype.card ι / |H.det|) *
        Real.exp (-Sb / ħ) : ℝ) : ℂ) := by
  set ev : ι → ℝ := hH.eigenvalues with hev
  have hDetProd : H.det = ∏ i, ev i := by
    simpa [hev] using hH.det_eq_prod_eigenvalues
  have hEvNe : ∀ i, ev i ≠ 0 := by
    intro i hi
    apply hDet
    rw [hDetProd]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hTerm : ∀ (κ t : ℝ), (κ : ℂ) * (rotationFactor κ * t) ^ 2 = ((|κ| * t ^ 2 : ℝ) : ℂ) := by
    intro κ t
    unfold rotationFactor
    by_cases hκ : κ < 0
    · simp only [hκ, ↓reduceIte]
      rw [abs_of_neg hκ]
      have hI : (-Complex.I * (t : ℂ)) ^ 2 = -((t : ℂ) ^ 2) := by
        rw [neg_mul, neg_sq, mul_pow, Complex.I_sq]; ring
      rw [hI]; push_cast; ring
    · simp only [hκ, ↓reduceIte]
      rw [abs_of_nonneg (not_lt.1 hκ)]
      push_cast; ring
  have hProdR : ∏ i, rotationFactor (ev i) = -Complex.I := by
    unfold rotationFactor
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hOneNeg, pow_one]
  have hPt : ∀ y : ι → ℝ,
      Complex.exp (-((Sb : ℂ) + ∑ i, (ev i : ℂ) * (rotationFactor (ev i) * y i) ^ 2 / 2) / ħ) *
        ∏ i, rotationFactor (ev i) =
      ((Real.exp (-Sb / ħ) * ∏ i, Real.exp (-(|ev i| / (2 * ħ)) * y i ^ 2) : ℝ) : ℂ) *
        (-Complex.I) := by
    intro y
    rw [hProdR]
    congr 1
    rw [← Real.exp_sum, ← Real.exp_add, Complex.ofReal_exp]
    congr 1
    simp only [hTerm]
    push_cast
    have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
    rw [neg_div, add_div, Finset.sum_div, neg_add, ← Finset.sum_neg_distrib, neg_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  unfold rotatedSaddleIntegral
  rw [← hev]
  simp_rw [hPt]
  rw [integral_mul_const, integral_complex_ofReal, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (f := fun i t => Real.exp (-(|ev i| / (2 * ħ)) * t ^ 2))]
  simp_rw [integral_gaussian]
  have hAbsPos : ∀ i, 0 < |ev i| := fun i => abs_pos.2 (hEvNe i)
  rw [← Real.sqrt_prod _ (fun i _ => div_nonneg pi_pos.le (div_pos (hAbsPos i) (by positivity)).le)]
  have hAbsDet : |H.det| = ∏ i, |ev i| := by rw [hDetProd, Finset.abs_prod]
  rw [hAbsDet, Finset.prod_congr rfl (fun i _ => show π / (|ev i| / (2 * ħ)) =
    (2 * π * ħ) / |ev i| by field_simp [(hAbsPos i).ne']), Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]
  push_cast
  ring

/-- The well partition function of the `N`-bead polymer, `Z₀ = ∫_{ℝᴺ} e^{−f/ħ}`. -/
noncomputable def ringPolymerPartition {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) (ħ : ℝ) : ℝ :=
  ∫ x, Real.exp (-f x / ħ)

/-- The rate `Γ = (2/ħ) Im F` with `F = −ħ log Z`, `Z = Z₀ + Z_b`, i.e. `Γ = −2 arg Z`, where the
barrier contribution `Z_b` is the eigenbasis prescription `rotatedSaddleIntegral`. -/
noncomputable def ringPolymerImFRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (Sb ħ : ℝ) : ℝ :=
  -2 * Complex.arg ((ringPolymerPartition f ħ : ℂ) + rotatedSaddleIntegral H hH Sb ħ)

/-- **`N`-dimensional Im F rate under the Gaussian barrier prescription.** For a ring-polymer
action `f` with a nondegenerate minimum `x₀` (Hessian `A ≻ 0`), and with the barrier contribution
`Z_b` the Gaussian prescription `rotatedSaddleIntegral` in **free parameters** `Sb > f x₀` and a
symmetric `H` with exactly one negative eigenvalue and no zero eigenvalue,
`Γ ~ √(det A / |det H|) e^{−(Sb − f x₀)/ħ}` as `ħ → 0⁺`. `Sb` and `H` are not tied to `f`: the
imaginary part of `Z` comes from the prescription, not from a saddle of `f`. -/
theorem ringPolymerImF_asymptotic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → ((ι → ℝ) →L[ℝ] ℝ))
    (f'' : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ)) (x₀ : ι → ℝ) (A : Matrix ι ι ℝ)
    (hfDeriv : ∀ x, HasFDerivAt f (f' x) x) (hf'Deriv : HasFDerivAt f' f'' x₀)
    (hHess : ∀ h, f'' h h = h ⬝ᵥ (A *ᵥ h)) (hA : A.PosDef)
    (hSep : ∀ δ > 0, ∃ η > 0, ∀ x, δ ≤ ‖x - x₀‖ → f x₀ + η ≤ f x)
    (hInt : Integrable (fun x => Real.exp (-(f x - f x₀))))
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) (Sb : ℝ) (hDetH : H.det ≠ 0)
    (hOneNeg : (Finset.univ.filter fun i => hH.eigenvalues i < 0).card = 1)
    (hBarrier : f x₀ < Sb) :
    Tendsto (fun ħ => ringPolymerImFRate f H hH Sb ħ /
      (Real.sqrt (A.det / |H.det|) * Real.exp (-(Sb - f x₀) / ħ))) (𝓝[>] 0) (𝓝 1) := by
  set n := Fintype.card ι with hn
  have hDetA : 0 < A.det := hA.det_pos
  have hAbsH : 0 < |H.det| := abs_pos.2 hDetH
  set J : ℝ → ℝ := fun ħ => ∫ x, Real.exp (-(f x - f x₀) / ħ) with hJ
  set L : ℝ → ℝ := fun ħ => J ħ / Real.sqrt ((2 * π * ħ) ^ n / A.det) with hLdef
  have hL : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    have h := laplace_asymptotic_pi f (fun _ => 1) f' f'' x₀ A 1 hfDeriv hf'Deriv hHess hA hSep
      hInt continuous_const (fun _ => by simp)
    simpa only [one_mul] using h
  set E : ℝ → ℝ := fun ħ => Real.sqrt (A.det / |H.det|) * Real.exp (-(Sb - f x₀) / ħ) with hE
  have hEpos : ∀ ħ, 0 < E ħ := fun ħ =>
    mul_pos (Real.sqrt_pos.2 (div_pos hDetA hAbsH)) (Real.exp_pos _)
  have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    have hInv : Tendsto (fun ħ : ℝ => (Sb - f x₀) * ħ⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.2 hBarrier)
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hInv
    have h := hExp.const_mul (Real.sqrt (A.det / |H.det|))
    rw [mul_zero] at h
    refine h.congr fun ħ => ?_
    simp only [hE, Function.comp, div_eq_mul_inv, neg_mul]
  set u : ℝ → ℝ := fun ħ => E ħ / (2 * L ħ) with hu
  have hLpos : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 0 < L ħ := hL.eventually (lt_mem_nhds one_pos)
  have hu0 : Tendsto u (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := hE0.div (hL.const_mul 2) (by norm_num)
      rw [zero_div] at h
      exact h
    · filter_upwards [hLpos] with ħ hLp
      exact (div_pos (hEpos ħ) (by linarith)).ne'
  have hArctan : Tendsto (fun v : ℝ => Real.arctan v / v) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_arctan 0)
    simp only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul] at h
    norm_num at h
    refine h.congr fun v => ?_
    rw [div_eq_inv_mul]
  have hLim := (hArctan.comp hu0).mul (hL.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at hLim
  refine hLim.congr' ?_
  filter_upwards [hLpos, self_mem_nhdsWithin] with ħ hLp hħ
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
  set c : ℝ := 1 / 2 * Real.sqrt ((2 * π * ħ) ^ n / |H.det|) * Real.exp (-Sb / ħ) with hc
  set Z₀ : ℝ := ringPolymerPartition f ħ with hZ0def
  have hZ0pos : 0 < Z₀ := by rw [hZ0]; exact mul_pos (Real.exp_pos _) hJpos
  have hArg : Complex.arg ((Z₀ : ℂ) + rotatedSaddleIntegral H hH Sb ħ) =
      -Real.arctan (c / Z₀) := by
    rw [rotatedSaddleIntegral_eq H hH Sb ħ hħ' hDetH hOneNeg, ← hn, ← hc]
    set z : ℂ := (Z₀ : ℂ) + -Complex.I * (c : ℂ) with hz
    have hre : z.re = Z₀ := by simp [hz]
    have him : z.im = -c := by simp [hz]
    have hBound : |Complex.arg z| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hre]; exact hZ0pos))
    have hTan : Real.tan (Complex.arg z) = -c / Z₀ := by rw [Complex.tan_arg, hre, him]
    rw [← Real.arctan_neg, ← neg_div, ← Real.arctan_eq_of_tan_eq hTan
      ⟨(abs_lt.1 hBound).1, (abs_lt.1 hBound).2⟩]
  have hcu : c / Z₀ = u ħ := by
    have hSplitSqrt : Real.sqrt ((2 * π * ħ) ^ n / |H.det|) =
        Real.sqrt (A.det / |H.det|) * Real.sqrt ((2 * π * ħ) ^ n / A.det) := by
      rw [← Real.sqrt_mul (div_pos hDetA hAbsH).le]
      congr 1
      field_simp
    have hExpSplit : Real.exp (-Sb / ħ) =
        Real.exp (-(Sb - f x₀) / ħ) * Real.exp (-f x₀ / ħ) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hc, hu, hE, hLdef, hZ0, hSplitSqrt, hExpSplit]
    field_simp
  simp only [ringPolymerImFRate, ← hZ0def, hArg, hcu, Function.comp]
  have huPos : 0 < u ħ := div_pos (hEpos ħ) (by linarith)
  have hEq : Real.sqrt (A.det / |H.det|) * Real.exp (-(Sb - f x₀) / ħ) = 2 * L ħ * u ħ := by
    have h2L : 2 * L ħ ≠ 0 := by positivity
    simp only [hu]
    rw [mul_div_cancel₀ _ h2L]
  rw [hEq]
  field_simp

/-- The discretised Euclidean action of an `N`-bead ring polymer with imaginary-time step `Δτ`,
`S(q) = Σₖ [m (q_{k+1} − q_k)² / (2Δτ) + Δτ V(q_k)]`, indices modulo `N`. This is the `f`
to which `laplace_asymptotic_pi` and `ringPolymerImF_asymptotic` are applied. -/
noncomputable def ringPolymerAction (N : ℕ) [NeZero N] (m Δτ : ℝ) (V : ℝ → ℝ)
    (q : Fin N → ℝ) : ℝ :=
  ∑ k, (m * (q (k + 1) - q k) ^ 2 / (2 * Δτ) + Δτ * V (q k))

/-- On a collapsed (constant) polymer the action is `N Δτ V(x)`, the classical Boltzmann
exponent `β V(x)` with `β = N Δτ`. -/
theorem ringPolymerAction_const (N : ℕ) [NeZero N] (m Δτ : ℝ) (V : ℝ → ℝ) (x : ℝ) :
    ringPolymerAction N m Δτ V (fun _ => x) = N * Δτ * V x := by
  simp [ringPolymerAction, Finset.sum_const]
  ring

end Coelestis.RateTheory
