import Coelestis.AdvancedQuantum.JostPartialWaveOneZeros

/-!
# QA-07 · High-energy limit of the `ℓ = 1` Jost function and Levinson's theorem for `ℓ = 1`

**Theory.** For the `p`-wave radial equation `-φ'' + (2/r² + V) φ = k² φ` with a potential
supported in `[0, R]`, let `φ₁` be the regular solution (`φ₁ ~ r²`), `f₁(k, r) = e^{ikr}(k + i/r)`
the outgoing exterior solution and `F₁(k) = W(φ₁, f₁)(R)/(3i)` the Jost function of `jostFunction1_differentiable`
(normalised to `-1` for `V = 0`). Then `F₁(k) = -1 - (1/(3i))∫₀ᴿ V φ₁ f₁`, `φ₁` solves the
Green-function Volterra equation of the free `ℓ = 1` problem, `φ₁` obeys a bound uniform in
`Im k ≥ 0`, `|k|` large, and `F₁(k) → -1` as `|k| → ∞` in the closed upper half-plane, at the rate
`|F₁(k) + 1| ≤ 12 B R/|k|`. This was the last hypothesis of the `ℓ = 1` Levinson count `jostFunction1_levinson_of_tendsto`,
which therefore holds unconditionally (`jostFunction1_levinson_unconditional`).

**Setting and assumptions.** `R > 0`; `V : ℝ → ℂ` continuous on `[0, R]` (complex values allowed
up to `jostFunction1_tendsto_neg_one`), with `‖V‖ ≤ B` there where stated; real for `jostFunction1_levinson_unconditional`. Values of `V` outside
`[0, R]` are not used.

**Proof sketch.**
* For `κ² = k²`, `W(r) = W(φ₁(k), f₁(κ))(r)` has `W' = -V φ₁ f₁(κ)` on `(0, R]` and
  `W(0⁺) = -3i`, from `φ₁/r² → 1`, `φ₁'/r → 2` (`regularSolution1_origin`). The fundamental theorem of calculus
  with a limit at the endpoint gives `W(r) = -3i - ∫₀ʳ V φ₁ f₁(κ)`; at `r = R`, `κ = k` this is
  `jostFunction1_eq_neg_one_sub_integral`.
* `W(f₁(-k), f₁(k)) = -2ik³`, and at each point
  `-2ik³ φ₁ = W(φ₁, f₁(k)) f₁(-k) - W(φ₁, f₁(-k)) f₁(k)`. Inserting the identity for `κ = ±k`
  gives the Volterra equation `regularSolution1_volterra` with `G(r, s) = (f₁(-k,s) f₁(k,r) - f₁(k,s) f₁(-k,r))/(-2ik³)`
  and free solution `3(sin kr - kr cos kr)/(k³ r)`.
* `‖f₁(±k, s)‖ ≤ e^{±Im k · s}(‖k‖ + 1/s)`. For `s‖k‖ ≤ 1` the rescaled equation of `regularSolution1_reduced_volterra` gives
  `‖φ₁(s)‖ ≤ 3s²` once `B ≤ ‖k‖²`. For `s‖k‖ ≥ 1` let `M` be the maximum of `e^{-Im k · s}‖φ₁(s)‖`
  on `[1/‖k‖, R]`; the representation gives `M‖k‖² ≤ 6 + 2BR(6/‖k‖ + 2‖k‖M)`, so `M ≤ 15/‖k‖²`
  once `8BR ≤ ‖k‖`. Together, `‖φ₁(s)‖(‖k‖ + 1/s) ≤ (36/‖k‖) e^{Im k · s}` (`regularSolution1_norm_le`), hence
  `‖φ₁ f₁‖ ≤ 36/‖k‖` and `|F₁ + 1| ≤ 12BR/‖k‖` (`jostFunction1_add_one_norm_le`), and `F₁ → -1` (`jostFunction1_tendsto_neg_one`).

**Results.** `jostFunction1_eq_neg_one_sub_integral` integral representation of `F₁`; `regularSolution1_volterra` Green-function Volterra
equation; `regularSolution1_norm_le` `k`-uniform bound on `φ₁`; `jostFunction1_add_one_norm_le` rate `|F₁ + 1| ≤ 12BR/|k|`; `jostFunction1_tendsto_neg_one`
`F₁ → -1` in the closed upper half-plane; `jostFunction1_levinson_unconditional` Levinson's theorem for `ℓ = 1`,
`θ(∞) - θ(0+) = π · #{Im k ≥ 0, F₁(k) = 0}`, with no hypothesis on `F₁`. The general Wronskian
identity `regularSolution1_wronskian_eq` is an unnumbered helper.

**Not covered.** General `ℓ ≥ 2`; potentials without compact support. The bound of `regularSolution1_norm_le` is
of the form `s/(|k|(1 + |k|s))`, weaker than the sharp `s²/(1 + |k|s)²`, but sufficient for the
limit.

Catalogue: partial QA-07 (unnumbered `jostFunction1_levinson_unconditional`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-! ### Contract definitions: free `ℓ = 1` regular solution and Green function -/

/-- The free `ℓ = 1` regular solution normalised like `r²`,
`3 (f₁(-k, r) - f₁(k, r)) / (2k³) = 3 (sin kr - kr cos kr) / (k³ r)`. -/
noncomputable def freeRegularSolution1 (k : ℂ) (r : ℝ) : ℂ :=
  3 * (exteriorSolution1 (-k) r - exteriorSolution1 k r) / (2 * k ^ 3)

/-- The free `ℓ = 1` Green function
`G(r, s) = (f₁(-k, s) f₁(k, r) - f₁(k, s) f₁(-k, r)) / W(f₁(-k), f₁(k))`, with the constant
Wronskian `W(f₁(-k), f₁(k)) = -2ik³`. -/
noncomputable def freeGreen1 (k : ℂ) (r s : ℝ) : ℂ :=
  (exteriorSolution1 (-k) s * exteriorSolution1 k r -
    exteriorSolution1 k s * exteriorSolution1 (-k) r) / (-2 * I * k ^ 3)

/-! ### Helpers -/

open scoped Interval

private lemma pw1he_phi_cont (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (k : ℂ) : Continuous (regularSolution1 R V k) :=
  Continuous.comp (f := fun r : ℝ => ((k, r) : ℂ × ℝ))
    (regularSolution1_differentiable R V hR hV 0).2.2.1 (continuous_const.prodMk continuous_id)

private lemma pw1he_ofReal_sq_ne {r : ℝ} (hr : r ≠ 0) : ((r : ℂ)) ^ 2 ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr)

/-- `‖f₁(κ, s)‖ ≤ e^{-Im κ · s} (‖κ‖ + 1/s)` for `s > 0`. -/
private lemma pw1he_ext_norm_le (κ : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖exteriorSolution1 κ s‖ ≤ Real.exp (-(κ.im * s)) * (‖κ‖ + 1 / s) := by
  unfold exteriorSolution1
  rw [norm_mul, Complex.norm_exp]
  have hre : (I * κ * (s : ℂ)).re = -(κ.im * s) := by simp
  rw [hre]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) (Real.exp_pos _).le
  rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hs.le]

/-- `φ₁ · f₁(κ)` is continuous on `ℝ` (the `1/r` of `f₁` is cancelled by `φ₁ ~ r²`). -/
private lemma pw1he_prod_cont (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (k κ : ℂ) : Continuous fun t => regularSolution1 R V k t * exteriorSolution1 κ t := by
  have hφ := pw1he_phi_cont R V hR hV k
  obtain ⟨h0, -, hlim, -⟩ := regularSolution1_origin R V hR hV k
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    simp only [h0, zero_mul]
    have hb : Continuous fun x : ℝ => (x : ℂ) * (exp (I * κ * x) * (κ * x + I)) := by fun_prop
    have hb0 : Tendsto (fun x : ℝ => (x : ℂ) * (exp (I * κ * x) * (κ * x + I))) (𝓝[≠] 0)
        (𝓝 0) := by
      have := hb.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hprod := hlim.mul hb0
    rw [mul_zero] at hprod
    refine hprod.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    simp only [exteriorSolution1]
    field_simp
  · exact hφ.continuousAt.mul (exteriorSolution1_ode κ ht).1.continuousAt

private lemma pw1he_integrable (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (k κ : ℂ) {r : ℝ} (hr : r ∈ Icc 0 R) :
    IntervalIntegrable (fun s => V s * regularSolution1 R V k s * exteriorSolution1 κ s)
      MeasureTheory.volume 0 r := by
  have hsub : uIcc 0 r ⊆ Icc 0 R := by
    rw [uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2
  have h := (hV.mono hsub).mul (pw1he_prod_cont R V hR hV k κ).continuousOn
  refine (h.congr fun s _ => ?_).intervalIntegrable
  simp only [Pi.mul_apply, mul_assoc]

/-- The reduced solution `w = φ₁ / r²` is continuous on `ℝ`. -/
private lemma pw1he_reduced_cont (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    Continuous (pw1Reduced (clampedPotential R V) (k ^ 2)) := by
  have hφ := pw1he_phi_cont R V hR hV k
  have hlim := (regularSolution1_origin R V hR hV k).2.2.1
  have h0 := (regularSolution1_reduced_volterra R V hR hV k).1
  have heq : ∀ r : ℝ, r ≠ 0 → pw1Reduced (clampedPotential R V) (k ^ 2) r =
      regularSolution1 R V k r / (r : ℂ) ^ 2 := by
    intro r hr
    have := pw1he_ofReal_sq_ne hr
    unfold regularSolution1
    field_simp
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, h0]
    exact hlim.congr' (eventually_nhdsWithin_of_forall fun x hx => (heq x hx).symm)
  · have hc : ContinuousAt (fun x : ℝ => regularSolution1 R V k x / (x : ℂ) ^ 2) r :=
      hφ.continuousAt.div (by fun_prop) (pw1he_ofReal_sq_ne hr)
    refine hc.congr ?_
    filter_upwards [eventually_ne_nhds hr] with x hx using (heq x hx).symm

/-- The Wronskian of the two free exterior solutions is `-2ik³`. -/
private lemma pw1he_ext_wronskian (k : ℂ) (r : ℝ) :
    exteriorSolution1 (-k) r * exteriorSolution1Deriv k r -
      exteriorSolution1Deriv (-k) r * exteriorSolution1 k r = -2 * I * k ^ 3 := by
  have he : exp (I * (-k) * r) * exp (I * k * r) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  unfold exteriorSolution1 exteriorSolution1Deriv
  calc _ = exp (I * (-k) * r) * exp (I * k * r) *
        ((-k + I / r) * (I * k ^ 2 - k / r - I / r ^ 2) -
          (I * (-k) ^ 2 - (-k) / r - I / r ^ 2) * (k + I / r)) := by ring
    _ = -2 * I * k ^ 3 := by rw [he]; ring

/-! ### `jostFunction1_eq_neg_one_sub_integral` · The Wronskian integral identity -/

/-- **Wronskian integral identity.** For `0 < r ≤ R` and `κ² = k²`,
`W(φ₁(k), f₁(κ))(r) = -3i - ∫₀ʳ V φ₁(k) f₁(κ)`. -/
theorem regularSolution1_wronskian_eq (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k κ : ℂ) (hκ : κ ^ 2 = k ^ 2) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolution1 R V k r * exteriorSolution1Deriv κ r -
        regularSolution1Deriv R V k r * exteriorSolution1 κ r =
      -3 * I - ∫ s in (0 : ℝ)..r, V s * regularSolution1 R V k s * exteriorSolution1 κ s := by
  set Wf : ℝ → ℂ := fun t => regularSolution1 R V k t * exteriorSolution1Deriv κ t -
    regularSolution1Deriv R V k t * exteriorSolution1 κ t with hWf
  have hderiv : ∀ t ∈ Ioc 0 R, HasDerivAt Wf
      (-(V t * regularSolution1 R V k t * exteriorSolution1 κ t)) t := by
    intro t ht
    obtain ⟨h1, h2⟩ := regularSolution1_ode R V hR.le hV k ht
    obtain ⟨h3, h4⟩ := exteriorSolution1_ode κ ht.1.ne'
    convert (h1.mul h4).sub (h2.mul h3) using 1
    linear_combination (regularSolution1 R V k t * exteriorSolution1 κ t) * hκ
  have hint : IntervalIntegrable
      (fun t => -(V t * regularSolution1 R V k t * exteriorSolution1 κ t))
      MeasureTheory.volume 0 r :=
    (pw1he_integrable R V hR.le hV k κ ⟨hr.1.le, hr.2⟩).neg
  obtain ⟨h0, -, hlim, hlim'⟩ := regularSolution1_origin R V hR.le hV k
  have ha : Tendsto Wf (𝓝[>] 0) (𝓝 (-3 * I)) := by
    have hA : Continuous fun x : ℝ => exp (I * κ * x) * (I * κ ^ 2 * (x : ℂ) ^ 2 - κ * x - I) := by
      fun_prop
    have hB : Continuous fun x : ℝ => exp (I * κ * x) * (κ * x + I) := by fun_prop
    have hA0 := (hA.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have hB0 := (hB.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have hT := (hlim.mul hA0).sub (hlim'.mul hB0)
    have hval : (1 : ℂ) * (exp (I * κ * ((0 : ℝ) : ℂ)) * (I * κ ^ 2 * ((0 : ℝ) : ℂ) ^ 2 -
        κ * ((0 : ℝ) : ℂ) - I)) - 2 * (exp (I * κ * ((0 : ℝ) : ℂ)) *
        (κ * ((0 : ℝ) : ℂ) + I)) = -3 * I := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring
    rw [hval] at hT
    refine (hT.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)).mono_left
      (nhdsWithin_mono _ fun x hx => (Set.mem_Ioi.mp hx).ne')
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    simp only [hWf, exteriorSolution1, exteriorSolution1Deriv]
    field_simp
  have hb : Tendsto Wf (𝓝[<] r) (𝓝 (Wf r)) :=
    (hderiv r hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr.1
    (fun t ht => hderiv t ⟨ht.1, ht.2.le.trans hr.2⟩) hint ha hb
  rw [intervalIntegral.integral_neg] at hFTC
  simp only [hWf] at hFTC ⊢
  linear_combination -hFTC

/-- **Integral representation of the `ℓ = 1` Jost function.** For `R > 0` and `V`
continuous on `[0, R]`, `F₁(k) = -1 - (1/(3i)) ∫₀ᴿ V φ₁(k) f₁(k)`. -/
theorem jostFunction1_eq_neg_one_sub_integral (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) :
    jostFunction1 R V k = -1 -
      (∫ s in (0 : ℝ)..R, V s * regularSolution1 R V k s * exteriorSolution1 k s) / (3 * I) := by
  have h := regularSolution1_wronskian_eq R V hR hV k k rfl ⟨hR, le_rfl⟩
  unfold jostFunction1
  rw [h]
  have h3 : (3 : ℂ) * I ≠ 0 := by simp
  field_simp

/-! ### `regularSolution1_volterra` · The Green-function Volterra equation -/

/-- Basis decomposition at a point: `-2ik³ φ₁ = W(φ₁, f₁(k)) f₁(-k) - W(φ₁, f₁(-k)) f₁(k)`,
with the Wronskians replaced by the integral identity. -/
private lemma pw1he_rep (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R))
    (k : ℂ) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolution1 R V k r * (-2 * I * k ^ 3) =
      (-3 * I - ∫ s in (0 : ℝ)..r, V s * regularSolution1 R V k s * exteriorSolution1 k s) *
          exteriorSolution1 (-k) r -
        (-3 * I - ∫ s in (0 : ℝ)..r, V s * regularSolution1 R V k s *
          exteriorSolution1 (-k) s) * exteriorSolution1 k r := by
  have h1 := regularSolution1_wronskian_eq R V hR hV k k rfl hr
  have h2 := regularSolution1_wronskian_eq R V hR hV k (-k) (by ring) hr
  have hext := pw1he_ext_wronskian k r
  rw [← h1, ← h2]
  linear_combination (-(regularSolution1 R V k r)) * hext

/-- **Green-function Volterra equation for `ℓ = 1`.** For `R > 0`, `V` continuous on
`[0, R]`, `k ≠ 0` and `0 < r ≤ R`,
`φ₁(k, r) = φ₁⁰(k, r) + ∫₀ʳ G(r, s) V(s) φ₁(k, s) ds`, with the free regular solution
`φ₁⁰ = 3(sin kr - kr cos kr)/(k³ r)` and the free `ℓ = 1` Green function `G` (`freeGreen1`). -/
theorem regularSolution1_volterra (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (k : ℂ) (hk : k ≠ 0) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    regularSolution1 R V k r = freeRegularSolution1 k r +
      ∫ s in (0 : ℝ)..r, freeGreen1 k r s * V s * regularSolution1 R V k s := by
  have hW : (-2 * I * k ^ 3) ≠ 0 := by simp [hk]
  have hrep := pw1he_rep R V hR hV k hr
  have hrI : r ∈ Icc 0 R := ⟨hr.1.le, hr.2⟩
  have hint1 := pw1he_integrable R V hR.le hV k (-k) hrI
  have hint2 := pw1he_integrable R V hR.le hV k k hrI
  have hfun : (fun s => freeGreen1 k r s * V s * regularSolution1 R V k s) = fun s =>
      exteriorSolution1 k r / (-2 * I * k ^ 3) *
          (V s * regularSolution1 R V k s * exteriorSolution1 (-k) s) -
        exteriorSolution1 (-k) r / (-2 * I * k ^ 3) *
          (V s * regularSolution1 R V k s * exteriorSolution1 k s) := by
    funext s
    unfold freeGreen1
    ring
  rw [hfun, intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [← mul_div_cancel_right₀ (regularSolution1 R V k r) hW, hrep]
  unfold freeRegularSolution1
  have hk3 : k ^ 3 ≠ 0 := pow_ne_zero _ hk
  field_simp
  ring

/-! ### `regularSolution1_norm_le` · A `k`-uniform bound on `φ₁` -/

/-- Small-`r` bound from the rescaled Volterra equation: if `r‖k‖ ≤ 1` and `B ≤ ‖k‖²`, then
`‖φ₁(k, r)‖ ≤ 3r²`. -/
private lemma pw1he_small (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R) (hV : ContinuousOn V (Icc 0 R))
    (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ) (hkB : B ≤ ‖k‖ ^ 2) {r : ℝ}
    (hr : r ∈ Icc 0 R) (hrk : r * ‖k‖ ≤ 1) :
    ‖regularSolution1 R V k r‖ ≤ 3 * r ^ 2 := by
  set w := pw1Reduced (clampedPotential R V) (k ^ 2) with hw
  have hwc : Continuous w := pw1he_reduced_cont R V hR hV k
  obtain ⟨r₁, hr₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hr.1⟩
    hwc.norm.continuousOn
  set m := ‖w r₁‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  have hle : ∀ t ∈ Icc 0 r, ‖w t‖ ≤ m := fun t ht => hmax ht
  have hr₁R : r₁ ∈ Icc 0 R := ⟨hr₁.1, hr₁.2.trans hr.2⟩
  have hvol := (regularSolution1_reduced_volterra R V hR hV k).2 r₁ hr₁R
  rw [← hw] at hvol
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR⟩)
  have hBk0 : 0 ≤ B + ‖k‖ ^ 2 := by positivity
  have hC : ∀ t ∈ Ι (0 : ℝ) 1, ‖pw1Kernel t * ((V (r₁ * t) - k ^ 2) * w (r₁ * t))‖ ≤
      1 / 3 * ((B + ‖k‖ ^ 2) * m) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have hrt : r₁ * t ∈ Icc 0 r :=
      ⟨mul_nonneg hr₁.1 ht0, (mul_le_of_le_one_right hr₁.1 ht.2).trans hr₁.2⟩
    have hrtR : r₁ * t ∈ Icc 0 R := ⟨hrt.1, hrt.2.trans hr.2⟩
    have ht4 : t ^ 4 ≤ t := by
      have : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht.2
      nlinarith
    have hK : ‖pw1Kernel t‖ ≤ 1 / 3 := by
      unfold pw1Kernel
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
      have : 0 ≤ t ^ 4 := by positivity
      linarith [ht.2]
    rw [norm_mul, norm_mul]
    have hVk : ‖V (r₁ * t) - k ^ 2‖ ≤ B + ‖k‖ ^ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_pow]; exact add_le_add (hB _ hrtR) le_rfl)
    have h1 := hle _ hrt
    exact mul_le_mul hK (mul_le_mul hVk h1 (norm_nonneg _) hBk0) (by positivity) (by norm_num)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hC
  rw [sub_zero, abs_one, mul_one] at hint
  have hX : r₁ ^ 2 * (B + ‖k‖ ^ 2) ≤ 2 := by
    have h1 : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₁.1 hr₁.2 2
    have h2 : r ^ 2 * ‖k‖ ^ 2 ≤ 1 := by
      have : (r * ‖k‖) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hr.1 (norm_nonneg _)) hrk
      nlinarith
    nlinarith [sq_nonneg r₁, sq_nonneg r]
  have hmle : m ≤ 3 := by
    have hwr : ‖w r₁‖ ≤ 1 + r₁ ^ 2 * (1 / 3 * ((B + ‖k‖ ^ 2) * m)) := by
      rw [congrArg norm hvol]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      gcongr
    rw [← hm] at hwr
    nlinarith [mul_le_mul_of_nonneg_right hX hm0]
  have hφ : regularSolution1 R V k r = (r : ℂ) ^ 2 * w r := rfl
  rw [hφ, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have := hle r ⟨hr.1, le_rfl⟩
  nlinarith [sq_nonneg r]

/-- **`k`-uniform bound on the `ℓ = 1` regular solution.** Let `R > 0`, `V` continuous
on `[0, R]` with `‖V‖ ≤ B` there, and `Im k ≥ 0`, `k ≠ 0`, `1 ≤ R‖k‖`, `B ≤ ‖k‖²`, `8BR ≤ ‖k‖`.
Then for `0 < s ≤ R`, `‖φ₁(k, s)‖ (‖k‖ + 1/s) ≤ (36/‖k‖) e^{Im k · s}`; equivalently
`‖φ₁(k, s)‖ ≤ 36 s e^{Im k · s} / (‖k‖ (1 + ‖k‖ s))`. -/
theorem regularSolution1_norm_le (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ)
    (hk : 0 ≤ k.im) (hk0 : k ≠ 0) (hkR : 1 ≤ R * ‖k‖) (hkB : B ≤ ‖k‖ ^ 2)
    (hkBR : 8 * B * R ≤ ‖k‖) {s : ℝ} (hs : s ∈ Ioc 0 R) :
    ‖regularSolution1 R V k s‖ * (‖k‖ + 1 / s) ≤ 36 / ‖k‖ * Real.exp (k.im * s) := by
  set K := ‖k‖ with hKdef
  have hK : 0 < K := norm_pos_iff.mpr hk0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR.le⟩)
  set y := k.im with hy
  set φ := regularSolution1 R V k with hφdef
  have haR : 1 / K ≤ R := by rw [div_le_iff₀ hK]; linarith
  let ψ : ℝ → ℝ := fun t => ‖φ t‖ * Real.exp (-(y * t))
  have hψc : Continuous ψ := by
    have := pw1he_phi_cont R V hR.le hV k
    fun_prop
  obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨R, haR, le_rfl⟩
    hψc.continuousOn
  set M := ψ r₀ with hM
  have hM0 : 0 ≤ M := by positivity
  have hr₀pos : 0 < r₀ := lt_of_lt_of_le (by positivity) hr₀.1
  have hr₀K : 1 ≤ r₀ * K := by
    have := hr₀.1; rw [div_le_iff₀ hK] at this; linarith
  -- the pointwise bound `‖φ t‖ (K + 1/t) ≤ P e^{yt}` with `P = 6/K + 2KM`
  have hP : ∀ t ∈ Ioc 0 R, ‖φ t‖ * (K + 1 / t) ≤ (6 / K + 2 * K * M) * Real.exp (y * t) := by
    intro t ht
    have ht0 := ht.1
    have hE1 : 1 ≤ Real.exp (y * t) := Real.one_le_exp (mul_nonneg hk ht0.le)
    have hinv : t * (1 / t) = 1 := by field_simp
    by_cases htK : t * K ≤ 1
    · have hsmall := pw1he_small R V hR.le hV B hB k hkB ⟨ht0.le, ht.2⟩ htK
      have htle : t ≤ 1 / K := by rw [le_div_iff₀ hK]; linarith
      have h1 : ‖φ t‖ * (K + 1 / t) ≤ 3 * t ^ 2 * (K + 1 / t) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      have h2 : 3 * t ^ 2 * (K + 1 / t) = 3 * t * (t * K) + 3 * t * (t * (1 / t)) := by ring
      rw [hinv] at h2
      have h3 : 3 * t ^ 2 * (K + 1 / t) ≤ 6 / K := by
        rw [h2]
        have : 3 * t * (t * K) ≤ 3 * t := by nlinarith
        have h6 : 6 * t ≤ 6 / K := by
          rw [show 6 / K = 6 * (1 / K) by ring]; nlinarith
        linarith
      have h4 : 6 / K ≤ (6 / K + 2 * K * M) * Real.exp (y * t) := by
        have : 0 ≤ 2 * K * M := by positivity
        nlinarith [(by positivity : (0 : ℝ) ≤ 6 / K)]
      linarith
    · push Not at htK
      have htI : t ∈ Icc (1 / K) R := ⟨by rw [div_le_iff₀ hK]; linarith, ht.2⟩
      have hψt : ψ t ≤ M := hmax htI
      have hφt : ‖φ t‖ ≤ M * Real.exp (y * t) := by
        have : ‖φ t‖ = ψ t * Real.exp (y * t) := by
          simp only [ψ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rw [this]; exact mul_le_mul_of_nonneg_right hψt (Real.exp_pos _).le
      have h1t : 1 / t ≤ K := by rw [div_le_iff₀ ht0]; linarith
      calc ‖φ t‖ * (K + 1 / t) ≤ M * Real.exp (y * t) * (2 * K) := by
            gcongr; linarith
        _ = 2 * K * M * Real.exp (y * t) := by ring
        _ ≤ (6 / K + 2 * K * M) * Real.exp (y * t) := by
            gcongr; linarith [(by positivity : (0 : ℝ) ≤ 6 / K)]
  set P := 6 / K + 2 * K * M with hPdef
  have hP0 : 0 ≤ P := by positivity
  -- integral bounds at `r₀`
  have hr₀I : r₀ ∈ Ioc 0 R := ⟨hr₀pos, hr₀.2⟩
  have hI2 : ‖∫ s in (0 : ℝ)..r₀, V s * φ s * exteriorSolution1 k s‖ ≤ B * P * R := by
    have hC : ∀ t ∈ Ι (0 : ℝ) r₀, ‖V t * φ t * exteriorSolution1 k t‖ ≤ B * P := by
      intro t ht
      rw [Set.uIoc_of_le hr₀pos.le] at ht
      have htR : t ∈ Ioc 0 R := ⟨ht.1, ht.2.trans hr₀.2⟩
      have hext := pw1he_ext_norm_le k ht.1
      rw [← hy] at hext
      rw [norm_mul, norm_mul]
      calc ‖V t‖ * ‖φ t‖ * ‖exteriorSolution1 k t‖
          ≤ B * ‖φ t‖ * (Real.exp (-(y * t)) * (K + 1 / t)) := by
            gcongr; exact hB t ⟨ht.1.le, htR.2⟩
        _ = B * Real.exp (-(y * t)) * (‖φ t‖ * (K + 1 / t)) := by ring
        _ ≤ B * Real.exp (-(y * t)) * (P * Real.exp (y * t)) := by
            exact mul_le_mul_of_nonneg_left (hP t htR) (mul_nonneg hB0 (Real.exp_pos _).le)
        _ = B * P := by
            rw [show B * Real.exp (-(y * t)) * (P * Real.exp (y * t)) =
              B * P * (Real.exp (-(y * t)) * Real.exp (y * t)) by ring, ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, mul_one]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hC).trans ?_
    rw [sub_zero, abs_of_pos hr₀pos]
    exact mul_le_mul_of_nonneg_left hr₀.2 (by positivity)
  have hI1 : ‖∫ s in (0 : ℝ)..r₀, V s * φ s * exteriorSolution1 (-k) s‖ ≤
      B * P * Real.exp (y * r₀) ^ 2 * R := by
    have hC : ∀ t ∈ Ι (0 : ℝ) r₀, ‖V t * φ t * exteriorSolution1 (-k) t‖ ≤
        B * P * Real.exp (y * r₀) ^ 2 := by
      intro t ht
      rw [Set.uIoc_of_le hr₀pos.le] at ht
      have htR : t ∈ Ioc 0 R := ⟨ht.1, ht.2.trans hr₀.2⟩
      have hext := pw1he_ext_norm_le (-k) ht.1
      rw [norm_neg, Complex.neg_im, neg_mul, neg_neg, ← hy] at hext
      have hexp : Real.exp (y * t) ≤ Real.exp (y * r₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)
      rw [norm_mul, norm_mul]
      calc ‖V t‖ * ‖φ t‖ * ‖exteriorSolution1 (-k) t‖
          ≤ B * ‖φ t‖ * (Real.exp (y * t) * (K + 1 / t)) := by
            gcongr; exact hB t ⟨ht.1.le, htR.2⟩
        _ = B * Real.exp (y * t) * (‖φ t‖ * (K + 1 / t)) := by ring
        _ ≤ B * Real.exp (y * t) * (P * Real.exp (y * t)) := by
            exact mul_le_mul_of_nonneg_left (hP t htR) (mul_nonneg hB0 (Real.exp_pos _).le)
        _ = B * P * Real.exp (y * t) ^ 2 := by ring
        _ ≤ B * P * Real.exp (y * r₀) ^ 2 := by gcongr
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hC).trans ?_
    rw [sub_zero, abs_of_pos hr₀pos]
    exact mul_le_mul_of_nonneg_left hr₀.2 (by positivity)
  -- the representation at `r₀`
  have hrep := pw1he_rep R V hR hV k hr₀I
  set Ep := Real.exp (y * r₀) with hEp
  set Em := Real.exp (-(y * r₀)) with hEm
  have hEE : Em * Ep = 1 := by rw [hEm, hEp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hEm1 : Em ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hEm0 : 0 < Em := Real.exp_pos _
  have hEp0 : 0 < Ep := Real.exp_pos _
  have hu1 : ‖exteriorSolution1 (-k) r₀‖ ≤ Ep * (2 * K) := by
    have h := pw1he_ext_norm_le (-k) hr₀pos
    rw [norm_neg, Complex.neg_im, neg_mul, neg_neg, ← hy] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hEp0.le)
    have : 1 / r₀ ≤ K := by rw [div_le_iff₀ hr₀pos]; linarith
    linarith
  have hu2 : ‖exteriorSolution1 k r₀‖ ≤ Em * (2 * K) := by
    have h := pw1he_ext_norm_le k hr₀pos
    rw [← hy] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hEm0.le)
    have : 1 / r₀ ≤ K := by rw [div_le_iff₀ hr₀pos]; linarith
    linarith
  have hnormW : ‖(-2 * I * k ^ 3 : ℂ)‖ = 2 * K ^ 3 := by
    simp [norm_pow, hKdef]
  have h3I : ‖(-3 * I : ℂ)‖ = 3 := by simp
  have hmain : ‖φ r₀‖ * (2 * K ^ 3) ≤ (3 + B * P * R) * (Ep * (2 * K)) +
      (3 + B * P * Ep ^ 2 * R) * (Em * (2 * K)) := by
    rw [← hnormW, ← norm_mul, hrep]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) hu1 (norm_nonneg _) (by positivity)
      rw [h3I]; linarith
    · rw [norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans ?_) hu2 (norm_nonneg _) (by positivity)
      rw [h3I]; linarith
  have hMφ : M = ‖φ r₀‖ * Em := rfl
  -- multiply by `Em`
  have hmain2 : M * (2 * K ^ 3) ≤ 2 * ((3 + B * P * R) * (2 * K)) := by
    have h := mul_le_mul_of_nonneg_right hmain hEm0.le
    have hq : 0 ≤ B * P * R := by positivity
    have hE2 : Em ^ 2 ≤ 1 := by nlinarith
    have hexp : ((3 + B * P * R) * (Ep * (2 * K)) +
        (3 + B * P * Ep ^ 2 * R) * (Em * (2 * K))) * Em =
        (3 + B * P * R) * (2 * K) + (3 * Em ^ 2 + B * P * R) * (2 * K) := by
      have : Ep * Em = 1 := by rw [mul_comm]; exact hEE
      linear_combination (2 * K * (3 + B * P * R) + 2 * K * B * P * R * Ep * Em +
        2 * K * B * P * R) * this
    rw [hexp] at h
    have : (3 * Em ^ 2 + B * P * R) * (2 * K) ≤ (3 + B * P * R) * (2 * K) := by
      gcongr; linarith
    calc M * (2 * K ^ 3) = ‖φ r₀‖ * (2 * K ^ 3) * Em := by rw [hMφ]; ring
      _ ≤ _ := h
      _ ≤ _ := by linarith
  -- solve for `M`
  have hMK : M * K ^ 2 ≤ 15 := by
    have h1 : M * K ^ 2 ≤ 2 * (3 + B * P * R) := by
      have : M * K ^ 2 * (2 * K) ≤ 2 * (3 + B * P * R) * (2 * K) := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hBRK : B * R * (6 / K) ≤ 3 / 4 := by
      have : B * R ≤ K / 8 := by linarith
      calc B * R * (6 / K) ≤ K / 8 * (6 / K) := by gcongr
        _ = 3 / 4 := by field_simp; ring
    have hBRK2 : B * R * (2 * K * M) ≤ K / 8 * (2 * K * M) := by
      gcongr; linarith
    have : B * P * R = B * R * (6 / K) + B * R * (2 * K * M) := by rw [hPdef]; ring
    nlinarith
  have hPle : P ≤ 36 / K := by
    have : 2 * K * M ≤ 30 / K := by
      rw [le_div_iff₀ hK]; nlinarith
    rw [hPdef, show 36 / K = 6 / K + 30 / K by ring]
    linarith
  calc ‖φ s‖ * (K + 1 / s) ≤ P * Real.exp (y * s) := hP s hs
    _ ≤ 36 / K * Real.exp (y * s) := mul_le_mul_of_nonneg_right hPle (Real.exp_pos _).le

/-! ### `jostFunction1_add_one_norm_le`, `jostFunction1_tendsto_neg_one` · The high-energy limit -/

/-- **High-energy rate for the `ℓ = 1` Jost function.** Under the hypotheses of
`regularSolution1_norm_le`, `‖F₁(k) + 1‖ ≤ 12 B R / ‖k‖`. -/
theorem jostFunction1_add_one_norm_le (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (B : ℝ) (hB : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ B) (k : ℂ)
    (hk : 0 ≤ k.im) (hk0 : k ≠ 0) (hkR : 1 ≤ R * ‖k‖) (hkB : B ≤ ‖k‖ ^ 2)
    (hkBR : 8 * B * R ≤ ‖k‖) :
    ‖jostFunction1 R V k + 1‖ ≤ 12 * B * R / ‖k‖ := by
  have hK : 0 < ‖k‖ := norm_pos_iff.mpr hk0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR.le⟩)
  have hF : jostFunction1 R V k + 1 =
      -(∫ s in (0 : ℝ)..R, V s * regularSolution1 R V k s * exteriorSolution1 k s) / (3 * I) := by
    rw [jostFunction1_eq_neg_one_sub_integral R V hR hV k]; ring
  have h3 : ‖(3 * I : ℂ)‖ = 3 := by simp
  rw [hF, norm_div, norm_neg, h3]
  have hC : ∀ t ∈ Ι (0 : ℝ) R, ‖V t * regularSolution1 R V k t * exteriorSolution1 k t‖ ≤
      B * (36 / ‖k‖) := by
    intro t ht
    rw [Set.uIoc_of_le hR.le] at ht
    have hext := pw1he_ext_norm_le k ht.1
    have hφ := regularSolution1_norm_le R V hR hV B hB k hk hk0 hkR hkB hkBR ht
    rw [norm_mul, norm_mul]
    calc ‖V t‖ * ‖regularSolution1 R V k t‖ * ‖exteriorSolution1 k t‖
        ≤ B * ‖regularSolution1 R V k t‖ * (Real.exp (-(k.im * t)) * (‖k‖ + 1 / t)) := by
          gcongr; exact hB t ⟨ht.1.le, ht.2⟩
      _ = B * Real.exp (-(k.im * t)) * (‖regularSolution1 R V k t‖ * (‖k‖ + 1 / t)) := by ring
      _ ≤ B * Real.exp (-(k.im * t)) * (36 / ‖k‖ * Real.exp (k.im * t)) :=
          mul_le_mul_of_nonneg_left hφ (mul_nonneg hB0 (Real.exp_pos _).le)
      _ = B * (36 / ‖k‖) := by
          rw [show B * Real.exp (-(k.im * t)) * (36 / ‖k‖ * Real.exp (k.im * t)) =
            B * (36 / ‖k‖) * (Real.exp (-(k.im * t)) * Real.exp (k.im * t)) by ring,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hC
  rw [sub_zero, abs_of_pos hR] at hint
  calc ‖∫ s in (0 : ℝ)..R, V s * regularSolution1 R V k s * exteriorSolution1 k s‖ / 3
      ≤ B * (36 / ‖k‖) * R / 3 := by gcongr
    _ = 12 * B * R / ‖k‖ := by field_simp; ring

/-- **High-energy limit of the `ℓ = 1` Jost function.** For `R > 0` and `V`
continuous on `[0, R]`, `F₁(k) → -1` as `|k| → ∞` within the closed upper half-plane. -/
theorem jostFunction1_tendsto_neg_one (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) :
    Tendsto (jostFunction1 R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hR.le⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : Tendsto (fun k : ℂ => ‖k‖) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      atTop := tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have hlim : Tendsto (fun k : ℂ => 12 * B * R / ‖k‖)
      (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 0) := by
    simpa [div_eq_mul_inv] using hnorm.inv_tendsto_atTop.const_mul (12 * B * R)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  set T := max (max (8 * B * R) (1 / R)) (max B 1) with hT
  have hev : ∀ᶠ k in Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}, T ≤ ‖k‖ :=
    hnorm.eventually (eventually_ge_atTop _)
  filter_upwards [hev, mem_inf_of_right (mem_principal_self _)] with k hkn hkim
  have h1 : 1 ≤ ‖k‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hkn)
  have hBk : B ≤ ‖k‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hkn)
  have h8 : 8 * B * R ≤ ‖k‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hkn)
  have hRk : 1 / R ≤ ‖k‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hkn)
  have hk0 : k ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have hkR : 1 ≤ R * ‖k‖ := by
    rw [div_le_iff₀ hR] at hRk; linarith
  have hkB : B ≤ ‖k‖ ^ 2 := by nlinarith
  rw [sub_neg_eq_add]
  exact jostFunction1_add_one_norm_le R V hR hV B hB k hkim hk0 hkR hkB h8

/-! ### `jostFunction1_levinson_unconditional` · Levinson's theorem for `ℓ = 1` -/

/-- **Levinson's theorem for `ℓ = 1` and a compactly supported potential.** For `R > 0`
and a real potential continuous on `[0, R]`, every continuous argument `θ` of the `ℓ = 1` Jost
function on `(0, ∞)` has limits at `0+` and `+∞`, and
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F₁(k) = 0}`: the number of bound states, a zero-energy state
counting as one. No property of `F₁` is assumed: the high-energy limit is `jostFunction1_tendsto_neg_one` and the
remaining hypotheses of `jostFunction1_levinson` are `jostFunction1_threshold` and `jostFunction1_upper_zero_bound_state`, `jostFunction1_upper_zero_simple`, `jostFunction1_upper_zeros_finite`. -/
theorem jostFunction1_levinson_unconditional (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunction1 R V k = ‖jostFunction1 R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunction1 R V k = 0} : ℝ) := by
  exact jostFunction1_levinson_of_tendsto R V hR hV hReal (jostFunction1_tendsto_neg_one R V hR hV)
    θ hθc hθ

end Coelestis.AdvancedQuantum
