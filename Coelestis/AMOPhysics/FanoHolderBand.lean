import Coelestis.AMOPhysics.FanoSeveralContinua

/-!
# AM-28 · Fano line shape with Hölder spectral functions

Theory: Fano (1961), one discrete state of energy `E` coupled to `n` continuum channels on the
finite band `[a, b]` by continuous real couplings `c j`, with optical drive `d` to the discrete
state and `τ j u` to the continuum states. The absorption at an interior energy `x` tends to

  `σ_a (q + ε)² / (1 + ε²) + σ_b`

with the same `Γ`, `Δ`, `ε`, `q`, `σ_a` and `σ_b` as in FanoSeveralContinua.

What changes: FanoSeveralContinua (and FanoGeneralDrive, FanoDrivenBand, FanoBandBoundary)
assume a bounded secant slope `|f u − f x| ≤ L |x − u|` of each summed spectral function
`f ∈ {Σ c_j², Σ c_j τ_j, Σ τ_j²}` at `x`. Here that input is replaced by the weaker Hölder
condition `|f u − f x| ≤ L |x − u|^α` with any exponent `α > 0` (the classical
Plemelj–Privalov condition for boundary values of a Cauchy integral). The case `α = 1` is the
bounded secant slope, so this strictly generalizes the earlier results; spectral functions with a
square-root threshold such as `√|u − x|` are now covered.

Assumptions: every `c j`, `τ j` continuous, `a < x < b`, `0 < α`, `0 ≤ L`, and the Hölder
bounds of the three summed spectral functions on `[a, b]`. The Fano profile assumes
`K = Σ_j c_j(x) τ_j(x) ≠ 0`. At `K = 0` and `Σ_j c_j(x)^2 > 0`, the raw absorption is instead
the direct continuum background plus a shifted Lorentzian with the effective discrete drive.

Proof sketch: subtract `g(x)` in the Cauchy integral. The remainder `(g u − g x)/(x + i r − u)`
is dominated by `L |x − u|^(α − 1)`, which is integrable because `α − 1 > −1`; dominated
convergence and the flat-band boundary value give `Δ_g − i π g(x)`. The rest of the
several-continua derivation is unchanged.

Not covered: mere continuity of the spectral functions (a continuous modulus such as
`1/log(1/|u − x|)` on one side makes the principal-value shift diverge, so some modulus of
continuity is needed), Dini-type moduli weaker than Hölder, complex couplings, several discrete
states, and zero resonance width.

Catalogue: AM-28 (proposed AM-28.9–AM-28.11; AM-28.8 is left for the parent assembly).
Hölder boundary and Fano profile by Claude Opus 5.5 medium. Zero-overlap limit by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

/-- `|x − u|^s` is integrable over a band containing `x` when `s > −1` (proof-only). -/
private theorem fhb_abs_rpow_intervalIntegrable (a b x s : ℝ) (hs : -1 < s)
    (hax : a ≤ x) (hxb : x ≤ b) :
    IntervalIntegrable (fun u : ℝ => |x - u| ^ s) volume a b := by
  have hR : IntervalIntegrable (fun u : ℝ => (u - x) ^ s) volume x b := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - x) hs).comp_sub_right x
    simpa using h
  have hL : IntervalIntegrable (fun u : ℝ => (x - u) ^ s) volume a x := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := x - a) (b := 0) hs).comp_sub_left x
    simpa using h
  refine IntervalIntegrable.trans (b := x) ?_ ?_
  · refine hL.congr_uIoo ?_
    intro u hu
    rw [uIoo_of_le hax] at hu
    show (x - u) ^ s = |x - u| ^ s
    rw [abs_of_pos (sub_pos.2 hu.2)]
  · refine hR.congr_uIoo ?_
    intro u hu
    rw [uIoo_of_le hxb] at hu
    show (u - x) ^ s = |x - u| ^ s
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hu.1)]

set_option maxHeartbeats 800000 in
/-- **Boundary value under a Hölder condition.** If the spectral function `g` is continuous and
`|g u − g x| ≤ L |x − u|^α` on the band for some `α > 0`, the Cauchy integral of `g` at `x + i r`
tends to `Δ_g − i π g(x)` as `r → 0⁺`. With `α = 1` this is `fano_band_boundary`. -/
theorem fano_band_boundary_holder (a b x L α : ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hg : Continuous g) (hα : 0 < α) (hL : 0 ≤ L)
    (hs : ∀ u ∈ Icc a b, |g u - g x| ≤ L * |x - u| ^ α) :
    Tendsto (fun r : ℝ => ∫ u in a..b, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u))
      (𝓝[>] 0) (𝓝 ((fanoBandShift a b x g : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I)) := by
  have hab : a ≤ b := (ha.trans hb).le
  let z (r : ℝ) : ℂ := (x : ℂ) + (r : ℂ) * I
  let D (r u : ℝ) : ℂ := z r - (u : ℂ)
  let remainder (r u : ℝ) : ℂ := ((g u - g x : ℝ) : ℂ) / D r u
  let slope (u : ℝ) : ℝ := (g u - g x) / (x - u)
  let bandMeasure : Measure ℝ := volume.restrict (Ioc a b)
  let bound (u : ℝ) : ℝ := L * |x - u| ^ (α - 1)
  have hRe (r u : ℝ) : (D r u).re = x - u := by simp [D, z]
  have hIm (r u : ℝ) : (D r u).im = r := by simp [D, z]
  have hDen (r : ℝ) (hr : 0 < r) (u : ℝ) : D r u ≠ 0 := by
    have him := hIm r u
    intro hzero
    rw [hzero, Complex.zero_im] at him
    exact hr.ne' him.symm
  have hCD (r : ℝ) : Continuous (D r) := by
    dsimp only [D]
    fun_prop
  have hCR (r : ℝ) (hr : 0 < r) : Continuous (remainder r) :=
    (Complex.continuous_ofReal.comp (hg.sub continuous_const)).div (hCD r) (hDen r hr)
  have hPoint (u : ℝ) :
      Tendsto (fun r => remainder r u) (𝓝[>] 0) (𝓝 (slope u : ℂ)) := by
    by_cases hu : u = x
    · subst u
      simp [remainder, slope]
    have hDlim : Tendsto (fun r => D r u) (𝓝[>] 0) (𝓝 ((x - u : ℝ) : ℂ)) := by
      have hC : Continuous (fun r => D r u) := by dsimp only [D, z]; fun_prop
      simpa [D, z, Complex.ofReal_sub] using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
    have hne : ((x - u : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hu))
    have hConst : Tendsto (fun _ : ℝ => ((g u - g x : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((g u - g x : ℝ) : ℂ)) := tendsto_const_nhds
    have hQuotient : Tendsto (fun r => ((g u - g x : ℝ) : ℂ) / D r u)
        (𝓝[>] 0) (𝓝 (((g u - g x : ℝ) : ℂ) / ((x - u : ℝ) : ℂ))) := hConst.div hDlim hne
    simpa only [remainder, slope, Complex.ofReal_div] using hQuotient
  have hMeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (remainder r) bandMeasure := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (hCR r hr).aestronglyMeasurable
  have hBound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂bandMeasure, ‖remainder r u‖ ≤ bound u := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc a b))]
      with u hu
    by_cases hux : u = x
    · subst u
      simp only [remainder, sub_self, Complex.ofReal_zero, zero_div, norm_zero, bound]
      exact mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) _)
    have hpos : 0 < |x - u| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hux))
    have hNorm : |x - u| ≤ ‖D r u‖ := by
      rw [← hRe r u]
      exact Complex.abs_re_le_norm _
    calc
      ‖remainder r u‖ = |g u - g x| / ‖D r u‖ := by
        simp only [remainder, norm_div, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ L * |x - u| ^ α / ‖D r u‖ :=
        div_le_div_of_nonneg_right (hs u (Ioc_subset_Icc_self hu)) (norm_nonneg _)
      _ ≤ L * |x - u| ^ α / |x - u| :=
        div_le_div_of_nonneg_left (mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) _)) hpos hNorm
      _ = bound u := by
        simp only [bound]
        rw [Real.rpow_sub_one hpos.ne', mul_div_assoc]
  have hIntegrable : Integrable bound bandMeasure := by
    have h := fhb_abs_rpow_intervalIntegrable a b x (α - 1) (by linarith) ha.le hb.le
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 h).const_mul L
  have hRlim : Tendsto (fun r => ∫ u in a..b, remainder r u) (𝓝[>] 0)
      (𝓝 ((∫ u in a..b, slope u : ℝ) : ℂ)) := by
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hMeas hBound hIntegrable (Eventually.of_forall hPoint)
    simpa only [intervalIntegral.integral_of_le hab, integral_complex_ofReal, bandMeasure]
      using h
  have hSplit (r : ℝ) (hr : 0 < r) :
      (∫ u in a..b, (g u : ℂ) / (z r - u)) =
        (∫ u in a..b, remainder r u) + fanoFlatSelfEnergy a b (g x) (z r) := by
    have hConstant : Continuous (fun u => (g x : ℂ) / D r u) :=
      continuous_const.div (hCD r) (hDen r hr)
    unfold fanoFlatSelfEnergy
    rw [← intervalIntegral.integral_add ((hCR r hr).intervalIntegrable a b)
      (hConstant.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    dsimp only [remainder, D]
    rw [← add_div, Complex.ofReal_sub, sub_add_cancel]
  have hsum := hRlim.add (fano_flat_self_energy_boundary a b (g x) x ha hb)
  have hShift :
      ((∫ u in a..b, slope u : ℝ) : ℂ) +
        ((fanoFlatShift a b (g x) x : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I) =
          (fanoBandShift a b x g : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I := by
    simp only [fanoBandShift, Complex.ofReal_add, slope]
    ring
  rw [hShift] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (hSplit r hr).symm

/-- Channel sums of the driven amplitudes collapse to Cauchy integrals of summed spectral
functions (proof-only). -/
private theorem fhb_channel_sum {n : ℕ} (a b : ℝ) (c τ f : Fin n → ℝ → ℝ)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j)) (hf : ∀ j, Continuous (f j))
    (z : ℂ) (hn : ∀ u : ℝ, z - (u : ℂ) ≠ 0) (A : ℂ) (w : Fin n → ℝ → ℂ)
    (hw : ∀ j u, w j u = ((c j u : ℂ) * A + τ j u) / (z - (u : ℂ))) :
    (∑ j, ∫ u in a..b, (f j u : ℂ) * w j u) =
      A * (∫ u in a..b, ((∑ j, f j u * c j u : ℝ) : ℂ) / (z - (u : ℂ))) +
        ∫ u in a..b, ((∑ j, f j u * τ j u : ℝ) : ℂ) / (z - (u : ℂ)) := by
  have hDen : Continuous (fun u : ℝ => z - (u : ℂ)) :=
    continuous_const.sub Complex.continuous_ofReal
  have hk (g : ℝ → ℝ) (hg : Continuous g) :
      IntervalIntegrable (fun u : ℝ => (g u : ℂ) / (z - (u : ℂ))) volume a b :=
    ((Complex.continuous_ofReal.comp hg).div hDen hn).intervalIntegrable a b
  have hstep (j : Fin n) : (∫ u in a..b, (f j u : ℂ) * w j u) =
      A * (∫ u in a..b, ((f j u * c j u : ℝ) : ℂ) / (z - (u : ℂ))) +
        ∫ u in a..b, ((f j u * τ j u : ℝ) : ℂ) / (z - (u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((hk (fun u => f j u * c j u) ((hf j).mul (hc j))).const_mul A)
      (hk (fun u => f j u * τ j u) ((hf j).mul (hτ j)))]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [hw j u]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum (fun j _ => hk (fun u => f j u * c j u) ((hf j).mul (hc j))),
    ← intervalIntegral.integral_finsetSum (fun j _ => hk (fun u => f j u * τ j u) ((hf j).mul (hτ j)))]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [Complex.ofReal_sum, Finset.sum_div]
  · refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [Complex.ofReal_sum, Finset.sum_div]

/-- The imaginary part of the boundary absorption amplitude, as a real identity
(proof-only). -/
private theorem fhb_profile_value (P κ X Γ T S : ℝ) (hΓ : 0 < Γ) (hκ : κ ≠ 0) :
    -((((P : ℂ) - (κ : ℂ) * I) ^ 2 / ((X : ℂ) + (Γ : ℂ) * I) + ((T : ℂ) - (S : ℂ) * I)).im) =
      κ ^ 2 / Γ * ((P / κ + X / Γ) ^ 2 / (1 + (X / Γ) ^ 2)) + (S - κ ^ 2 / Γ) := by
  have hnorm : X ^ 2 + Γ ^ 2 ≠ 0 := by positivity
  simp only [Complex.add_im, Complex.sub_im, Complex.div_im, Complex.normSq_apply, sq,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

/-- Boundary limit of the complex driven response at positive half-width, before taking the
imaginary part or using the on-shell overlap to normalize the line. -/
private theorem fhb_boundary_response {n : ℕ} (a b E d x L α : ℝ) (c τ : Fin n → ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (hC2 : 0 < ∑ j, c j x ^ 2) (hα : 0 < α) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |∑ j, c j u ^ 2 - ∑ j, c j x ^ 2| ≤ L * |x - u| ^ α)
    (hsct : ∀ u ∈ Icc a b, |∑ j, c j u * τ j u - ∑ j, c j x * τ j x| ≤ L * |x - u| ^ α)
    (hstt : ∀ u ∈ Icc a b, |∑ j, τ j u ^ 2 - ∑ j, τ j x ^ 2| ≤ L * |x - u| ^ α)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d)
    (hψ : ∀ r : ℝ, 0 < r → ∀ j (u : ℝ),
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) :
    let C2 := ∑ j, c j x ^ 2
    let K := ∑ j, c j x * τ j x
    let T2 := ∑ j, τ j x ^ 2
    let Δ := fanoBandShift a b x (fun u => ∑ j, c j u ^ 2)
    let Γ := Real.pi * C2
    let Δct := fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)
    let Δtt := fanoBandShift a b x (fun u => ∑ j, τ j u ^ 2)
    Tendsto (fun r => (d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u)
      (𝓝[>] 0) (𝓝 (
        (((d + Δct : ℝ) : ℂ) - ((Real.pi * K : ℝ) : ℂ) * I) ^ 2 /
          (((x - E - Δ : ℝ) : ℂ) + (Γ : ℂ) * I) + ((Δtt : ℂ) - ((Real.pi * T2 : ℝ) : ℂ) * I))) := by
  intro C2 K T2 Δ Γ Δct Δtt
  -- the summed spectral functions
  let gcc (u : ℝ) : ℝ := ∑ j, c j u ^ 2
  let gct (u : ℝ) : ℝ := ∑ j, c j u * τ j u
  let gtt (u : ℝ) : ℝ := ∑ j, τ j u ^ 2
  have hgcc : Continuous gcc := continuous_finsetSum _ (fun j _ => (hc j).pow 2)
  have hgct : Continuous gct := continuous_finsetSum _ (fun j _ => (hc j).mul (hτ j))
  have hgtt : Continuous gtt := continuous_finsetSum _ (fun j _ => (hτ j).pow 2)
  have hn (r : ℝ) (hr : 0 < r) (u : ℝ) : (x : ℂ) + (r : ℂ) * I - (u : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hr.ne' him
  have hψeq (r : ℝ) (hr : 0 < r) (j : Fin n) (u : ℝ) :
      ψ r j u = ((c j u : ℂ) * A r + τ j u) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ)) := by
    rw [eq_div_iff (hn r hr u), mul_comm]
    exact hψ r hr j u
  let G (g : ℝ → ℝ) (r : ℝ) : ℂ := ∫ u in a..b, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - (u : ℂ))
  have hsumc (r : ℝ) (hr : 0 < r) :
      (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = A r * G gcc r + G gct r := by
    rw [fhb_channel_sum a b c τ c hc hτ hc _ (hn r hr) (A r) (ψ r) (hψeq r hr)]
    simp only [G, gcc, gct, sq]
  have hsumt (r : ℝ) (hr : 0 < r) :
      (∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u) = A r * G gct r + G gtt r := by
    rw [fhb_channel_sum a b c τ τ hc hτ hτ _ (hn r hr) (A r) (ψ r) (hψeq r hr)]
    simp only [G, gct, gtt, sq, mul_comm (τ _ _) (c _ _)]
  have hGcc := fano_band_boundary_holder a b x L α gcc ha hb hgcc hα hL hscc
  have hGct := fano_band_boundary_holder a b x L α gct ha hb hgct hα hL hsct
  have hGtt := fano_band_boundary_holder a b x L α gtt ha hb hgtt hα hL hstt
  have hz : Tendsto (fun r : ℝ => (x : ℂ) + (r : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hcz : Continuous (fun r : ℝ => (x : ℂ) + (r : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h := (hcz.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  set den0 : ℂ := (x : ℂ) - E - ((Δ : ℂ) - ((Real.pi * gcc x : ℝ) : ℂ) * I) with hden0def
  set N0 : ℂ := (d : ℂ) + ((Δct : ℂ) - ((Real.pi * gct x : ℝ) : ℂ) * I) with hN0def
  set T0 : ℂ := (Δtt : ℂ) - ((Real.pi * gtt x : ℝ) : ℂ) * I with hT0def
  have hden : Tendsto (fun r : ℝ => (x : ℂ) + (r : ℂ) * I - E - G gcc r) (𝓝[>] 0)
      (𝓝 den0) := (hz.sub_const _).sub hGcc
  have hΓ : 0 < Γ := mul_pos Real.pi_pos hC2
  have hden0 : den0 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [hden0def, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub,
      Complex.zero_im] at him
    have : Γ = 0 := by simp only [Γ, C2]; linarith
    exact hΓ.ne' this
  have hN : Tendsto (fun r : ℝ => (d : ℂ) + G gct r) (𝓝[>] 0) (𝓝 N0) :=
    tendsto_const_nhds.add hGct
  have hF := ((hN.pow 2).div hden hden0).add hGtt
  have hEv : ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ),
      ((d : ℂ) + G gct r) ^ 2 / ((x : ℂ) + (r : ℂ) * I - E - G gcc r) + G gtt r =
        (d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u := by
    filter_upwards [self_mem_nhdsWithin, hden.eventually_ne hden0] with r (hr : 0 < r) hne
    have h1 := hd r hr
    rw [hsumc r hr] at h1
    rw [hsumt r hr]
    have hA : A r = ((d : ℂ) + G gct r) / ((x : ℂ) + (r : ℂ) * I - E - G gcc r) := by
      rw [eq_div_iff hne]
      linear_combination h1
    rw [hA]
    field_simp
    ring
  have hform : N0 ^ 2 / den0 + T0 =
      (((d + Δct : ℝ) : ℂ) - ((Real.pi * K : ℝ) : ℂ) * I) ^ 2 /
          (((x - E - Δ : ℝ) : ℂ) + (Γ : ℂ) * I) +
        ((Δtt : ℂ) - ((Real.pi * T2 : ℝ) : ℂ) * I) := by
    simp only [hN0def, hden0def, hT0def, Γ, gcc, gct, gtt, C2, K, T2]
    push_cast
    ring_nf
  rw [← hform]
  exact hF.congr' hEv

/-- **Fano profile with several continua under Hölder spectral functions.** For any solutions of
the driven equations at `x + i r`, the absorption tends as `r → 0⁺` to
`σ_a (q + ε)² / (1 + ε²) + σ_b`, when the three summed spectral functions satisfy a Hölder
condition of exponent `α > 0` at `x`. -/
theorem fano_several_continua_holder_profile {n : ℕ} (a b E d x L α : ℝ) (c τ : Fin n → ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (hK : ∑ j, c j x * τ j x ≠ 0) (hα : 0 < α) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |∑ j, c j u ^ 2 - ∑ j, c j x ^ 2| ≤ L * |x - u| ^ α)
    (hsct : ∀ u ∈ Icc a b, |∑ j, c j u * τ j u - ∑ j, c j x * τ j x| ≤ L * |x - u| ^ α)
    (hstt : ∀ u ∈ Icc a b, |∑ j, τ j u ^ 2 - ∑ j, τ j x ^ 2| ≤ L * |x - u| ^ α)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d)
    (hψ : ∀ r : ℝ, 0 < r → ∀ j (u : ℝ),
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) :
    let C2 := ∑ j, c j x ^ 2
    let K := ∑ j, c j x * τ j x
    let T2 := ∑ j, τ j x ^ 2
    let Δ := fanoBandShift a b x (fun u => ∑ j, c j u ^ 2)
    let Γ := Real.pi * C2
    let ε := (x - E - Δ) / Γ
    let q := (d + fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)) / (Real.pi * K)
    let σa := Real.pi * K ^ 2 / C2
    let σb := Real.pi * (T2 - K ^ 2 / C2)
    Tendsto (fun r => -(((d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u).im))
      (𝓝[>] 0) (𝓝 (σa * ((q + ε) ^ 2 / (1 + ε ^ 2)) + σb)) := by
  intro C2 K T2 Δ Γ ε q σa σb
  have hC2 : 0 < C2 := by
    rcases (Finset.sum_nonneg (fun j _ => sq_nonneg (c j x)) : (0 : ℝ) ≤ C2).lt_or_eq with
      h | h
    · exact h
    · exfalso
      apply hK
      have hz : ∀ j ∈ Finset.univ, c j x ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j x))).mp h.symm
      exact Finset.sum_eq_zero (fun j hj => by
        rw [pow_eq_zero_iff two_ne_zero |>.mp (hz j hj), zero_mul])
  have hΓ : 0 < Γ := mul_pos Real.pi_pos hC2
  have hF := fhb_boundary_response a b E d x L α c τ A ψ ha hb hc hτ hC2 hα hL hscc hsct hstt hd hψ
  let Δct := fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)
  let Δtt := fanoBandShift a b x (fun u => ∑ j, τ j u ^ 2)
  have hIm := ((Complex.continuous_im.tendsto _).comp hF).neg
  have hval : -((((((d + Δct : ℝ) : ℂ) - ((Real.pi * K : ℝ) : ℂ) * I) ^ 2) /
      (((x - E - Δ : ℝ) : ℂ) + (Γ : ℂ) * I) +
        ((Δtt : ℂ) - ((Real.pi * T2 : ℝ) : ℂ) * I)).im) =
      σa * ((q + ε) ^ 2 / (1 + ε ^ 2)) + σb := by
    have hκ : Real.pi * K ≠ 0 := mul_ne_zero Real.pi_ne_zero hK
    rw [fhb_profile_value (d + Δct) (Real.pi * K) (x - E - Δ) Γ Δtt (Real.pi * T2) hΓ hκ]
    have hσa : (Real.pi * K) ^ 2 / Γ = σa := by
      simp only [σa, Γ]
      field_simp
    rw [hσa]
    simp only [σb, q, ε, σa]
    rw [show (Real.pi * T2 - Real.pi * K ^ 2 / C2) = Real.pi * (T2 - K ^ 2 / C2) by ring]
  rw [← hval]
  exact hIm

/-- Select a continuous channel solution at each positive regulator. -/
private theorem fhb_driven_solution_family {n : ℕ} (a b E d x : ℝ) (c τ : Fin n → ℝ → ℝ)
    (hab : a ≤ b) (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j)) :
    ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ),
      ∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d ∧
        ∀ j (u : ℝ), ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u := by
  have hsolution (r : ℝ) (hr : 0 < r) := fano_several_continua_exists a b E d c τ
    hab hc hτ ((x : ℂ) + (r : ℂ) * I) (by simpa using hr)
  classical
  let A (r : ℝ) : ℂ := if hr : 0 < r then (hsolution r hr).choose else 0
  let ψ (r : ℝ) : Fin n → ℝ → ℂ :=
    if hr : 0 < r then (hsolution r hr).choose_spec.choose else 0
  have hspec (r : ℝ) (hr : 0 < r) : (∀ j, Continuous (ψ r j)) ∧
      ((x : ℂ) + (r : ℂ) * I - E) * A r - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d ∧
      ∀ j (u : ℝ), ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u := by
    simp only [A, ψ, hr, ↓reduceDIte]
    exact (hsolution r hr).choose_spec.choose_spec
  exact ⟨A, ψ, hspec⟩

/-- Existence of the driven solutions together with their several-continua Fano limit, under
the Hölder condition. -/
theorem fano_several_continua_holder_band_profile {n : ℕ} (a b E d x L α : ℝ) (c τ : Fin n → ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (hK : ∑ j, c j x * τ j x ≠ 0) (hα : 0 < α) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |∑ j, c j u ^ 2 - ∑ j, c j x ^ 2| ≤ L * |x - u| ^ α)
    (hsct : ∀ u ∈ Icc a b, |∑ j, c j u * τ j u - ∑ j, c j x * τ j x| ≤ L * |x - u| ^ α)
    (hstt : ∀ u ∈ Icc a b, |∑ j, τ j u ^ 2 - ∑ j, τ j x ^ 2| ≤ L * |x - u| ^ α) :
    let C2 := ∑ j, c j x ^ 2
    let K := ∑ j, c j x * τ j x
    let T2 := ∑ j, τ j x ^ 2
    let Δ := fanoBandShift a b x (fun u => ∑ j, c j u ^ 2)
    let Γ := Real.pi * C2
    let ε := (x - E - Δ) / Γ
    let q := (d + fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)) / (Real.pi * K)
    let σa := Real.pi * K ^ 2 / C2
    let σb := Real.pi * (T2 - K ^ 2 / C2)
    ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d ∧
        ∀ j (u : ℝ), ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u).im))
        (𝓝[>] 0) (𝓝 (σa * ((q + ε) ^ 2 / (1 + ε ^ 2)) + σb)) := by
  intro C2 K T2 Δ Γ ε q σa σb
  obtain ⟨A, ψ, hspec⟩ := fhb_driven_solution_family a b E d x c τ (ha.trans hb).le hc hτ
  refine ⟨A, ψ, hspec, ?_⟩
  exact fano_several_continua_holder_profile a b E d x L α c τ A ψ ha hb hc hτ hK hα hL hscc hsct hstt
    (fun r hr => (hspec r hr).2.1) (fun r hr => (hspec r hr).2.2)

/-- At zero on-shell coupling–drive overlap and positive resonance half-width, the driven solution
exists and its raw absorption tends to the continuum background plus the shifted Lorentzian of
the effective discrete drive `P = d + Δct`. -/
theorem fano_several_continua_zero_overlap_holder_band_profile {n : ℕ}
    (a b E d x L α : ℝ) (c τ : Fin n → ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (hC2 : 0 < ∑ j, c j x ^ 2) (hK : ∑ j, c j x * τ j x = 0)
    (hα : 0 < α) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |∑ j, c j u ^ 2 - ∑ j, c j x ^ 2| ≤ L * |x - u| ^ α)
    (hsct : ∀ u ∈ Icc a b, |∑ j, c j u * τ j u - ∑ j, c j x * τ j x| ≤ L * |x - u| ^ α)
    (hstt : ∀ u ∈ Icc a b, |∑ j, τ j u ^ 2 - ∑ j, τ j x ^ 2| ≤ L * |x - u| ^ α) :
    let Γ := Real.pi * ∑ j, c j x ^ 2
    let X := x - E - fanoBandShift a b x (fun u => ∑ j, c j u ^ 2)
    let P := d + fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)
    let T2 := ∑ j, τ j x ^ 2
    ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d ∧
        ∀ j (u : ℝ), ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u).im))
        (𝓝[>] 0) (𝓝 (Real.pi * T2 + P ^ 2 * Γ / (X ^ 2 + Γ ^ 2))) := by
  intro Γ X P T2
  obtain ⟨A, ψ, hspec⟩ := fhb_driven_solution_family a b E d x c τ (ha.trans hb).le hc hτ
  refine ⟨A, ψ, hspec, ?_⟩
  have hF := fhb_boundary_response a b E d x L α c τ A ψ ha hb hc hτ hC2 hα hL hscc hsct hstt
    (fun r hr => (hspec r hr).2.1) (fun r hr => (hspec r hr).2.2)
  let Δtt := fanoBandShift a b x (fun u => ∑ j, τ j u ^ 2)
  have hFzero : Tendsto (fun r => (d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u)
      (𝓝[>] 0) (𝓝 ((P : ℂ) ^ 2 / ((X : ℂ) + (Γ : ℂ) * I) +
        ((Δtt : ℂ) - ((Real.pi * T2 : ℝ) : ℂ) * I))) := by
    simpa only [P, X, Γ, T2, Δtt, hK, mul_zero, Complex.ofReal_zero, zero_mul, sub_zero] using hF
  have hvalue : -(((P : ℂ) ^ 2 / ((X : ℂ) + (Γ : ℂ) * I) +
      ((Δtt : ℂ) - ((Real.pi * T2 : ℝ) : ℂ) * I)).im) =
      Real.pi * T2 + P ^ 2 * Γ / (X ^ 2 + Γ ^ 2) := by
    simp only [Complex.add_im, Complex.sub_im, Complex.div_im, Complex.normSq_apply, sq,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero,
      zero_div, zero_sub, neg_div, neg_add_rev, neg_neg] <;> ring
  rw [← hvalue]
  exact ((Complex.continuous_im.tendsto _).comp hFzero).neg

end Coelestis.AMOPhysics
