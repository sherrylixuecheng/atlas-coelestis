import Coelestis.RateTheory.SmoluchowskiRate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Debye factor in the Smoluchowski diffusion-limited rate

Theory: a reactant diffuses with coefficient `D` around a perfectly absorbing sphere of radius `R`
while it feels a spherically symmetric interaction potential `U(r)` (in units where `β = 1/k_BT`
multiplies it). The Smoluchowski flux is `J = −D e^{−βU} ∇(e^{βU} c)`, so in a radial steady state
the total inward flux `4π r² D e^{−βU(r)} (e^{βU} c)′(r)` is independent of `r`:
`(r² D e^{−βU} (e^{βU} c)′)′ = 0` on `r > R`. With `c(R) = 0`, `c(r) → c∞` and `U(r) → 0` at
infinity, the unique solution is

  `c(r) = c∞ e^{−βU(r)} (1 − I(r)/I(R))`,  `I(r) = ∫_r^∞ e^{βU(s)}/s² ds`,

and the inward flux through every sphere `r > R` is `k c∞` with the Debye rate constant
`k = 4πD / ∫_R^∞ e^{βU(r)}/r² dr`. For `U = 0` the integral is `1/R` and `k = 4πDR`, the Smoluchowski rate.

Setting and assumptions (explicit hypotheses below):
* `D > 0`, `R > 0`; `β` is any real number and `U : ℝ → ℝ` is the radial potential.
* `hU`: `U` is continuous on `[R, ∞)`; `hUinf`: `U(r) → 0` as `r → ∞` (the bulk is
  interaction-free, so `c∞` is the bulk concentration).
* `hInt`: `e^{βU(r)}/r²` is integrable on `(R, ∞)`. This is a hypothesis, not derived from a decay
  rate of `U`.
* The profile `c` enters only through the Boltzmann-transformed variable `y = e^{βU} c`:
  `hDiff`: `y` is differentiable on `(R, ∞)`; `hRadial`: `r ↦ r² D e^{−βU(r)} y′(r)` has derivative
  `0` there. No differentiability of `U` or of `c` itself is assumed.
* `hCont`: `c` is right-continuous at `R` with `hAbsorb`: `c(R) = 0`; `hBulk`: `c(r) → c∞`.

Version: steady state, single perfectly absorbing sphere, radial ordinary differential equation in
the Boltzmann-transformed (flux) form. The steady profile is both constructed explicitly
(`debyeProfile`, shown to satisfy the equation and the boundary conditions) and shown to be the
only solution. When `U` and `c` are differentiable the flux is the usual
`4π r² D (c′ + β U′ c)` (`debyeInwardFlux_eq_drift`).

Proof sketch: the hypothesis makes `K = r² D e^{−βU} y′` constant, so `y′ = (K/D) e^{βU}/r²`;
the tail integral `I` has derivative `−e^{βU}/r²` (fundamental theorem of calculus on `(R, r)`),
so `y + (K/D) I` is a constant `A`. The tail `I(r) → 0` at infinity gives `A = c∞`, and continuity
of `I` and `y` at `R` with `y(R) = 0` gives `K/D = c∞/I(R)`; `I(R) > 0` because the integrand is
positive on a set of infinite measure. The flux is `4πK`.

Not covered: the three-dimensional reduction to radial form; existence of the improper integral
for a specific potential (for example the screened or bare Coulomb potential, where the closed form
`k = 4πD R_c / (e^{R_c/R} − 1)` with Onsager length `R_c` is not derived here); partially absorbing
boundaries; transient rates; hydrodynamic interactions; molar units. Source to be checked: the
customary attribution is to Debye's paper on reaction rates in ionic solutions.

Catalogue id: RT-16 (generalizes the Smoluchowski rate). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Filter Topology MeasureTheory

/-- Boltzmann-weighted radial integrand `e^{βU(r)}/r²`. -/
noncomputable def debyeWeight (β : ℝ) (U : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (β * U r) / r ^ 2

/-- Tail integral `I(r) = ∫_r^∞ e^{βU(s)}/s² ds` (a Bochner set integral over `(r, ∞)`). -/
noncomputable def debyeTail (β : ℝ) (U : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Set.Ioi r, debyeWeight β U s

/-- Debye–Smoluchowski rate constant `k = 4πD / ∫_R^∞ e^{βU(r)}/r² dr`. -/
noncomputable def debyeRate (D β : ℝ) (U : ℝ → ℝ) (R : ℝ) : ℝ :=
  4 * Real.pi * D / debyeTail β U R

/-- Steady profile `c(r) = c∞ e^{−βU(r)} (1 − I(r)/I(R))` around an absorbing sphere of radius `R`. -/
noncomputable def debyeProfile (cInf β : ℝ) (U : ℝ → ℝ) (R r : ℝ) : ℝ :=
  cInf * Real.exp (-(β * U r)) * (1 - debyeTail β U r / debyeTail β U R)

/-- Total inward Smoluchowski flux `4π r² D e^{−βU(r)} (e^{βU} c)′(r)` through the sphere of
radius `r`. -/
noncomputable def debyeInwardFlux (D β : ℝ) (U c : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * (r ^ 2 * D * Real.exp (-(β * U r)) *
    deriv (fun s => Real.exp (β * U s) * c s) r)

private theorem exp_neg_mul_exp (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add]
  simp

private theorem weight_pos (β : ℝ) (U : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    0 < debyeWeight β U r :=
  div_pos (Real.exp_pos _) (pow_pos hr 2)

private theorem weight_nonneg (β : ℝ) (U : ℝ → ℝ) (r : ℝ) : 0 ≤ debyeWeight β U r :=
  div_nonneg (Real.exp_pos _).le (sq_nonneg r)

private theorem weight_intervalIntegrable {β : ℝ} {U : ℝ → ℝ} {R : ℝ}
    (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) {r : ℝ} (hr : R ≤ r) :
    IntervalIntegrable (debyeWeight β U) volume R r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).2 (hInt.mono_set Set.Ioc_subset_Ioi_self)

private theorem weight_continuousAt {β : ℝ} {U : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) {r : ℝ} (hr : R < r) :
    ContinuousAt (debyeWeight β U) r := by
  have hUr : ContinuousAt U r := hU.continuousAt (Ici_mem_nhds hr)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 (hR.trans hr).ne'
  show ContinuousAt (fun x => Real.exp (β * U x) / x ^ 2) r
  exact ((continuousAt_const.mul hUr).rexp).div₀ ((continuous_pow 2).continuousAt) hr2

/-- `I(r) = I(R) − ∫_R^r e^{βU}/s²` for `r ≥ R`. -/
private theorem tail_eq {β : ℝ} {U : ℝ → ℝ} {R : ℝ}
    (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) {r : ℝ} (hr : R ≤ r) :
    debyeTail β U r = debyeTail β U R - ∫ s in R..r, debyeWeight β U s := by
  have h := intervalIntegral.integral_Ioi_sub_Ioi hInt hr
  unfold debyeTail
  linarith

/-- A function with zero derivative on `(R, ∞)` is constant there. -/
private theorem const_of_hasDerivAt_zero (f : ℝ → ℝ) (R : ℝ)
    (hf : ∀ r ∈ Set.Ioi R, HasDerivAt f 0 r) {x y : ℝ} (hx : x ∈ Set.Ioi R)
    (hy : y ∈ Set.Ioi R) : f x = f y := by
  refine isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi ?_ ?_ hx hy
  · intro r hr
    exact (hf r hr).differentiableAt.differentiableWithinAt
  · intro r hr
    exact (hf r hr).deriv

/-- The tail integral is positive. -/
theorem debyeTail_pos (β : ℝ) (U : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) : 0 < debyeTail β U R := by
  unfold debyeTail
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun r => weight_nonneg β U r)) hInt).2 ?_
  have hsub : Set.Ioi R ⊆ Function.support (debyeWeight β U) ∩ Set.Ioi R := by
    intro r hr
    exact ⟨(weight_pos β U (hR.trans hr)).ne', hr⟩
  have hle : volume (Set.Ioi R) ≤ volume (Function.support (debyeWeight β U) ∩ Set.Ioi R) :=
    measure_mono hsub
  rw [Real.volume_Ioi] at hle
  exact lt_of_lt_of_le ENNReal.zero_lt_top hle

/-- The tail integral has derivative `−e^{βU(r)}/r²` at every `r > R`. -/
theorem debyeTail_hasDerivAt (β : ℝ) (U : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) :
    ∀ r ∈ Set.Ioi R, HasDerivAt (debyeTail β U) (-debyeWeight β U r) r := by
  intro r hr
  have hr' : R < r := hr
  have hcont : ContinuousOn (debyeWeight β U) (Set.Ioi R) :=
    fun s hs => (weight_continuousAt hR hU hs).continuousWithinAt
  have hmeas : StronglyMeasurableAtFilter (debyeWeight β U) (𝓝 r) volume :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioi r hr
  have hprim : HasDerivAt (fun u => ∫ s in R..u, debyeWeight β U s) (debyeWeight β U r) r :=
    intervalIntegral.integral_hasDerivAt_right (weight_intervalIntegrable hInt hr'.le) hmeas
      (weight_continuousAt hR hU hr')
  apply (hprim.const_sub (debyeTail β U R)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr'] with s hs
  exact tail_eq hInt (le_of_lt hs)

/-- The tail integral is right-continuous at `R`. -/
theorem debyeTail_continuousWithinAt (β : ℝ) (U : ℝ → ℝ) {R : ℝ}
    (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) :
    ContinuousWithinAt (debyeTail β U) (Set.Ici R) R := by
  have hR1 : R < R + 1 := lt_add_one R
  have hprim : ContinuousWithinAt (fun u => ∫ s in R..u, debyeWeight β U s)
      (Set.Icc R (R + 1)) R := by
    apply intervalIntegral.continuousWithinAt_primitive (measure_singleton R)
    rw [min_self, max_eq_right hR1.le]
    exact weight_intervalIntegrable hInt hR1.le
  have h : ContinuousWithinAt (debyeTail β U) (Set.Icc R (R + 1)) R := by
    have hc : ContinuousWithinAt (fun _ : ℝ => debyeTail β U R) (Set.Icc R (R + 1)) R :=
      continuousWithinAt_const
    refine (hc.sub hprim).congr ?_ ?_
    · intro s hs
      exact tail_eq hInt hs.1
    · simp
  exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hR1)

/-- The tail integral tends to `0` at infinity. -/
theorem debyeTail_tendsto_zero (β : ℝ) (U : ℝ → ℝ) {R : ℝ}
    (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) :
    Tendsto (debyeTail β U) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi R hInt tendsto_id
  have h2 : Tendsto (fun i => debyeTail β U R - ∫ s in R..i, debyeWeight β U s) atTop
      (𝓝 (debyeTail β U R - debyeTail β U R)) :=
    tendsto_const_nhds.sub h
  rw [sub_self] at h2
  apply h2.congr'
  filter_upwards [eventually_ge_atTop R] with r hr
  exact (tail_eq hInt hr).symm

/-- `e^{βU} · c` for the Debye profile is `c∞ (1 − I(r)/I(R))`. -/
private theorem boltzmann_profile (cInf β : ℝ) (U : ℝ → ℝ) (R s : ℝ) :
    Real.exp (β * U s) * debyeProfile cInf β U R s =
      cInf * (1 - debyeTail β U s / debyeTail β U R) := by
  unfold debyeProfile
  linear_combination (cInf * (1 - debyeTail β U s / debyeTail β U R)) *
    exp_neg_mul_exp (β * U s)

/-- **Existence (equation).** The Debye profile has a differentiable Boltzmann transform on
`(R, ∞)` and constant radial flux `r² D e^{−βU} (e^{βU} c)′ = D c∞ / I(R)` there. -/
theorem debyeProfile_radial (D cInf β : ℝ) (U : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R)) :
    DifferentiableOn ℝ (fun s => Real.exp (β * U s) * debyeProfile cInf β U R s) (Set.Ioi R) ∧
      ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * D * Real.exp (-(β * U s)) *
        deriv (fun t => Real.exp (β * U t) * debyeProfile cInf β U R t) s) 0 r := by
  have hd : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => cInf * (1 - debyeTail β U s / debyeTail β U R))
      (cInf * debyeWeight β U r / debyeTail β U R) r := by
    intro r hr
    have h := (((debyeTail_hasDerivAt β U hR hU hInt r hr).div_const
      (debyeTail β U R)).const_sub 1).const_mul cInf
    convert h using 1
    ring
  simp only [boltzmann_profile]
  refine ⟨fun r hr => (hd r hr).differentiableAt.differentiableWithinAt, ?_⟩
  intro r hr
  apply (hasDerivAt_const r (D * cInf / debyeTail β U R)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with s hs
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 (hR.trans hs).ne'
  rw [(hd s hs).deriv]
  calc s ^ 2 * D * Real.exp (-(β * U s)) * (cInf * debyeWeight β U s / debyeTail β U R)
      = D * cInf / debyeTail β U R * (Real.exp (-(β * U s)) * Real.exp (β * U s)) *
          (s ^ 2 / s ^ 2) := by
        unfold debyeWeight
        ring
    _ = D * cInf / debyeTail β U R := by
        rw [exp_neg_mul_exp, div_self hs2]
        ring

/-- **Existence (boundary conditions).** The Debye profile is right-continuous at `R`, vanishes
there and tends to `c∞` at infinity. -/
theorem debyeProfile_boundary (cInf β : ℝ) (U : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R))
    (hUinf : Tendsto U atTop (𝓝 0)) :
    ContinuousWithinAt (debyeProfile cInf β U R) (Set.Ici R) R ∧
      debyeProfile cInf β U R R = 0 ∧
      Tendsto (debyeProfile cInf β U R) atTop (𝓝 cInf) := by
  have hI := (debyeTail_pos β U hR hInt).ne'
  refine ⟨?_, ?_, ?_⟩
  · have hUR : ContinuousWithinAt U (Set.Ici R) R := hU R (Set.mem_Ici.mpr le_rfl)
    have hT := debyeTail_continuousWithinAt β U hInt
    show ContinuousWithinAt (fun x => cInf * Real.exp (-(β * U x)) *
      (1 - debyeTail β U x / debyeTail β U R)) (Set.Ici R) R
    exact (continuousWithinAt_const.mul ((continuousWithinAt_const.mul hUR).neg.rexp)).mul
      (continuousWithinAt_const.sub (hT.div_const _))
  · rw [debyeProfile, div_self hI, sub_self, mul_zero]
  · have he : Tendsto (fun r => Real.exp (-(β * U r))) atTop (𝓝 1) := by
      have h := ((hUinf.const_mul β).neg).rexp
      rwa [mul_zero, neg_zero, Real.exp_zero] at h
    have hq : Tendsto (fun r => 1 - debyeTail β U r / debyeTail β U R) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((debyeTail_tendsto_zero β U hInt).div_const (debyeTail β U R))
      rwa [zero_div, sub_zero] at h
    have h := ((tendsto_const_nhds (x := cInf)).mul he).mul hq
    rw [mul_one, mul_one] at h
    exact h

/-- Core of the uniqueness argument: the constant flux and the Boltzmann transform of a solution. -/
private theorem debye_core (D cInf β : ℝ) (U c : ℝ → ℝ) {R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R))
    (hUinf : Tendsto U atTop (𝓝 0))
    (hDiff : DifferentiableOn ℝ (fun s => Real.exp (β * U s) * c s) (Set.Ioi R))
    (hRadial : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * D * Real.exp (-(β * U s)) *
      deriv (fun t => Real.exp (β * U t) * c t) s) 0 r)
    (hCont : ContinuousWithinAt c (Set.Ici R) R) (hAbsorb : c R = 0)
    (hBulk : Tendsto c atTop (𝓝 cInf)) :
    (∀ r ∈ Set.Ioi R, r ^ 2 * D * Real.exp (-(β * U r)) *
      deriv (fun t => Real.exp (β * U t) * c t) r = D * cInf / debyeTail β U R) ∧
    (∀ r ∈ Set.Ioi R,
      Real.exp (β * U r) * c r = cInf * (1 - debyeTail β U r / debyeTail β U R)) := by
  set y : ℝ → ℝ := fun s => Real.exp (β * U s) * c s
  have hIR := debyeTail_pos β U hR hInt
  have hp : R + 1 ∈ Set.Ioi R := Set.mem_Ioi.mpr (lt_add_one R)
  -- Step 1: the flux `r² D e^{−βU} y′` is a constant `K` on `(R, ∞)`.
  set K := (R + 1) ^ 2 * D * Real.exp (-(β * U (R + 1))) * deriv y (R + 1)
  have hKr : ∀ r ∈ Set.Ioi R, r ^ 2 * D * Real.exp (-(β * U r)) * deriv y r = K :=
    fun r hr => const_of_hasDerivAt_zero _ R hRadial hr hp
  -- Step 2: `y′ = (K/D) e^{βU}/r²`.
  have hyd : ∀ r ∈ Set.Ioi R, HasDerivAt y (K / D * debyeWeight β U r) r := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    have hdiff : HasDerivAt y (deriv y r) r :=
      ((hDiff r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
    convert hdiff using 1
    rw [← hKr r hr]
    unfold debyeWeight
    calc r ^ 2 * D * Real.exp (-(β * U r)) * deriv y r / D * (Real.exp (β * U r) / r ^ 2)
        = deriv y r * (Real.exp (-(β * U r)) * Real.exp (β * U r)) * (D / D) *
            (r ^ 2 / r ^ 2) := by ring
      _ = deriv y r := by
          rw [exp_neg_mul_exp, div_self hD.ne', div_self (pow_ne_zero 2 hr0.ne')]
          ring
  -- Step 3: `y + (K/D) I` is a constant `A` on `(R, ∞)`.
  have hg : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => y s + K / D * debyeTail β U s) 0 r := by
    intro r hr
    have h := (hyd r hr).fun_add ((debyeTail_hasDerivAt β U hR hU hInt r hr).const_mul (K / D))
    convert h using 1
    ring
  set A := y (R + 1) + K / D * debyeTail β U (R + 1) with hA
  have hyA : ∀ r ∈ Set.Ioi R, y r = A - K / D * debyeTail β U r := by
    intro r hr
    have h := const_of_hasDerivAt_zero _ R hg hr hp
    linarith
  -- Step 4: the limit at infinity gives `A = c∞`.
  have hyInf : Tendsto y atTop (𝓝 cInf) := by
    have he : Tendsto (fun r => Real.exp (β * U r)) atTop (𝓝 1) := by
      have h := (hUinf.const_mul β).rexp
      rwa [mul_zero, Real.exp_zero] at h
    have h := he.mul hBulk
    rwa [one_mul] at h
  have hAval : A = cInf := by
    have hlim : Tendsto (fun r => A - K / D * debyeTail β U r) atTop (𝓝 (A - K / D * 0)) :=
      tendsto_const_nhds.sub ((debyeTail_tendsto_zero β U hInt).const_mul (K / D))
    rw [mul_zero, sub_zero] at hlim
    have hev : (fun r => A - K / D * debyeTail β U r) =ᶠ[atTop] y := by
      filter_upwards [eventually_gt_atTop R] with r hr
      exact (hyA r hr).symm
    exact tendsto_nhds_unique (hlim.congr' hev) hyInf
  -- Step 5: continuity at `R` with `y(R) = 0` gives `K/D = c∞ / I(R)`.
  have hKval : K / D = cInf / debyeTail β U R := by
    have hyR : Tendsto y (𝓝[>] R) (𝓝 0) := by
      have hUR : ContinuousWithinAt U (Set.Ici R) R := hU R (Set.mem_Ici.mpr le_rfl)
      have h1 : ContinuousWithinAt (fun s => Real.exp (β * U s) * c s) (Set.Ici R) R :=
        ((continuousWithinAt_const.mul hUR).rexp).mul hCont
      have h2 : Tendsto (fun s => Real.exp (β * U s) * c s) (𝓝[>] R)
          (𝓝 (Real.exp (β * U R) * c R)) := (h1.mono Set.Ioi_subset_Ici_self).tendsto
      rw [hAbsorb, mul_zero] at h2
      exact h2
    have hTR : Tendsto (fun r => A - K / D * debyeTail β U r) (𝓝[>] R)
        (𝓝 (A - K / D * debyeTail β U R)) := by
      have hT := ((debyeTail_continuousWithinAt β U hInt).mono Set.Ioi_subset_Ici_self).tendsto
      exact tendsto_const_nhds.sub (hT.const_mul (K / D))
    have hev : (fun r => A - K / D * debyeTail β U r) =ᶠ[𝓝[>] R] y := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hyA r hr).symm
    have h0 : A - K / D * debyeTail β U R = 0 := tendsto_nhds_unique (hTR.congr' hev) hyR
    rw [hAval] at h0
    rw [eq_div_iff hIR.ne']
    linarith
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [hKr r hr]
    rw [div_eq_div_iff hD.ne' hIR.ne'] at hKval
    rw [eq_div_iff hIR.ne']
    linear_combination hKval
  · show y r = _
    rw [hyA r hr, hAval, hKval]
    ring

/-- **Uniqueness.** Every solution of the absorbing-sphere problem with potential `U` is the Debye
profile on `[R, ∞)`. -/
theorem debye_unique (D cInf β : ℝ) (U c : ℝ → ℝ) {R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R))
    (hUinf : Tendsto U atTop (𝓝 0))
    (hDiff : DifferentiableOn ℝ (fun s => Real.exp (β * U s) * c s) (Set.Ioi R))
    (hRadial : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * D * Real.exp (-(β * U s)) *
      deriv (fun t => Real.exp (β * U t) * c t) s) 0 r)
    (hCont : ContinuousWithinAt c (Set.Ici R) R) (hAbsorb : c R = 0)
    (hBulk : Tendsto c atTop (𝓝 cInf)) :
    ∀ r ∈ Set.Ici R, c r = debyeProfile cInf β U R r := by
  have hcore := (debye_core D cInf β U c hD hR hU hInt hUinf hDiff hRadial hCont hAbsorb
    hBulk).2
  have hI := (debyeTail_pos β U hR hInt).ne'
  intro r hr
  rcases (Set.mem_Ici.mp hr).eq_or_lt with heq | hlt
  · subst heq
    rw [hAbsorb, debyeProfile, div_self hI, sub_self, mul_zero]
  · have h := hcore r hlt
    rw [debyeProfile]
    calc c r = (Real.exp (-(β * U r)) * Real.exp (β * U r)) * c r := by
          rw [exp_neg_mul_exp, one_mul]
      _ = Real.exp (-(β * U r)) * (Real.exp (β * U r) * c r) := by ring
      _ = _ := by
          rw [h]
          ring

/-- **Debye–Smoluchowski rate.** For every solution of the absorbing-sphere problem with
potential `U` the inward flux through each sphere `r > R` is `k c∞` with
`k = 4πD / ∫_R^∞ e^{βU(r)}/r² dr`. -/
theorem debye_flux (D cInf β : ℝ) (U c : ℝ → ℝ) {R : ℝ} (hD : 0 < D) (hR : 0 < R)
    (hU : ContinuousOn U (Set.Ici R)) (hInt : IntegrableOn (debyeWeight β U) (Set.Ioi R))
    (hUinf : Tendsto U atTop (𝓝 0))
    (hDiff : DifferentiableOn ℝ (fun s => Real.exp (β * U s) * c s) (Set.Ioi R))
    (hRadial : ∀ r ∈ Set.Ioi R, HasDerivAt (fun s => s ^ 2 * D * Real.exp (-(β * U s)) *
      deriv (fun t => Real.exp (β * U t) * c t) s) 0 r)
    (hCont : ContinuousWithinAt c (Set.Ici R) R) (hAbsorb : c R = 0)
    (hBulk : Tendsto c atTop (𝓝 cInf)) :
    ∀ r ∈ Set.Ioi R, debyeInwardFlux D β U c r = debyeRate D β U R * cInf := by
  intro r hr
  rw [debyeInwardFlux, (debye_core D cInf β U c hD hR hU hInt hUinf hDiff hRadial hCont hAbsorb
    hBulk).1 r hr, debyeRate]
  ring

/-- When `U` and `c` are differentiable, the flux is the drift–diffusion form
`4π r² D (c′ + β U′ c)`. -/
theorem debyeInwardFlux_eq_drift (D β : ℝ) (U c : ℝ → ℝ) (r : ℝ)
    (hUd : DifferentiableAt ℝ U r) (hcd : DifferentiableAt ℝ c r) :
    debyeInwardFlux D β U c r =
      4 * Real.pi * r ^ 2 * D * (deriv c r + β * deriv U r * c r) := by
  have h : HasDerivAt (fun s => Real.exp (β * U s) * c s)
      (Real.exp (β * U r) * (β * deriv U r) * c r + Real.exp (β * U r) * deriv c r) r :=
    ((hUd.hasDerivAt.const_mul β).exp).fun_mul hcd.hasDerivAt
  rw [debyeInwardFlux, h.deriv]
  linear_combination (4 * Real.pi * r ^ 2 * D * (β * deriv U r * c r + deriv c r)) *
    exp_neg_mul_exp (β * U r)

/-- `t ↦ −1/t` has derivative `e^{β·0}/t² = 1/t²` off the origin. -/
private theorem neg_inv_hasDerivAt (β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => -1 * t⁻¹) (debyeWeight β (fun _ => 0) x) x := by
  convert (hasDerivAt_inv hx).const_mul (-1) using 1
  simp [debyeWeight]

private theorem neg_inv_tendsto : Tendsto (fun t : ℝ => -1 * t⁻¹) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.const_mul (-1 : ℝ)
  rwa [mul_zero] at h

/-- With no interaction the integrand `1/r²` is integrable on `(R, ∞)` for `R > 0`. -/
theorem integrableOn_debyeWeight_zero (β : ℝ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (debyeWeight β (fun _ => 0)) (Set.Ioi R) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ hx => neg_inv_hasDerivAt β (hR.trans_le hx).ne')
    (fun x _ => weight_nonneg β _ x) neg_inv_tendsto

/-- With no interaction the tail integral is `∫_r^∞ ds/s² = 1/r`. -/
theorem debyeTail_zero_potential (β : ℝ) {r : ℝ} (hr : 0 < r) :
    debyeTail β (fun _ => 0) r = 1 / r := by
  unfold debyeTail
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x hx => neg_inv_hasDerivAt β (hr.trans_le hx).ne')
    (integrableOn_debyeWeight_zero β hr) neg_inv_tendsto]
  ring

/-- **Smoluchowski limit (rate).** For `U = 0` the Debye rate is `4πDR`. -/
theorem debyeRate_zero_potential (D β : ℝ) {R : ℝ} (hR : 0 < R) :
    debyeRate D β (fun _ => 0) R = smoluchowskiRate D R := by
  rw [debyeRate, debyeTail_zero_potential β hR, smoluchowskiRate, div_div_eq_mul_div, div_one]

/-- **Smoluchowski limit (profile).** For `U = 0` the Debye profile is `c∞ (1 − R/r)`. -/
theorem debyeProfile_zero_potential (cInf β : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    debyeProfile cInf β (fun _ => 0) R r = smoluchowskiProfile cInf R r := by
  rw [debyeProfile, debyeTail_zero_potential β hr, debyeTail_zero_potential β hR,
    smoluchowskiProfile, div_div_eq_mul_div, div_one, one_div_mul_eq_div, mul_zero, neg_zero,
    Real.exp_zero, mul_one]

/-- **Smoluchowski limit (flux).** For `U = 0` the flux is `4π r² D c′(r)`. -/
theorem debyeInwardFlux_zero_potential (D β : ℝ) (c : ℝ → ℝ) (r : ℝ) :
    debyeInwardFlux D β (fun _ => 0) c r = radialInwardFlux D c r := by
  simp only [debyeInwardFlux, radialInwardFlux, mul_zero, neg_zero, Real.exp_zero, one_mul,
    mul_one]
  ring

end Coelestis.RateTheory
