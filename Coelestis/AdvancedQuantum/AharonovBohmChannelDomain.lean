import Coelestis.AdvancedQuantum.AharonovBohmPlanarAmplitude
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# QA-11 · Aharonov–Bohm channels at the puncture: limit point / limit circle and the form domain

At normalized flux `α` the angular channel `m` carries the radial operator
`τ_ν f = −f'' − f'/r + ν² f/r²` on `L²((0, ∞), r dr)` with order `ν = |m − α|`; the eigenvalue
equation `τ_ν f = k² f` is `abRadialKinetic ν f = k² r² f`, the equation of rounds 4–8. Those
rounds selected the regular solution `J_ν(k·)` by boundedness on `(0, 1]`. This module derives that
boundary condition from the operator theory of the channel and settles which channels need one.
Setting: non-integer order `ν > 0` (every channel at non-integer flux), `k > 0`.

* **Solution space (helper `abChannel_basis`).** `J_{−ν}(k·)` also solves the channel equation;
  near `0⁺`, `|J_ν(kr)| ≤ C r^ν` and `c r^{−ν} ≤ |J_{−ν}(kr)| ≤ C' r^{−ν}` with `c > 0`
  (`J_μ(kr) = (kr/2)^μ Re G(r)` with `G` entire and `G(0) = 1/Γ(μ+1) ≠ 0`); and every solution
  is `a J_ν + b J_{−ν}`. The last step uses the round-4 asymptotic amplitudes: two independent
  solutions have independent amplitude vectors, so any solution minus the matching combination has
  zero amplitudes and vanishes.
* **`ab_channel_limit_point_circle` (limit point / limit circle at 0).** The irregular solution `J_{−ν}` lies in
  `L²((0, 1], r dr)` exactly when `ν < 1`; every solution does exactly when `ν < 1` (limit
  circle); for `ν ≥ 1` the square-integrable solutions near `0` are exactly the multiples of `J_ν`
  (limit point).
* **`ab_channel_regular_form_domain` (form domain).** A solution is a multiple of `J_ν` if and only if it is bounded on
  `(0, 1]`, if and only if it tends to `0` at `0⁺`, if and only if `∫₀¹ f²/r dr < ∞` (the channel
  form of `A_α ψ ∈ L²`), if and only if the energy form `∫₀¹ (r f'² + ν² f²/r) dr` is finite. So the
  regular boundary condition of rounds 4–8 is the Friedrichs (form-domain) condition.
* **QA-11.8 (limit-circle channels).** At non-integer flux exactly the two channels
  `m = ⌊α⌋, ⌊α⌋ + 1` (`|m − α| < 1`) are limit circle at `0`.
* **`ab_channel_form_symmetric` (symmetry and positivity).** For `C²` functions vanishing at the ends of
  `[a, b] ⊂ (0, ∞)` (so for compactly supported ones), `⟨τ_ν u, v⟩ = ⟨u, τ_ν v⟩` in `L²(r dr)`
  and `⟨τ_ν u, u⟩ = ∫ (r u'² + ν² u²/r) dr ≥ 0`.

Source: D. Fermi, *The Aharonov–Bohm Hamiltonian: self-adjointness, spectral and scattering
properties*, arXiv:2407.15115, §3.1 (radial operators `h_{α,ℓ}` on `C_c^∞(ℝ₊)`, deficiency indices
`(0,0)` for `|ℓ + α| ≥ 1` and `(1,1)` for `ℓ ∈ {0, −1}`) and §3.3, Prop. 3.8 and Remark 3.9 (Friedrichs
form domain `{ψ ∈ H¹ : A_α ψ ∈ L²}`, boundary condition `⟨|ψ|²⟩(r) → 0`); flux sign opposite to ours.

Not covered: the passage from limit point/limit circle to deficiency indices and essential
self-adjointness (Weyl's alternative and the `L²` operator theory are not formalized; the endpoint
`∞`, which is limit point, is not treated); the self-adjoint extensions themselves; integer orders
(`ν = 0` at integer flux, where the second solution is logarithmic, and integer `ν ≥ 1`); complex
spectral parameters (the deficiency equation at `±i` uses modified Bessel functions).

Catalogue id: QA-11.8 (proposed); the other results are unnumbered. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set MeasureTheory Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-! ### Linear algebra of the asymptotic amplitudes -/

/-- The amplitudes of a conjugated solution converge. -/
theorem abAmp_tendsto {k c : ℝ} (hk : 0 < k) {g g1 : ℝ → ℝ}
    (hS : ∀ r, 0 < r → HasDerivAt g (g1 r) r ∧
      HasDerivAt g1 ((c * r⁻¹ ^ 2 - k ^ 2) * g r) r) :
    ∃ A B : ℝ,
      Tendsto (fun x => g x * Real.cos (k * x) - g1 x * Real.sin (k * x) / k) atTop (𝓝 A) ∧
      Tendsto (fun x => g x * Real.sin (k * x) + g1 x * Real.cos (k * x) / k) atTop (𝓝 B) := by
  obtain ⟨A, B, K, h⟩ := abAmp_limits hk hS one_pos
  exact ⟨A, B, abTendsto_of_bound (fun x hx => (h x hx).1),
    abTendsto_of_bound (fun x hx => (h x hx).2)⟩

/-- A combination of three conjugated solutions whose amplitudes cancel is zero. -/
theorem abAmp_comb_zero {k c : ℝ} (hk : 0 < k) {g₀ g₁ g₂ h₀ h₁ h₂ : ℝ → ℝ}
    (hS₀ : ∀ r, 0 < r → HasDerivAt g₀ (h₀ r) r ∧
      HasDerivAt h₀ ((c * r⁻¹ ^ 2 - k ^ 2) * g₀ r) r)
    (hS₁ : ∀ r, 0 < r → HasDerivAt g₁ (h₁ r) r ∧
      HasDerivAt h₁ ((c * r⁻¹ ^ 2 - k ^ 2) * g₁ r) r)
    (hS₂ : ∀ r, 0 < r → HasDerivAt g₂ (h₂ r) r ∧
      HasDerivAt h₂ ((c * r⁻¹ ^ 2 - k ^ 2) * g₂ r) r)
    {A₀ B₀ A₁ B₁ A₂ B₂ : ℝ}
    (ta₀ : Tendsto (fun x => g₀ x * Real.cos (k * x) - h₀ x * Real.sin (k * x) / k) atTop (𝓝 A₀))
    (tb₀ : Tendsto (fun x => g₀ x * Real.sin (k * x) + h₀ x * Real.cos (k * x) / k) atTop (𝓝 B₀))
    (ta₁ : Tendsto (fun x => g₁ x * Real.cos (k * x) - h₁ x * Real.sin (k * x) / k) atTop (𝓝 A₁))
    (tb₁ : Tendsto (fun x => g₁ x * Real.sin (k * x) + h₁ x * Real.cos (k * x) / k) atTop (𝓝 B₁))
    (ta₂ : Tendsto (fun x => g₂ x * Real.cos (k * x) - h₂ x * Real.sin (k * x) / k) atTop (𝓝 A₂))
    (tb₂ : Tendsto (fun x => g₂ x * Real.sin (k * x) + h₂ x * Real.cos (k * x) / k) atTop (𝓝 B₂))
    {c₀ c₁ c₂ : ℝ} (hA : c₀ * A₀ + c₁ * A₁ + c₂ * A₂ = 0)
    (hB : c₀ * B₀ + c₁ * B₁ + c₂ * B₂ = 0) :
    ∀ r, 0 < r → c₀ * g₀ r + c₁ * g₁ r + c₂ * g₂ r = 0 := by
  have hS : ∀ r, 0 < r → HasDerivAt (fun x => c₀ * g₀ x + c₁ * g₁ x + c₂ * g₂ x)
      (c₀ * h₀ r + c₁ * h₁ r + c₂ * h₂ r) r ∧
      HasDerivAt (fun x => c₀ * h₀ x + c₁ * h₁ x + c₂ * h₂ x)
        ((c * r⁻¹ ^ 2 - k ^ 2) * (c₀ * g₀ r + c₁ * g₁ r + c₂ * g₂ r)) r := fun r hr =>
    ⟨(((hS₀ r hr).1.const_mul c₀).add ((hS₁ r hr).1.const_mul c₁)).add
        ((hS₂ r hr).1.const_mul c₂),
      ((((hS₀ r hr).2.const_mul c₀).add ((hS₁ r hr).2.const_mul c₁)).add
        ((hS₂ r hr).2.const_mul c₂)).congr_deriv (by ring)⟩
  have ha : Tendsto (fun x => (c₀ * g₀ x + c₁ * g₁ x + c₂ * g₂ x) * Real.cos (k * x) -
      (c₀ * h₀ x + c₁ * h₁ x + c₂ * h₂ x) * Real.sin (k * x) / k) atTop (𝓝 0) := by
    rw [← hA]
    exact (((ta₀.const_mul c₀).add (ta₁.const_mul c₁)).add (ta₂.const_mul c₂)).congr
      fun x => by ring
  have hb : Tendsto (fun x => (c₀ * g₀ x + c₁ * g₁ x + c₂ * g₂ x) * Real.sin (k * x) +
      (c₀ * h₀ x + c₁ * h₁ x + c₂ * h₂ x) * Real.cos (k * x) / k) atTop (𝓝 0) := by
    rw [← hB]
    exact (((tb₀.const_mul c₀).add (tb₁.const_mul c₁)).add (tb₂.const_mul c₂)).congr
      fun x => by ring
  exact abAmp_zero hk hS ha hb

/-- **Two-dimensional solution space.** For any real order `ν` and `k > 0`, if `f₁, f₂` are
linearly independent solutions on `r > 0`, every solution is `a f₁ + b f₂`. -/
theorem abRadial_two_dim (ν k : ℝ) (hk : 0 < k) (f₁ f₂ : ℝ → ℝ)
    (hDiff₁ : ∀ r, 0 < r → DifferentiableAt ℝ f₁ r)
    (hDiff2₁ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₁) r)
    (hRadial₁ : ∀ r, 0 < r → abRadialKinetic ν f₁ r = k ^ 2 * r ^ 2 * f₁ r)
    (hDiff₂ : ∀ r, 0 < r → DifferentiableAt ℝ f₂ r)
    (hDiff2₂ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₂) r)
    (hRadial₂ : ∀ r, 0 < r → abRadialKinetic ν f₂ r = k ^ 2 * r ^ 2 * f₂ r)
    (hind : ∀ a b : ℝ, (∀ r, 0 < r → a * f₁ r + b * f₂ r = 0) → a = 0 ∧ b = 0)
    (f : ℝ → ℝ) (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ∃ a b : ℝ, ∀ r, 0 < r → f r = a * f₁ r + b * f₂ r := by
  have hS₀ := abRadial_conj ν k f hDiff hDiff2 hRadial
  have hS₁ := abRadial_conj ν k f₁ hDiff₁ hDiff2₁ hRadial₁
  have hS₂ := abRadial_conj ν k f₂ hDiff₂ hDiff2₂ hRadial₂
  obtain ⟨A₀, B₀, ta₀, tb₀⟩ := abAmp_tendsto hk hS₀
  obtain ⟨A₁, B₁, ta₁, tb₁⟩ := abAmp_tendsto hk hS₁
  obtain ⟨A₂, B₂, ta₂, tb₂⟩ := abAmp_tendsto hk hS₂
  have hcomb : ∀ c₀ c₁ c₂ : ℝ, c₀ * A₀ + c₁ * A₁ + c₂ * A₂ = 0 →
      c₀ * B₀ + c₁ * B₁ + c₂ * B₂ = 0 → ∀ r, 0 < r → c₀ * f r + c₁ * f₁ r + c₂ * f₂ r = 0 := by
    intro c₀ c₁ c₂ hA hB r hr
    have h := abAmp_comb_zero hk hS₀ hS₁ hS₂ ta₀ tb₀ ta₁ tb₁ ta₂ tb₂ hA hB r hr
    have hq := (Real.sqrt_pos.mpr hr).ne'
    have h' : Real.sqrt r * (c₀ * f r + c₁ * f₁ r + c₂ * f₂ r) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left hq
  have key : ∀ a b : ℝ, a * A₁ + b * A₂ = 0 → a * B₁ + b * B₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hA hB
    refine hind a b fun r hr => ?_
    have h := hcomb 0 a b (by linear_combination hA) (by linear_combination hB) r hr
    linear_combination h
  have hdet : A₁ * B₂ - A₂ * B₁ ≠ 0 := by
    intro hD
    by_cases hb : B₂ = 0 ∧ B₁ = 0
    · by_cases ha : A₂ = 0 ∧ A₁ = 0
      · have h1 := key 1 0 (by rw [ha.2]; ring) (by rw [hb.2]; ring)
        exact one_ne_zero h1.1
      · have h1 := key A₂ (-A₁) (by ring) (by rw [hb.1, hb.2]; ring)
        exact ha ⟨h1.1, neg_eq_zero.mp h1.2⟩
    · have h1 := key B₂ (-B₁) (by linear_combination hD) (by ring)
      exact hb ⟨h1.1, neg_eq_zero.mp h1.2⟩
  refine ⟨(A₀ * B₂ - A₂ * B₀) / (A₁ * B₂ - A₂ * B₁),
    (A₁ * B₀ - A₀ * B₁) / (A₁ * B₂ - A₂ * B₁), fun r hr => ?_⟩
  have eA : (A₀ * B₂ - A₂ * B₀) * A₁ + (A₁ * B₀ - A₀ * B₁) * A₂ =
      A₀ * (A₁ * B₂ - A₂ * B₁) := by ring
  have eB : (A₀ * B₂ - A₂ * B₀) * B₁ + (A₁ * B₀ - A₀ * B₁) * B₂ =
      B₀ * (A₁ * B₂ - A₂ * B₁) := by ring
  have hA : 1 * A₀ + -((A₀ * B₂ - A₂ * B₀) / (A₁ * B₂ - A₂ * B₁)) * A₁ +
      -((A₁ * B₀ - A₀ * B₁) / (A₁ * B₂ - A₂ * B₁)) * A₂ = 0 := by
    rw [show 1 * A₀ + -((A₀ * B₂ - A₂ * B₀) / (A₁ * B₂ - A₂ * B₁)) * A₁ +
      -((A₁ * B₀ - A₀ * B₁) / (A₁ * B₂ - A₂ * B₁)) * A₂ = A₀ -
        ((A₀ * B₂ - A₂ * B₀) * A₁ + (A₁ * B₀ - A₀ * B₁) * A₂) / (A₁ * B₂ - A₂ * B₁) by ring,
      eA, mul_div_assoc, div_self hdet, mul_one, sub_self]
  have hB : 1 * B₀ + -((A₀ * B₂ - A₂ * B₀) / (A₁ * B₂ - A₂ * B₁)) * B₁ +
      -((A₁ * B₀ - A₀ * B₁) / (A₁ * B₂ - A₂ * B₁)) * B₂ = 0 := by
    rw [show 1 * B₀ + -((A₀ * B₂ - A₂ * B₀) / (A₁ * B₂ - A₂ * B₁)) * B₁ +
      -((A₁ * B₀ - A₀ * B₁) / (A₁ * B₂ - A₂ * B₁)) * B₂ = B₀ -
        ((A₀ * B₂ - A₂ * B₀) * B₁ + (A₁ * B₀ - A₀ * B₁) * B₂) / (A₁ * B₂ - A₂ * B₁) by ring,
      eB, mul_div_assoc, div_self hdet, mul_one, sub_self]
  have h := hcomb 1 _ _ hA hB r hr
  linear_combination h

/-! ### The Bessel series of every real order -/

theorem abRadialKinetic_neg (ν : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    abRadialKinetic (-ν) f r = abRadialKinetic ν f r := by
  unfold abRadialKinetic; ring

/-- For every real order `μ` (no sign condition) the Bessel series solves the radial equation of
order `μ` on `r > 0`. -/
theorem abBesselSeries_solution (μ k : ℝ) (hk : 0 < k) :
    (∀ r, 0 < r → DifferentiableAt ℝ (abBesselSeries μ k) r) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (deriv (abBesselSeries μ k)) r) ∧
    (∀ r, 0 < r → abRadialKinetic μ (abBesselSeries μ k) r =
      k ^ 2 * r ^ 2 * abBesselSeries μ k r) := by
  have hEqOn : ∀ r, 0 < r →
      abBesselSeries μ k =ᶠ[𝓝 r] fun s : ℝ => (besselJ μ (k * s)).re := fun r hr => by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact abBesselSeries_eq_re μ k hk hs
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact ((abBesselRe_radial μ k hk hr).1.differentiableAt).congr_of_eventuallyEq (hEqOn r hr)
  · exact (abBesselRe_radial μ k hk hr).2.1.congr_of_eventuallyEq (hEqOn r hr).deriv
  · have h := (abBesselRe_radial μ k hk hr).2.2
    unfold abRadialKinetic at h ⊢
    rw [((hEqOn r hr).deriv).deriv_eq, (hEqOn r hr).deriv_eq, abBesselSeries_eq_re μ k hk hr]
    exact h

/-- The holomorphic factor: `J_μ(kr) = (kr/2)^μ · Re G(r)` with `G` entire and
`G(0) = 1/Γ(μ+1)`. -/
theorem abBesselSeries_factor (μ k : ℝ) (hk : 0 < k) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G univ ∧ (G 0).re = (Real.Gamma (μ + 1))⁻¹ ∧
      ∀ r, 0 < r → abBesselSeries μ k r = (k * r / 2) ^ μ * (G r).re := by
  refine ⟨fun w => regularizedHGFun 0 {(μ : ℂ) + 1} (-((k : ℂ) / 2 * w) ^ 2), ?_, ?_,
    fun r hr => ?_⟩
  · intro w _
    have hF : Differentiable ℂ (regularizedHGFun 0 {(μ : ℂ) + 1}) := fun z =>
      (analyticOnNhd_regularizedHGFun_zero z (mem_univ z)).differentiableAt
    have hp : Differentiable ℂ (fun w : ℂ => -((k : ℂ) / 2 * w) ^ 2) := by fun_prop
    exact (hF.comp hp).analyticAt w
  · have hΓ : Gamma ((μ : ℂ) + 1) = ((Real.Gamma (μ + 1) : ℝ) : ℂ) := by
      rw [← Complex.Gamma_ofReal, ofReal_add, ofReal_one]
    have hC : regularizedHGFunCoeff 0 {(μ : ℂ) + 1} 0 =
        (((Real.Gamma (μ + 1))⁻¹ : ℝ) : ℂ) := by
      simp [regularizedHGFunCoeff, hΓ]
    show (regularizedHGFun 0 {(μ : ℂ) + 1} (-((k : ℂ) / 2 * 0) ^ 2)).re = _
    rw [show (-((k : ℂ) / 2 * 0) ^ 2) = 0 by ring, regularizedHGFun_zero, hC, ofReal_re]
  · rw [abBesselSeries_eq_re μ k hk hr, abBesselRe_factor μ k hk hr]
    congr 2
    push_cast
    ring

/-- Two-sided bound `c r^μ ≤ |J_μ(kr)| ≤ C r^μ` near the puncture when `Γ(μ+1) ≠ 0`. -/
theorem abBesselSeries_near_zero (μ k : ℝ) (hk : 0 < k) (hΓ : Real.Gamma (μ + 1) ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c * r ^ μ ≤ |abBesselSeries μ k r| ∧ |abBesselSeries μ k r| ≤ C * r ^ μ := by
  obtain ⟨G, hG, hG0, hfac⟩ := abBesselSeries_factor μ k hk
  have hgc : Continuous fun s : ℝ => (G s).re :=
    Complex.continuous_re.comp ((continuousOn_univ.1 hG.continuousOn).comp
      Complex.continuous_ofReal)
  have hpos : 0 < |(G ((0 : ℝ) : ℂ)).re| := by
    rw [ofReal_zero, hG0]; exact abs_pos.mpr (inv_ne_zero hΓ)
  have ht := hgc.abs.tendsto 0
  have hev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      |(G ((0 : ℝ) : ℂ)).re| / 2 < |(G (s : ℂ)).re| ∧
        |(G (s : ℂ)).re| < 2 * |(G ((0 : ℝ) : ℂ)).re| :=
    (ht.eventually (lt_mem_nhds (by linarith))).and (ht.eventually (gt_mem_nhds (by linarith)))
  refine ⟨(k / 2) ^ μ * (|(G ((0 : ℝ) : ℂ)).re| / 2),
    (k / 2) ^ μ * (2 * |(G ((0 : ℝ) : ℂ)).re|), by positivity, ?_⟩
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  have hP : 0 < (k / 2) ^ μ * r ^ μ := by positivity
  rw [hfac r hr0', abs_mul, abs_of_pos (by positivity : 0 < (k * r / 2) ^ μ),
    show k * r / 2 = (k / 2) * r by ring, Real.mul_rpow (by positivity) hr0'.le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hr.1.le hP.le]
  · nlinarith [mul_le_mul_of_nonneg_left hr.2.le hP.le]

/-- Derivative bound `|r J_ν'(kr)| ≤ C r^ν` near the puncture (any real `ν ≥ 0`). -/
theorem abBesselSeries_deriv_near_zero (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |r * deriv (abBesselSeries ν k) r| ≤ C * r ^ ν := by
  obtain ⟨G, hG, -, hfac⟩ := abBesselSeries_factor ν k hk
  have hGc : Continuous G := continuousOn_univ.1 hG.continuousOn
  have hG'c : Continuous (deriv G) := continuousOn_univ.1 hG.deriv.continuousOn
  have hgc : Continuous fun s : ℝ => (G s).re :=
    Complex.continuous_re.comp (hGc.comp Complex.continuous_ofReal)
  have hg'c : Continuous fun s : ℝ => (deriv G s).re :=
    Complex.continuous_re.comp (hG'c.comp Complex.continuous_ofReal)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hgc.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'c.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨(k / 2) ^ ν * (ν * |M| + |M'|), ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
    with r hr0 hr1
  have hr : (0 : ℝ) < r := hr0
  have hr1' : r ≤ 1 := le_of_lt hr1
  -- derivative of the factorised form
  have hgd : HasDerivAt (fun s : ℝ => (G s).re) (deriv G r).re r :=
    (hG r (mem_univ _)).differentiableAt.hasDerivAt.real_of_complex
  have hpd : HasDerivAt (fun s : ℝ => (k * s / 2) ^ ν) (k / 2 * ν * (k * r / 2) ^ (ν - 1)) r := by
    have h := ((hasDerivAt_id' r).const_mul k).div_const 2
    have h2 := h.rpow_const (p := ν) (Or.inl (by positivity))
    convert h2 using 1
    ring
  have hEq : abBesselSeries ν k =ᶠ[𝓝 r] fun s => (k * s / 2) ^ ν * (G s).re := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact hfac s hs
  have hd := (hpd.mul hgd).congr_of_eventuallyEq hEq
  rw [hd.deriv]
  have hkr : 0 < k * r / 2 := by positivity
  have hsplit : r * (k / 2 * ν * (k * r / 2) ^ (ν - 1) * (G r).re + (k * r / 2) ^ ν *
      (deriv G r).re) = (k * r / 2) ^ ν * (ν * (G r).re + r * (deriv G r).re) := by
    rw [Real.rpow_sub_one hkr.ne']
    field_simp
  rw [hsplit, abs_mul, abs_of_pos (by positivity : 0 < (k * r / 2) ^ ν),
    show k * r / 2 = (k / 2) * r by ring, Real.mul_rpow (by positivity) hr.le]
  have hb1 : |(G r).re| ≤ |M| := (hM r ⟨hr.le, hr1'⟩).trans (le_abs_self M)
  have hb2 : |(deriv G r).re| ≤ |M'| := (hM' r ⟨hr.le, hr1'⟩).trans (le_abs_self M')
  have hin : |ν * (G r).re + r * (deriv G r).re| ≤ ν * |M| + |M'| := by
    calc |ν * (G r).re + r * (deriv G r).re|
        ≤ |ν * (G r).re| + |r * (deriv G r).re| := abs_add_le _ _
      _ = ν * |(G r).re| + r * |(deriv G r).re| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hν, abs_of_pos hr]
      _ ≤ ν * |M| + 1 * |M'| := by
          gcongr
      _ = ν * |M| + |M'| := by ring
  have hP : 0 ≤ (k / 2) ^ ν * r ^ ν := by positivity
  calc (k / 2) ^ ν * r ^ ν * |ν * (G r).re + r * (deriv G r).re|
      ≤ (k / 2) ^ ν * r ^ ν * (ν * |M| + |M'|) := mul_le_mul_of_nonneg_left hin hP
    _ = (k / 2) ^ ν * (ν * |M| + |M'|) * r ^ ν := by ring

/-! ### Integrability near the puncture -/

theorem abRpow_sq_mul {r : ℝ} (hr : 0 < r) (t : ℝ) : r * (r ^ t) ^ 2 = r ^ (1 + 2 * t) := by
  rw [Real.rpow_add hr, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num [mul_comm]

theorem abRpow_sq_div {r : ℝ} (hr : 0 < r) (t : ℝ) : (r ^ t) ^ 2 / r = r ^ (2 * t - 1) := by
  rw [Real.rpow_sub hr, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num [mul_comm]

/-- A function continuous on `r > 0` with `|F r| ≤ K r^s` near `0⁺`, `s > −1`, is integrable on
`(0, 1]`. -/
theorem abIntegrableOn_of_bound {F : ℝ → ℝ} (hF : ContinuousOn F (Ioi 0)) {s K : ℝ}
    (hs : -1 < s) (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), |F r| ≤ K * r ^ s) :
    IntegrableOn F (Ioc 0 1) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hb
  have hu0 : (0 : ℝ) < u := hu
  set d := min (u / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hdu : d < u := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 : IntegrableOn F (Ioo 0 d) := by
    have hR : IntegrableOn (fun r : ℝ => K * r ^ s) (Ioo 0 d) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hd0).2 hs).const_mul K
    refine hR.mono' ((hF.mono fun r (hr : r ∈ Ioo 0 d) => hr.1).aestronglyMeasurable
      measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun r (hr : r ∈ Ioo 0 d) => ?_)
    rw [Real.norm_eq_abs]
    exact hsub ⟨hr.1, lt_trans hr.2 hdu⟩
  have h2 : IntegrableOn F (Icc d 1) :=
    (hF.mono fun r (hr : r ∈ Icc d 1) => lt_of_lt_of_le hd0 hr.1).integrableOn_Icc
  refine (h1.union h2).mono_set fun r hr => ?_
  rcases lt_or_ge r d with h | h
  · exact Or.inl ⟨hr.1, h⟩
  · exact Or.inr ⟨h, hr.2⟩

/-- A function continuous on `r > 0` with `c r^s ≤ |F r|` near `0⁺`, `c > 0`, `s ≤ −1`, is not
integrable on `(0, 1]`. -/
theorem abNotIntegrableOn_of_bound {F : ℝ → ℝ} (_hF : ContinuousOn F (Ioi 0)) {s c : ℝ}
    (hs : s ≤ -1) (hc : 0 < c) (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ s ≤ |F r|) :
    ¬ IntegrableOn F (Ioc 0 1) := by
  intro hI
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hb
  have hu0 : (0 : ℝ) < u := hu
  set d := min u 1 with hd
  have hd0 : 0 < d := lt_min hu0 one_pos
  have hI' : IntegrableOn F (Ioo 0 d) :=
    hI.mono_set fun r hr => ⟨hr.1, hr.2.le.trans (min_le_right _ _)⟩
  have hcont : ContinuousOn (fun r : ℝ => c * r ^ s) (Ioo 0 d) := fun r hr =>
    (continuousAt_const.mul (Real.continuousAt_rpow_const r s (Or.inl hr.1.ne'))).continuousWithinAt
  have h2 : IntegrableOn (fun r : ℝ => c * r ^ s) (Ioo 0 d) := by
    refine hI'.norm.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun r (hr : r ∈ Ioo 0 d) => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by have := hr.1; positivity)]
    exact hsub ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
  have h3 : IntegrableOn (fun r : ℝ => r ^ s) (Ioo 0 d) :=
    IntegrableOn.congr_fun (Integrable.const_mul h2 c⁻¹) (fun r _ => by field_simp)
      measurableSet_Ioo
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hd0).1 h3
  linarith

/-- Continuity on `r > 0` of a solution. -/
theorem abContinuousOn_of_diff {f : ℝ → ℝ} (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r) :
    ContinuousOn f (Ioi 0) := fun r hr => (hDiff r hr).continuousAt.continuousWithinAt

/-! ### Near-puncture behaviour of a combination `a J_ν + b J_{−ν}` -/

/-- Near `0⁺`, `r^ν → 0` and `1 ≤ r^{−ν}` for `ν > 0`. -/
theorem abRpow_near_zero {ν : ℝ} (hν : 0 < ν) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ^ ν < ε ∧ 1 ≤ r ^ (-ν) := by
  have ht : Tendsto (fun r : ℝ => r ^ ν) (𝓝 0) (𝓝 0) := by
    have := Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)
    rwa [ContinuousAt, Real.zero_rpow hν.ne'] at this
  filter_upwards [self_mem_nhdsWithin, (ht.eventually (gt_mem_nhds hε)).filter_mono
    nhdsWithin_le_nhds, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
    with r hr0 hr hr1
  exact ⟨hr0, hr, Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 (le_of_lt hr1)
    (by linarith)⟩

/-- If `|J₊| ≤ C₁ r^ν`, `c₂ r^{−ν} ≤ |J₋|` near `0⁺` and `b ≠ 0`, then
`(|b| c₂ / 2) r^{−ν} ≤ |a J₊ + b J₋|` near `0⁺`. -/
theorem abComb_lower {ν : ℝ} (hν : 0 < ν) {J₁ J₂ : ℝ → ℝ} {C₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (h₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), |J₁ r| ≤ C₁ * r ^ ν)
    (h₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), c₂ * r ^ (-ν) ≤ |J₂ r|) (a b : ℝ) (hb : b ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), |b| * c₂ / 2 * r ^ (-ν) ≤ |a * J₁ r + b * J₂ r| := by
  have hb' : 0 < |b| := abs_pos.mpr hb
  have hε : 0 < |b| * c₂ / (2 * (|a| * |C₁| + 1)) := by positivity
  filter_upwards [h₁, h₂, abRpow_near_zero hν _ hε] with r hr1 hr2 ⟨hr0, hrε, hr1'⟩
  have hpos : 0 ≤ r ^ ν := Real.rpow_nonneg hr0.le ν
  have hsmall : |a| * |J₁ r| ≤ |b| * c₂ / 2 := by
    have e1 : |a| * |J₁ r| ≤ |a| * (|C₁| * r ^ ν) :=
      mul_le_mul_of_nonneg_left (hr1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hpos))
        (abs_nonneg _)
    have e2 : (|a| * |C₁| + 1) * r ^ ν ≤ |b| * c₂ / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hrε
      nlinarith
    nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg C₁)]
  have htri : |b * J₂ r| ≤ |a * J₁ r + b * J₂ r| + |a * J₁ r| := by
    have h := abs_add_le (a * J₁ r + b * J₂ r) (-(a * J₁ r))
    rwa [show a * J₁ r + b * J₂ r + -(a * J₁ r) = b * J₂ r by ring, abs_neg] at h
  rw [abs_mul, abs_mul] at htri
  have e3 : |b| * (c₂ * r ^ (-ν)) ≤ |b| * |J₂ r| := mul_le_mul_of_nonneg_left hr2 hb'.le
  have e4 : |b| * c₂ / 2 * 1 ≤ |b| * c₂ / 2 * r ^ (-ν) :=
    mul_le_mul_of_nonneg_left hr1' (by positivity)
  nlinarith

end Coelestis.AdvancedQuantum

namespace Coelestis.AdvancedQuantum

/-! ### Pointwise power bounds -/

theorem abSqDiv_le {r x B t : ℝ} (hr : 0 < r) (h : |x| ≤ B * r ^ t) :
    x ^ 2 / r ≤ B ^ 2 * r ^ (2 * t - 1) := by
  have hx : x ^ 2 ≤ (B * r ^ t) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
  calc x ^ 2 / r ≤ (B * r ^ t) ^ 2 / r := div_le_div_of_nonneg_right hx hr.le
    _ = B ^ 2 * ((r ^ t) ^ 2 / r) := by ring
    _ = B ^ 2 * r ^ (2 * t - 1) := by rw [abRpow_sq_div hr]

theorem abSqDiv_ge {r x c t : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (h : c * r ^ t ≤ |x|) :
    c ^ 2 * r ^ (2 * t - 1) ≤ x ^ 2 / r := by
  have hx : (c * r ^ t) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (mul_nonneg hc (Real.rpow_nonneg hr.le t)) h 2
  calc c ^ 2 * r ^ (2 * t - 1) = c ^ 2 * ((r ^ t) ^ 2 / r) := by rw [abRpow_sq_div hr]
    _ = (c * r ^ t) ^ 2 / r := by ring
    _ ≤ x ^ 2 / r := div_le_div_of_nonneg_right hx hr.le

theorem abMulSq_le {r x B t : ℝ} (hr : 0 < r) (h : |x| ≤ B * r ^ t) :
    r * x ^ 2 ≤ B ^ 2 * r ^ (1 + 2 * t) := by
  have hx : x ^ 2 ≤ (B * r ^ t) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
  calc r * x ^ 2 ≤ r * (B * r ^ t) ^ 2 := mul_le_mul_of_nonneg_left hx hr.le
    _ = B ^ 2 * (r * (r ^ t) ^ 2) := by ring
    _ = B ^ 2 * r ^ (1 + 2 * t) := by rw [abRpow_sq_mul hr]

theorem abMulSq_ge {r x c t : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (h : c * r ^ t ≤ |x|) :
    c ^ 2 * r ^ (1 + 2 * t) ≤ r * x ^ 2 := by
  have hx : (c * r ^ t) ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (mul_nonneg hc (Real.rpow_nonneg hr.le t)) h 2
  calc c ^ 2 * r ^ (1 + 2 * t) = c ^ 2 * (r * (r ^ t) ^ 2) := by rw [abRpow_sq_mul hr]
    _ = r * (c * r ^ t) ^ 2 := by ring
    _ ≤ r * x ^ 2 := mul_le_mul_of_nonneg_left hx hr.le

/-! ### The channel basis `J_ν`, `J_{−ν}` at non-integer order -/

/-- For non-integer `ν > 0` and `k > 0`: `J_{−ν}(k·)` solves the channel equation of order `ν`;
near `0⁺`, `|J_ν(kr)| ≤ C₁ r^ν` and `c₂ r^{−ν} ≤ |J_{−ν}(kr)| ≤ C₂ r^{−ν}`; and every solution is
`a J_ν(k·) + b J_{−ν}(k·)`. -/
theorem abChannel_basis (ν k : ℝ) (hν : 0 < ν) (hνZ : ∀ n : ℤ, (n : ℝ) ≠ ν) (hk : 0 < k) :
    ((∀ r, 0 < r → DifferentiableAt ℝ (abBesselSeries (-ν) k) r) ∧
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv (abBesselSeries (-ν) k)) r) ∧
      (∀ r, 0 < r → abRadialKinetic ν (abBesselSeries (-ν) k) r =
        k ^ 2 * r ^ 2 * abBesselSeries (-ν) k r)) ∧
    (∃ C₁ c₂ C₂ : ℝ, 0 < c₂ ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), |abBesselSeries ν k r| ≤ C₁ * r ^ ν) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), c₂ * r ^ (-ν) ≤ |abBesselSeries (-ν) k r| ∧
        |abBesselSeries (-ν) k r| ≤ C₂ * r ^ (-ν)) ∧
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      ∃ a b : ℝ, ∀ r, 0 < r → f r = a * abBesselSeries ν k r + b * abBesselSeries (-ν) k r) := by
  obtain ⟨hDp, hD2p, hRp⟩ := abBesselSeries_solution ν k hk
  obtain ⟨hDm, hD2m, hRm'⟩ := abBesselSeries_solution (-ν) k hk
  have hRm : ∀ r, 0 < r → abRadialKinetic ν (abBesselSeries (-ν) k) r =
      k ^ 2 * r ^ 2 * abBesselSeries (-ν) k r := fun r hr => by
    rw [← abRadialKinetic_neg]; exact hRm' r hr
  have hΓp : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓm : Real.Gamma (-ν + 1) ≠ 0 := Real.Gamma_ne_zero fun m hm =>
    hνZ ((m : ℤ) + 1) (by push_cast; linarith)
  obtain ⟨c₁, C₁, -, hp⟩ := abBesselSeries_near_zero ν k hk hΓp
  obtain ⟨c₂, C₂, hc₂, hm⟩ := abBesselSeries_near_zero (-ν) k hk hΓm
  have hup : ∀ᶠ r in 𝓝[>] (0 : ℝ), |abBesselSeries ν k r| ≤ C₁ * r ^ ν :=
    hp.mono fun r h => h.2
  refine ⟨⟨hDm, hD2m, hRm⟩, ⟨C₁, c₂, C₂, hc₂, hup, hm⟩, ?_⟩
  have hind : ∀ a b : ℝ,
      (∀ r, 0 < r → a * abBesselSeries ν k r + b * abBesselSeries (-ν) k r = 0) →
      a = 0 ∧ b = 0 := by
    intro a b hab
    have hb : b = 0 := by
      by_contra hb
      obtain ⟨r, hr, hr0⟩ := ((abComb_lower hν hc₂ hup (hm.mono fun r h => h.1) a b hb).and
        self_mem_nhdsWithin).exists
      have hr0' : (0 : ℝ) < r := hr0
      rw [hab r hr0', abs_zero] at hr
      have hbp := abs_pos.mpr hb
      have : 0 < |b| * c₂ / 2 * r ^ (-ν) := by positivity
      linarith
    obtain ⟨r, hr, hne⟩ := (ab_bessel_series_regular ν k hν hk).2.2.2.2.2
    have h := hab r hr
    rw [hb, zero_mul, add_zero] at h
    exact ⟨(mul_eq_zero.mp h).resolve_right hne, hb⟩
  intro f hD hD2 hR
  exact abRadial_two_dim ν k hk _ _ hDp hD2p hRp hDm hD2m hRm hind f hD hD2 hR

/-- Every combination `a J_ν + b J_{−ν}` is `O(r^{−ν})` near `0⁺`. -/
theorem abComb_upper {ν : ℝ} (hν : 0 < ν) {J₁ J₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (h₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), |J₁ r| ≤ C₁ * r ^ ν)
    (h₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), |J₂ r| ≤ C₂ * r ^ (-ν)) (a b : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), |a * J₁ r + b * J₂ r| ≤ (|a| * |C₁| + |b| * |C₂|) * r ^ (-ν) := by
  filter_upwards [h₁, h₂, abRpow_near_zero hν 1 one_pos] with r hr1 hr2 ⟨hr0, hrν, hr1'⟩
  have hp : 0 ≤ r ^ ν := Real.rpow_nonneg hr0.le ν
  have e1 : |J₁ r| ≤ |C₁| * r ^ (-ν) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C₁) hp
    have := mul_le_mul_of_nonneg_left (hrν.le.trans hr1') (abs_nonneg C₁)
    linarith
  have e2 : |J₂ r| ≤ |C₂| * r ^ (-ν) :=
    hr2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.rpow_nonneg hr0.le _))
  calc |a * J₁ r + b * J₂ r| ≤ |a * J₁ r| + |b * J₂ r| := abs_add_le _ _
    _ = |a| * |J₁ r| + |b| * |J₂ r| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * (|C₁| * r ^ (-ν)) + |b| * (|C₂| * r ^ (-ν)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg a))
          (mul_le_mul_of_nonneg_left e2 (abs_nonneg b))
    _ = (|a| * |C₁| + |b| * |C₂|) * r ^ (-ν) := by ring

/-- `r f²` is integrable on `(0,1]` under `|f| ≤ K r^t`, `1 + 2t > −1`. -/
theorem abSq_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {t K : ℝ}
    (ht : -1 < 1 + 2 * t) (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), |f r| ≤ K * r ^ t) :
    IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1) := by
  refine abIntegrableOn_of_bound (continuousOn_id.mul (hf.pow 2)) ht (K := K ^ 2) ?_
  filter_upwards [hb, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  rw [abs_of_nonneg (mul_nonneg hr0'.le (sq_nonneg _))]
  exact abMulSq_le hr0' hr

/-- `r f²` is not integrable on `(0,1]` under `c r^t ≤ |f|`, `c > 0`, `1 + 2t ≤ −1`. -/
theorem abSq_not_integrable {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {t c : ℝ}
    (hc : 0 < c) (ht : 1 + 2 * t ≤ -1) (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ t ≤ |f r|) :
    ¬ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1) := by
  refine abNotIntegrableOn_of_bound (continuousOn_id.mul (hf.pow 2)) ht (pow_pos hc 2) ?_
  filter_upwards [hb, self_mem_nhdsWithin] with r hr hr0
  have hr0' : (0 : ℝ) < r := hr0
  rw [abs_of_nonneg (mul_nonneg hr0'.le (sq_nonneg _))]
  exact abMulSq_ge hr0' hc.le hr

/-- **`ab_channel_limit_point_circle` (unnumbered). Limit point / limit circle at the puncture.** For non-integer order
`ν > 0` (every Aharonov–Bohm channel at non-integer flux) and `k > 0`: `J_{−ν}(k·)` is a second
solution of the channel equation and every solution is `a J_ν(k·) + b J_{−ν}(k·)`; the irregular
solution `J_{−ν}` is square-integrable near `0` (in `L²((0,1], r dr)`) exactly when `ν < 1`; every
solution is square-integrable near `0` exactly when `ν < 1` (limit circle); and for `ν ≥ 1` the
square-integrable solutions near `0` are exactly the multiples of the regular solution `J_ν`
(limit point). -/
theorem ab_channel_limit_point_circle (ν k : ℝ) (hν : 0 < ν) (hνZ : ∀ n : ℤ, (n : ℝ) ≠ ν)
    (hk : 0 < k) :
    ((∀ r, 0 < r → DifferentiableAt ℝ (abBesselSeries (-ν) k) r) ∧
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv (abBesselSeries (-ν) k)) r) ∧
      (∀ r, 0 < r → abRadialKinetic ν (abBesselSeries (-ν) k) r =
        k ^ 2 * r ^ 2 * abBesselSeries (-ν) k r)) ∧
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      ∃ a b : ℝ, ∀ r, 0 < r → f r = a * abBesselSeries ν k r + b * abBesselSeries (-ν) k r) ∧
    (IntegrableOn (fun r => r * abBesselSeries (-ν) k r ^ 2) (Ioc 0 1) ↔ ν < 1) ∧
    ((∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ↔ ν < 1) ∧
    (1 ≤ ν → ∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1) ↔
        ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r)) := by
  obtain ⟨hsolm, ⟨C₁, c₂, C₂, hc₂, hup, hm⟩, hbasis⟩ := abChannel_basis ν k hν hνZ hk
  have hcontm : ContinuousOn (abBesselSeries (-ν) k) (Ioi 0) := abContinuousOn_of_diff hsolm.1
  have hirr : IntegrableOn (fun r => r * abBesselSeries (-ν) k r ^ 2) (Ioc 0 1) ↔ ν < 1 := by
    constructor
    · intro hI
      by_contra h1
      exact abSq_not_integrable hcontm hc₂ (by linarith) (hm.mono fun r h => h.1) hI
    · intro h1
      exact abSq_integrable hcontm (by linarith) (hm.mono fun r h => h.2)
  refine ⟨hsolm, hbasis, hirr, ⟨fun hall => hirr.1 (hall _ hsolm.1 hsolm.2.1 hsolm.2.2),
    fun h1 f hD hD2 hR => ?_⟩, fun h1 f hD hD2 hR => ?_⟩
  · obtain ⟨a, b, hab⟩ := hbasis f hD hD2 hR
    refine abSq_integrable (abContinuousOn_of_diff hD) (by linarith) (t := -ν)
      (K := |a| * |C₁| + |b| * |C₂|) ?_
    filter_upwards [abComb_upper hν hup (hm.mono fun r h => h.2) a b, self_mem_nhdsWithin]
      with r hr hr0
    rw [hab r hr0]; exact hr
  · obtain ⟨a, b, hab⟩ := hbasis f hD hD2 hR
    constructor
    · intro hI
      by_cases hb : b = 0
      · exact ⟨a, fun r hr => by rw [hab r hr, hb, zero_mul, add_zero]⟩
      · exfalso
        have hbp := abs_pos.mpr hb
        refine abSq_not_integrable (abContinuousOn_of_diff hD) (by positivity : 0 < |b| * c₂ / 2)
          (by linarith : 1 + 2 * (-ν) ≤ -1) ?_ hI
        filter_upwards [abComb_lower hν hc₂ hup (hm.mono fun r h => h.1) a b hb,
          self_mem_nhdsWithin] with r hr hr0
        rw [hab r hr0]; exact hr
    · rintro ⟨c, hc⟩
      refine abSq_integrable (abContinuousOn_of_diff hD) (by linarith) (t := ν)
        (K := |c| * C₁) ?_
      filter_upwards [hup, self_mem_nhdsWithin] with r hr hr0
      rw [hc r hr0, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (abs_nonneg c)

/-- **`ab_channel_regular_form_domain` (unnumbered). The regular solution is the form-domain (Friedrichs) solution.** For
non-integer `ν > 0` and `k > 0`, a solution `f` of the channel equation is a multiple of the
regular solution `J_ν(k·)` if and only if any one of the following holds near the puncture:
it is bounded on `(0, 1]` (the condition used in rounds 4–8); it tends to `0` as `r → 0⁺`;
`∫₀¹ f²/r dr < ∞` (the channel form of `A_α ψ ∈ L²`); or the channel energy form
`∫₀¹ (r f'² + ν² f²/r) dr` is finite. -/
theorem ab_channel_regular_form_domain (ν k : ℝ) (hν : 0 < ν) (hνZ : ∀ n : ℤ, (n : ℝ) ≠ ν)
    (hk : 0 < k) (f : ℝ → ℝ) (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ((∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (Tendsto f (𝓝[>] 0) (𝓝 0) ↔ ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (IntegrableOn (fun r => f r ^ 2 / r) (Ioc 0 1) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (IntegrableOn (fun r => r * deriv f r ^ 2 + ν ^ 2 * (f r ^ 2 / r)) (Ioc 0 1) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) := by
  obtain ⟨-, ⟨C₁, c₂, C₂, hc₂, hup, hm⟩, hbasis⟩ := abChannel_basis ν k hν hνZ hk
  obtain ⟨-, hDp, hD2p, hRp, hBp, hnep⟩ := ab_bessel_series_regular ν k hν hk
  obtain ⟨D, hDer⟩ := abBesselSeries_deriv_near_zero ν k hν.le hk
  obtain ⟨a, b, hab⟩ := hbasis f hDiff hDiff2 hRadial
  have hfc : ContinuousOn f (Ioi 0) := abContinuousOn_of_diff hDiff
  have hf2c : ContinuousOn (fun r => f r ^ 2 / r) (Ioi 0) :=
    (hfc.pow 2).div continuousOn_id fun r hr => ne_of_gt hr
  -- if the irregular coefficient is nonzero, `f` blows up like `r^{−ν}`
  have hlow : b ≠ 0 → ∀ᶠ r in 𝓝[>] (0 : ℝ), |b| * c₂ / 2 * r ^ (-ν) ≤ |f r| := fun hb => by
    filter_upwards [abComb_lower hν hc₂ hup (hm.mono fun r h => h.1) a b hb,
      self_mem_nhdsWithin] with r hr hr0
    rw [hab r hr0]; exact hr
  have hcase : (∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∨ b ≠ 0 := by
    by_cases hb : b = 0
    · exact Or.inl ⟨a, fun r hr => by rw [hab r hr, hb, zero_mul, add_zero]⟩
    · exact Or.inr hb
  -- bounds for multiples of `J_ν`
  have hmulBd : ∀ c : ℝ, (∀ r, 0 < r → f r = c * abBesselSeries ν k r) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), |f r| ≤ (|c| * C₁) * r ^ ν := fun c hc => by
    filter_upwards [hup, self_mem_nhdsWithin] with r hr hr0
    rw [hc r hr0, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg c)
  have hmulDer : ∀ c : ℝ, (∀ r, 0 < r → f r = c * abBesselSeries ν k r) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), |r * deriv f r| ≤ (|c| * D) * r ^ ν := fun c hc => by
    filter_upwards [hDer, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    have hEq : f =ᶠ[𝓝 r] fun s => c * abBesselSeries ν k s := by
      filter_upwards [Ioi_mem_nhds hr0'] with s hs
      exact hc s hs
    rw [hEq.deriv_eq, deriv_const_mul c (hDp r hr0'),
      show r * (c * deriv (abBesselSeries ν k) r) = c * (r * deriv (abBesselSeries ν k) r) by
        ring, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg c)
  -- (i) bounded
  have hbdd : (∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r := by
    constructor
    · intro hB
      exact ab_general_order_regular_unique ν k hν hk _ f hDp hD2p hRp hBp hDiff hDiff2 hRadial
        hB hnep
    · rintro ⟨c, hc⟩
      obtain ⟨M, hM⟩ := hBp
      exact ⟨|c| * M, fun r hr hr1 => by
        rw [hc r hr, abs_mul]; exact mul_le_mul_of_nonneg_left (hM r hr hr1) (abs_nonneg c)⟩
  refine ⟨hbdd, ⟨fun hT => ?_, fun hc => ?_⟩, ⟨fun hI => ?_, fun ⟨c, hc⟩ => ?_⟩,
    ⟨fun hI => ?_, fun ⟨c, hc⟩ => ?_⟩⟩
  -- (ii) tends to zero
  · rcases hcase with h | hb
    · exact h
    · exfalso
      have hbp := abs_pos.mpr hb
      have hε : 0 < |b| * c₂ / 2 := by positivity
      have hTa : Tendsto (fun r => |f r|) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (continuous_abs.tendsto (0 : ℝ)).comp hT
        simpa [Function.comp_def] using h0
      obtain ⟨r, ⟨h1, h2, h3⟩⟩ := ((hlow hb).and ((hTa.eventually (gt_mem_nhds hε)).and
        (abRpow_near_zero hν 1 one_pos))).exists
      have := mul_le_mul_of_nonneg_left h3.2.2 hε.le
      linarith
  · exact (ab_regular_origin_limits ν k hν f hDiff hDiff2 hRadial (hbdd.2 hc)).1
  -- (iii) `∫ f²/r < ∞`
  · rcases hcase with h | hb
    · exact h
    · exfalso
      have hbp := abs_pos.mpr hb
      refine abNotIntegrableOn_of_bound hf2c
        (by linarith : 2 * (-ν) - 1 ≤ -1) (pow_pos (by positivity : 0 < |b| * c₂ / 2) 2) ?_ hI
      filter_upwards [hlow hb, self_mem_nhdsWithin] with r hr hr0
      have hr0' : (0 : ℝ) < r := hr0
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hr0'.le)]
      exact abSqDiv_ge hr0' (by positivity) hr
  · refine abIntegrableOn_of_bound hf2c
      (by linarith : -1 < 2 * ν - 1) (K := (|c| * C₁) ^ 2) ?_
    filter_upwards [hmulBd c hc, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hr0'.le)]
    exact abSqDiv_le hr0' hr
  -- (iv) finite energy form
  · have hdc : ContinuousOn (deriv f) (Ioi 0) := fun r hr =>
      (hDiff2 r hr).continuousAt.continuousWithinAt
    have hGc : ContinuousOn (fun r => r * deriv f r ^ 2 + ν ^ 2 * (f r ^ 2 / r)) (Ioi 0) :=
      (continuousOn_id.mul (hdc.pow 2)).add (continuousOn_const.mul
        ((hfc.pow 2).div continuousOn_id fun r hr => ne_of_gt hr))
    rcases hcase with h | hb
    · exact h
    · exfalso
      have hbp := abs_pos.mpr hb
      refine abNotIntegrableOn_of_bound hGc (by linarith : 2 * (-ν) - 1 ≤ -1)
        (mul_pos (pow_pos hν 2) (pow_pos (by positivity : 0 < |b| * c₂ / 2) 2)) ?_ hI
      filter_upwards [hlow hb, self_mem_nhdsWithin] with r hr hr0
      have hr0' : (0 : ℝ) < r := hr0
      have h1 := abSqDiv_ge hr0' (by positivity) hr
      have h2 : 0 ≤ r * deriv f r ^ 2 := mul_nonneg hr0'.le (sq_nonneg _)
      have h3 : 0 ≤ f r ^ 2 / r := div_nonneg (sq_nonneg _) hr0'.le
      rw [abs_of_nonneg (add_nonneg h2 (mul_nonneg (sq_nonneg ν) h3))]
      have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ν)
      nlinarith
  · have hdc : ContinuousOn (deriv f) (Ioi 0) := fun r hr =>
      (hDiff2 r hr).continuousAt.continuousWithinAt
    have hGc : ContinuousOn (fun r => r * deriv f r ^ 2 + ν ^ 2 * (f r ^ 2 / r)) (Ioi 0) :=
      (continuousOn_id.mul (hdc.pow 2)).add (continuousOn_const.mul
        ((hfc.pow 2).div continuousOn_id fun r hr => ne_of_gt hr))
    refine abIntegrableOn_of_bound hGc (by linarith : -1 < 2 * ν - 1)
      (K := (|c| * D) ^ 2 + ν ^ 2 * (|c| * C₁) ^ 2) ?_
    filter_upwards [hmulBd c hc, hmulDer c hc, self_mem_nhdsWithin] with r hr hrd hr0
    have hr0' : (0 : ℝ) < r := hr0
    have h1 := abSqDiv_le hr0' hr
    have h2 := abSqDiv_le hr0' hrd
    have e : r * deriv f r ^ 2 = (r * deriv f r) ^ 2 / r := by field_simp
    have h3 : 0 ≤ r * deriv f r ^ 2 := mul_nonneg hr0'.le (sq_nonneg _)
    have h4 : 0 ≤ f r ^ 2 / r := div_nonneg (sq_nonneg _) hr0'.le
    rw [abs_of_nonneg (add_nonneg h3 (mul_nonneg (sq_nonneg ν) h4)), e]
    have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ν)
    nlinarith

/-- **QA-11.8 (proposed). Limit-circle channels at non-integer flux.** For non-integer `α`,
`k > 0` and a channel `m ∈ ℤ` (order `|m − α|`), every solution of the channel equation is
square-integrable near the puncture exactly for the two channels `m = ⌊α⌋` and `m = ⌊α⌋ + 1`
(those with `|m − α| < 1`); every other channel is limit point at `0`. -/
theorem ab_flux_limit_circle_channels (α : ℝ) (hα : ∀ n : ℤ, (n : ℝ) ≠ α) (m : ℤ) (k : ℝ)
    (hk : 0 < k) :
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ↔ (m = ⌊α⌋ ∨ m = ⌊α⌋ + 1) := by
  have hν : 0 < |(m : ℝ) - α| := abs_pos.mpr (sub_ne_zero.mpr (hα m))
  have hνZ : ∀ n : ℤ, (n : ℝ) ≠ |(m : ℝ) - α| := by
    intro n hn
    rcases abs_choice ((m : ℝ) - α) with h | h
    · rw [h] at hn; exact hα (m - n) (by push_cast; linarith)
    · rw [h] at hn; exact hα (m + n) (by push_cast; linarith)
  rw [(ab_channel_limit_point_circle _ k hν hνZ hk).2.2.2.1]
  have hfl : (⌊α⌋ : ℝ) < α := lt_of_le_of_ne (Int.floor_le α) (hα _)
  have hfl1 : α < ⌊α⌋ + 1 := Int.lt_floor_add_one α
  constructor
  · intro h
    rw [abs_lt] at h
    have h1 : (m : ℝ) < (⌊α⌋ : ℝ) + 2 := by linarith
    have h2 : (⌊α⌋ : ℝ) - 1 < m := by linarith
    have h1' : m < ⌊α⌋ + 2 := by exact_mod_cast h1
    have h2' : ⌊α⌋ - 1 < m := by exact_mod_cast h2
    omega
  · rintro (h | h) <;> subst h <;> rw [abs_lt] <;> constructor <;> push_cast <;> linarith

end Coelestis.AdvancedQuantum

namespace Coelestis.AdvancedQuantum

/-- First and second derivatives of a `C²` function. -/
theorem abC2_derivs {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    (∀ r, HasDerivAt u (deriv u r) r) ∧ (∀ r, HasDerivAt (deriv u) (deriv (deriv u) r) r) ∧
      Continuous u ∧ Continuous (deriv u) ∧ Continuous (deriv (deriv u)) := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have hu' : ContDiff ℝ 1 (deriv u) := ContDiff.deriv' (h2 ▸ hu)
  exact ⟨fun r => ((hu.differentiable (by norm_num)) r).hasDerivAt,
    fun r => ((hu'.differentiable (by norm_num)) r).hasDerivAt, hu.continuous,
    hu'.continuous, hu'.continuous_deriv le_rfl⟩

/-- **`ab_channel_form_symmetric` (unnumbered). Symmetry and positivity of the channel operator on test functions.**
For any real `ν`, an interval `[a, b]` with `0 < a ≤ b`, and `C²` functions `u, v` vanishing at
`a` and `b` (in particular any `C²` function with compact support in `(0, ∞)`, taking `[a, b]`
around its support), the channel operator `τ_ν u = (−r² u'' − r u' + ν² u)/r²` is symmetric in
`L²((a, b), r dr)`, `⟨τ_ν u, v⟩ = ⟨u, τ_ν v⟩`, and its quadratic form is the energy
`∫ (r u'² + ν² u²/r) dr ≥ 0`. -/
theorem ab_channel_form_symmetric (ν a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (u v : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hua : u a = 0) (hub : u b = 0)
    (hva : v a = 0) (hvb : v b = 0) :
    (∫ r in a..b, abRadialKinetic ν u r / r ^ 2 * v r * r) =
      (∫ r in a..b, u r * (abRadialKinetic ν v r / r ^ 2) * r) ∧
    (∫ r in a..b, abRadialKinetic ν u r / r ^ 2 * u r * r) =
      (∫ r in a..b, (r * deriv u r ^ 2 + ν ^ 2 * (u r ^ 2 / r))) ∧
    0 ≤ ∫ r in a..b, abRadialKinetic ν u r / r ^ 2 * u r * r := by
  obtain ⟨hud, hu2d, huc, hu1c, hu2c⟩ := abC2_derivs hu
  obtain ⟨hvd, hv2d, hvc, hv1c, hv2c⟩ := abC2_derivs hv
  have hpos : ∀ r ∈ uIcc a b, 0 < r := fun r hr => by
    rw [uIcc_of_le hab] at hr; exact lt_of_lt_of_le ha hr.1
  have hKu : Continuous (abRadialKinetic ν u) := by unfold abRadialKinetic; fun_prop
  have hKv : Continuous (abRadialKinetic ν v) := by unfold abRadialKinetic; fun_prop
  have hdiv : ∀ {K : ℝ → ℝ}, Continuous K → ContinuousOn (fun r => K r / r ^ 2) (uIcc a b) :=
    fun hK => hK.continuousOn.div (continuous_pow 2).continuousOn
      fun r hr => pow_ne_zero 2 (hpos r hr).ne'
  have hX : IntervalIntegrable (fun r => abRadialKinetic ν u r / r ^ 2 * v r * r) volume a b :=
    (((hdiv hKu).mul hvc.continuousOn).mul continuousOn_id).intervalIntegrable
  have hY : IntervalIntegrable (fun r => u r * (abRadialKinetic ν v r / r ^ 2) * r) volume a b :=
    ((huc.continuousOn.mul (hdiv hKv)).mul continuousOn_id).intervalIntegrable
  have hX' : IntervalIntegrable (fun r => abRadialKinetic ν u r / r ^ 2 * u r * r) volume a b :=
    (((hdiv hKu).mul huc.continuousOn).mul continuousOn_id).intervalIntegrable
  have hE : IntervalIntegrable (fun r => r * deriv u r ^ 2 + ν ^ 2 * (u r ^ 2 / r)) volume a b :=
    ((continuousOn_id.mul (hu1c.continuousOn.pow 2)).add (continuousOn_const.mul
      ((huc.continuousOn.pow 2).div continuousOn_id fun r hr => (hpos r hr).ne'))).intervalIntegrable
  -- Lagrange identity
  have hW : ∀ r ∈ uIcc a b, HasDerivAt (fun x => -(x * (deriv u x * v x - u x * deriv v x)))
      (abRadialKinetic ν u r / r ^ 2 * v r * r - u r * (abRadialKinetic ν v r / r ^ 2) * r) r := by
    intro r hr
    have hr0 := (hpos r hr).ne'
    have h := ((hasDerivAt_id' r).mul (((hu2d r).mul (hvd r)).sub ((hud r).mul (hv2d r)))).neg
    convert h using 1
    simp only [Pi.mul_apply, Pi.sub_apply]
    unfold abRadialKinetic
    field_simp
    ring
  have hP : ∀ r ∈ uIcc a b, HasDerivAt (fun x => -(x * deriv u x * u x))
      (abRadialKinetic ν u r / r ^ 2 * u r * r - (r * deriv u r ^ 2 + ν ^ 2 * (u r ^ 2 / r))) r := by
    intro r hr
    have hr0 := (hpos r hr).ne'
    have h := (((hasDerivAt_id' r).mul (hu2d r)).mul (hud r)).neg
    convert h using 1
    simp only [Pi.mul_apply]
    unfold abRadialKinetic
    field_simp
    ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hW (hX.sub hY)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hP (hX'.sub hE)
  rw [intervalIntegral.integral_sub hX hY] at h1
  rw [intervalIntegral.integral_sub hX' hE] at h2
  simp only [hua, hub, hva, hvb, mul_zero, zero_mul, sub_zero, neg_zero] at h1 h2
  refine ⟨by linarith, by linarith, ?_⟩
  have h3 : 0 ≤ ∫ r in a..b, (r * deriv u r ^ 2 + ν ^ 2 * (u r ^ 2 / r)) :=
    intervalIntegral.integral_nonneg hab fun r hr => by
      have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
      positivity
  linarith

end Coelestis.AdvancedQuantum
