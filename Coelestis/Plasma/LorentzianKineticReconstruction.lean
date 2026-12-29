import Coelestis.Plasma.LorentzianKineticVolterra
import Coelestis.Plasma.LorentzianVolterraSolvability

/-!
# PL-08 · Existence of the self-consistent kinetic mode about a Lorentzian equilibrium

**Theory.** Linearized Vlasov–Poisson for one spatial Fourier mode k about a homogeneous
equilibrium F₀: ∂ₜf̂ + i k v f̂ = −(ω²/(i k)) ρ̂(t) F₀′(v) with ρ̂(t) = ∫ f̂(t, v) dv (repulsive
Poisson coupling, plasma frequency ω). This module constructs the kinetic solution for an
arbitrary initial mode, completing the reduction to the density Volterra equation (PL-62) and
its solvability (PL-68).

**Setting and assumptions.** Normalized Lorentzian equilibrium of width w > 0
(`lorentzianEquilibriumDerivative`), nonzero real wave number k, real ω, and an integrable
initial mode f₀ : ℝ → ℂ (no further regularity or decay).

**Results.**
* `lorentzianKineticMode_hasDerivAt`: for any continuous density history ρ, the Duhamel
  formula `lorentzianKineticMode` solves the forced streaming equation at every (t, v).
* `lorentzianKineticMode_density`: for t ≥ 0 its velocity integral is the free-streaming density
  plus the memory term ∫₀ᵗ −ω²(t−s)e^{−w|k|(t−s)} ρ(s) ds.
* `lorentzian_kinetic_mode_exists` (headline): every integrable initial mode is the initial
  value of a classical self-consistent solution f̂ of the linearized Vlasov–Poisson mode
  equation for all t ≥ 0, with continuous density on [0, ∞) obeying the density Volterra law.

**Proof sketch.** Take ρ to be the continuous solution of the Volterra equation with forcing
the (continuous) free-streaming density (PL-68). The Duhamel formula is differentiable by the
fundamental theorem of calculus. Fubini and the Lorentzian memory kernel (PL-08 memory module)
give its velocity integral; the Volterra equation identifies it with ρ.

**Not covered.** Uniqueness of the kinetic solution among all classical modes (PL-62 plus PL-68
give uniqueness of the density only under the integrability hypotheses of PL-62), the
nonlinear problem, general (non-Lorentzian) equilibria, and the Landau-damping rate for general
initial data (cf. the counterexample in PL-61).

Catalogue id: PL-08. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Coelestis.Elasticity
open scoped Topology

namespace Coelestis.Plasma

/-- Duhamel reconstruction of the kinetic Fourier mode from its initial value f₀ and a
density history ρ. -/
noncomputable def lorentzianKineticMode (f₀ ρ : ℝ → ℂ) (w k ω t v : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * f₀ v +
    ∫ s in (0 : ℝ)..t, Complex.exp (-(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ)) *
      ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * ρ s * lorentzianEquilibriumDerivative w v)

/-- Derivative of the integrating-factor form of a forced linear scalar ODE. -/
private theorem duhamel_factor_hasDerivAt (α c : ℂ) (S : ℝ → ℂ) (hS : Continuous S) (t : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (α * r) *
        (c + ∫ s in (0 : ℝ)..r, Complex.exp (-α * s) * S s))
      (S t + α * (Complex.exp (α * t) *
        (c + ∫ s in (0 : ℝ)..t, Complex.exp (-α * s) * S s))) t := by
  have hcont : Continuous (fun s : ℝ => Complex.exp (-α * s) * S s) := by fun_prop
  have hI := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hlin : HasDerivAt (fun r : ℝ => α * (r : ℂ)) α t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul α)
  have hE := hlin.cexp
  have hP := hE.mul ((hasDerivAt_const t c).add hI)
  apply hP.congr_deriv
  simp only [Pi.add_apply]
  have he : Complex.exp (α * t) * Complex.exp (-α * t) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  linear_combination (S t) * he

/-- The Duhamel formula at fixed velocity solves the forced streaming equation. -/
private theorem duhamel_mode_hasDerivAt (k v : ℝ) (c : ℂ) (S : ℝ → ℂ) (hS : Continuous S)
    (t : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (-(Complex.I * k * r) * (v : ℂ)) * c +
        ∫ s in (0 : ℝ)..r, Complex.exp (-(Complex.I * k * ((r - s : ℝ) : ℂ)) * (v : ℂ)) * S s)
      (S t - (Complex.I * k * (v : ℂ)) *
        (Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * c +
          ∫ s in (0 : ℝ)..t, Complex.exp (-(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ)) * S s))
      t := by
  have hfac (r : ℝ) : Complex.exp (-(Complex.I * k * r) * (v : ℂ)) * c +
        ∫ s in (0 : ℝ)..r, Complex.exp (-(Complex.I * k * ((r - s : ℝ) : ℂ)) * (v : ℂ)) * S s =
      Complex.exp (-(Complex.I * k * v) * r) *
        (c + ∫ s in (0 : ℝ)..r, Complex.exp (-(-(Complex.I * k * v)) * s) * S s) := by
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    refine congrArg₂ (· + ·) ?_ (intervalIntegral.integral_congr fun s _ => ?_)
    · rw [show -(Complex.I * k * (r : ℂ)) * (v : ℂ) = -(Complex.I * k * v) * r by ring]
    · have hexp : -(Complex.I * k * ((r - s : ℝ) : ℂ)) * (v : ℂ) =
          -(Complex.I * k * v) * r + -(-(Complex.I * k * v)) * s := by
        push_cast
        ring
      rw [hexp, Complex.exp_add, mul_assoc]
  rw [show (fun r : ℝ => Complex.exp (-(Complex.I * k * r) * (v : ℂ)) * c +
        ∫ s in (0 : ℝ)..r, Complex.exp (-(Complex.I * k * ((r - s : ℝ) : ℂ)) * (v : ℂ)) * S s) =
      fun r : ℝ => Complex.exp (-(Complex.I * k * v) * r) *
        (c + ∫ s in (0 : ℝ)..r, Complex.exp (-(-(Complex.I * k * v)) * s) * S s) from
    funext hfac, hfac t]
  apply (duhamel_factor_hasDerivAt (-(Complex.I * k * v)) c S hS t).congr_deriv
  ring

/-- The Duhamel mode solves the forced streaming equation for every continuous density
history, at every time and velocity. -/
theorem lorentzianKineticMode_hasDerivAt (f₀ ρ : ℝ → ℂ) (w k ω : ℝ) (hρ : Continuous ρ)
    (t v : ℝ) :
    HasDerivAt (fun r => lorentzianKineticMode f₀ ρ w k ω r v)
      ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * ρ t * lorentzianEquilibriumDerivative w v -
        (Complex.I * k * (v : ℂ)) * lorentzianKineticMode f₀ ρ w k ω t v) t := by
  have hS : Continuous (fun s : ℝ =>
      (-(ω : ℂ) ^ 2 / (Complex.I * k)) * ρ s * lorentzianEquilibriumDerivative w v) := by
    fun_prop
  exact duhamel_mode_hasDerivAt k v (f₀ v) _ hS t

/-- The velocity derivative of the normalized Lorentzian is continuous and integrable. -/
theorem lorentzianEquilibriumDerivative_continuous_integrable (w : ℝ) (hw : 0 < w) :
    Continuous (lorentzianEquilibriumDerivative w) ∧
      Integrable (lorentzianEquilibriumDerivative w) := by
  have hden (v : ℝ) : 0 < w ^ 2 + v ^ 2 := by positivity
  have hcontdf : Continuous (lorentzianEquilibriumDerivative w) := by
    have hc : Continuous (fun v : ℝ => w ^ 2 + v ^ 2) := continuous_const.add (continuous_id.pow 2)
    have h₁ : Continuous (fun v : ℝ => w / (Real.pi * (w ^ 2 + v ^ 2))) :=
      continuous_const.div (continuous_const.mul hc)
        (fun v => mul_ne_zero Real.pi_ne_zero (hden v).ne')
    have h₂ : Continuous (fun v : ℝ => -2 * v / (w ^ 2 + v ^ 2)) :=
      (continuous_const.mul continuous_id).div hc (fun v => (hden v).ne')
    exact Complex.continuous_ofReal.comp (h₁.mul h₂)
  have hLor : Integrable (pnLorentzianSlope w) := by
    have h := (integrable_inv_one_add_mul_sq (b := w⁻¹) (inv_ne_zero hw.ne')).const_mul
      ((Real.pi * w)⁻¹)
    apply (h.ofReal (𝕜 := ℂ)).congr
    filter_upwards with v
    unfold pnLorentzianSlope
    congr 1
    have hD : Real.pi * (w ^ 2 + v ^ 2) ≠ 0 := by positivity
    apply (eq_div_iff hD).2
    field_simp [hw.ne', Real.pi_ne_zero]
  refine ⟨hcontdf, ?_⟩
  apply (hLor.norm.mul_const w⁻¹).mono' hcontdf.aestronglyMeasurable
  refine Eventually.of_forall fun v => ?_
  have hr : |-2 * v / (w ^ 2 + v ^ 2)| ≤ w⁻¹ := by
    rw [abs_div, abs_mul, abs_of_pos (hden v), div_le_iff₀ (hden v),
      ← div_eq_inv_mul, le_div_iff₀ hw]
    norm_num
    nlinarith [sq_nonneg (|v| - w), sq_abs v]
  change ‖lorentzianEquilibriumDerivative w v‖ ≤ ‖pnLorentzianSlope w v‖ * w⁻¹
  unfold pnLorentzianSlope lorentzianEquilibriumDerivative
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)

/-- For t ≥ 0 the density of the Duhamel mode is the free-streaming density plus the
Lorentzian memory term of the density history. -/
theorem lorentzianKineticMode_density (f₀ ρ : ℝ → ℂ) (w k ω t : ℝ) (hw : 0 < w) (hk : k ≠ 0)
    (ht : 0 ≤ t) (hf₀ : Integrable f₀) (hρ : Continuous ρ) :
    (∫ v : ℝ, lorentzianKineticMode f₀ ρ w k ω t v) = lorentzianFreeDensity f₀ k t +
      ∫ s in (0 : ℝ)..t, ((-(ω : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
        (Real.exp (-(w * |k|) * (t - s)) : ℂ)) * ρ s := by
  obtain ⟨hcG, hG⟩ := lorentzianEquilibriumDerivative_continuous_integrable w hw
  let q : ℂ := -(ω : ℂ) ^ 2 / (Complex.I * k)
  let F : ℝ → ℝ → ℂ := fun s v =>
    Complex.exp (-(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ)) *
      (q * ρ s * lorentzianEquilibriumDerivative w v)
  have hW (x y : ℝ) : ‖Complex.exp (-(Complex.I * k * (x : ℂ)) * (y : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hProd : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc 0 t)).prod volume) := by
    have hρi : Integrable (fun s => ‖ρ s‖) (volume.restrict (uIoc 0 t)) :=
      (hρ.norm.integrableOn_uIcc (a := 0) (b := t)).mono_set uIoc_subset_uIcc
    have hgi : Integrable (fun v => ‖q * lorentzianEquilibriumDerivative w v‖) :=
      (hG.const_mul q).norm
    have hb := hρi.mul_prod hgi
    have hcF : Continuous (Function.uncurry F) := by
      simp only [F]
      fun_prop
    refine hb.mono' hcF.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, F]
    rw [norm_mul, hW, one_mul,
      show q * ρ p.1 * lorentzianEquilibriumDerivative w p.2 =
        ρ p.1 * (q * lorentzianEquilibriumDerivative w p.2) by ring, norm_mul]
  have hFree : Integrable (fun v : ℝ =>
      Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * f₀ v) := by
    refine hf₀.norm.mono' ((by fun_prop : Continuous fun v : ℝ =>
      Complex.exp (-(Complex.I * k * t) * (v : ℂ))).aestronglyMeasurable.mul
        hf₀.aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
    rw [norm_mul, hW, one_mul]
  have hTime : Integrable (fun v : ℝ => ∫ s in (0 : ℝ)..t, F s v) := by
    have h := hProd.integral_prod_right
    simpa only [Function.uncurry, intervalIntegral.integral_of_le ht,
      uIoc_of_le ht] using h
  calc
    (∫ v : ℝ, lorentzianKineticMode f₀ ρ w k ω t v) = lorentzianFreeDensity f₀ k t +
        ∫ v : ℝ, ∫ s in (0 : ℝ)..t, F s v := by
      unfold lorentzianFreeDensity
      rw [← integral_add hFree hTime]
      rfl
    _ = lorentzianFreeDensity f₀ k t + ∫ s in (0 : ℝ)..t, ∫ v : ℝ, F s v := by
      rw [intervalIntegral_integral_swap hProd]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hComm (v : ℝ) : F s v =
          ρ s * (q * (Complex.exp (-(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ)) *
            lorentzianEquilibriumDerivative w v)) := by
        unfold F
        ring
      simp_rw [hComm, MeasureTheory.integral_const_mul]
      rw [lorentzian_equilibrium_kinetic_memory w k (t - s) ω hw hk hts]
      ring

/-- The free-streaming density of an integrable initial mode is continuous in time. -/
theorem lorentzianFreeDensity_continuous (f₀ : ℝ → ℂ) (k : ℝ) (hf₀ : Integrable f₀) :
    Continuous (lorentzianFreeDensity f₀ k) := by
  unfold lorentzianFreeDensity
  refine continuous_of_dominated (bound := fun v => ‖f₀ v‖)
    (fun t => ((by fun_prop : Continuous fun v : ℝ =>
      Complex.exp (-(Complex.I * k * t) * (v : ℂ))).aestronglyMeasurable.mul
        hf₀.aestronglyMeasurable))
    (fun t => Eventually.of_forall fun v => ?_) hf₀.norm
    (Eventually.of_forall fun v => by fun_prop)
  rw [norm_mul]
  have h1 : ‖Complex.exp (-(Complex.I * k * t) * (v : ℂ))‖ = 1 := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [h1, one_mul]

/-- **PL-08 (existence of the kinetic mode).** For the normalized Lorentzian equilibrium of
width w > 0 and a nonzero wave number k, every integrable initial Fourier mode f₀ is the
initial value of a classical solution of the self-consistent linearized Vlasov–Poisson mode
equation ∂ₜf + i k v f = −(ω²/(i k)) (∫ f dv) F₀′(v) for all t ≥ 0, whose density is
continuous on [0, ∞) and obeys the density Volterra law. -/
theorem lorentzian_kinetic_mode_exists (f₀ : ℝ → ℂ) (w k ω : ℝ) (hw : 0 < w) (hk : k ≠ 0)
    (hf₀ : Integrable f₀) :
    ∃ f : ℝ → ℝ → ℂ, (∀ v, f 0 v = f₀ v) ∧
      ContinuousOn (fun s => ∫ v : ℝ, f s v) (Ici 0) ∧
      (∀ v : ℝ, ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
            lorentzianEquilibriumDerivative w v -
          (Complex.I * k * (v : ℂ)) * f s v) s) ∧
      (∀ t : ℝ, 0 ≤ t → (∫ v : ℝ, f t v) = lorentzianFreeDensity f₀ k t +
        ∫ s in (0 : ℝ)..t, ((-(ω : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
          (Real.exp (-(w * |k|) * (t - s)) : ℂ)) * (∫ v : ℝ, f s v)) := by
  obtain ⟨ρ, hρc, hρV, -⟩ := lorentzian_volterra_solvability (lorentzianFreeDensity f₀ k)
    (w * |k|) ω (lorentzianFreeDensity_continuous f₀ k hf₀)
  have hdens (t : ℝ) (ht : 0 ≤ t) :
      (∫ v : ℝ, lorentzianKineticMode f₀ ρ w k ω t v) = ρ t := by
    rw [lorentzianKineticMode_density f₀ ρ w k ω t hw hk ht hf₀ hρc, hρV t ht]
  refine ⟨lorentzianKineticMode f₀ ρ w k ω, fun v => ?_, ?_, fun v s hs => ?_, fun t ht => ?_⟩
  · simp [lorentzianKineticMode]
  · exact hρc.continuousOn.congr fun s hs => hdens s hs
  · rw [hdens s hs]
    exact lorentzianKineticMode_hasDerivAt f₀ ρ w k ω hρc s v
  · rw [lorentzianKineticMode_density f₀ ρ w k ω t hw hk ht hf₀ hρc]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp only
    rw [hdens s hs.1]

end Coelestis.Plasma
