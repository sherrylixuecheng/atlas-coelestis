import Coelestis.AMOPhysics.FanoUnboundedCauchy
import Coelestis.AMOPhysics.FanoProfile

/-!
# AM-28 · Driven Fano response on an unbounded continuum

A real discrete state couples to a measurable continuum containing a
symmetric neighborhood of the observation energy. The three spectral
densities are integrable on the continuum. The core self-energy and
mixed-drive principal values are supplied; separated tails contribute
ordinary real integrals to these two shifts. The positive-regulator
solution uses full-continuum Cauchy integrals. Its absorption includes
the imaginary contribution of the direct continuum density under
continuity alone.

Catalogue: AM-28. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

private noncomputable def unboundedDriveKernel (z : ℂ) (g : ℝ → ℝ) (u : ℝ) : ℂ :=
  (g u : ℂ) / (z - u)

private theorem unbounded_drive_z_sub_ne (z : ℂ) (hz : 0 < z.im) (u : ℝ) :
    z - (u : ℂ) ≠ 0 := by
  intro h
  exact hz.ne' (by simpa using congrArg Complex.im h)

private theorem unbounded_drive_integrable_kernel (Ω : Set ℝ) (z : ℂ) (hz : 0 < z.im)
    (g : ℝ → ℝ) (hg : Continuous g) (hi : IntegrableOn g Ω) :
    IntegrableOn (unboundedDriveKernel z g) Ω := by
  have hcont : Continuous (unboundedDriveKernel z g) :=
    (Complex.continuous_ofReal.comp hg).div (continuous_const.sub Complex.continuous_ofReal)
      (unbounded_drive_z_sub_ne z hz)
  refine (hi.norm.div_const z.im).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u => ?_))
  have hden : z.im ≤ ‖z - (u : ℂ)‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos hz] using
      Complex.abs_im_le_norm (z - (u : ℂ))
  rw [unboundedDriveKernel, norm_div, Complex.norm_real]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hz hden

private theorem unbounded_response_algebra (P κ X Γ s : ℝ) (hΓ : 0 < Γ) (hκ : κ ≠ 0)
    (hs : s * Γ = κ ^ 2) :
    s - ((((P : ℂ) - (κ : ℂ) * I) ^ 2 / ((X : ℂ) + (Γ : ℂ) * I)).im) =
      s * fanoProfile (P / κ) (X / Γ) := by
  have hs' : s = κ ^ 2 / Γ := by field_simp; linarith
  subst s
  have hnorm : X ^ 2 + Γ ^ 2 ≠ 0 := by positivity
  unfold fanoProfile
  simp only [Complex.sub_im, Complex.div_im, Complex.normSq_apply, sq,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

/-- Driven solutions on the full continuum and the two absorption regimes
at positive on-shell half-width. -/
theorem fano_unbounded_conditional_pv_response (E d x D Scc Sct : ℝ) (Ω : Set ℝ)
    (c τ : ℝ → ℝ) (hD : 0 < D) (hΩ : MeasurableSet Ω)
    (hcore : Ioc (x - D) (x + D) ⊆ Ω) (hc : Continuous c) (hτ : Continuous τ)
    (hcx : c x ≠ 0)
    (hc2 : IntegrableOn (fun u => c u ^ 2) Ω) (hct : IntegrableOn (fun u => c u * τ u) Ω)
    (ht2 : IntegrableOn (fun u => τ u ^ 2) Ω)
    (hscc : fanoFiniteBandPV (x - D) (x + D) x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV (x - D) (x + D) x (fun u => c u * τ u) Sct) :
    let T := Ω \ Ioc (x - D) (x + D)
    let Δ := Scc + ∫ u in T, c u ^ 2 / (x - u)
    let Γ := Real.pi * c x ^ 2
    let P := d + (Sct + ∫ u in T, c u * τ u / (x - u))
    let X := x - E - Δ
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in Ω, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      (τ x ≠ 0 →
        Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in Ω, (τ u : ℂ) * ψ r u).im) /
          (Real.pi * τ x ^ 2)) (𝓝[>] 0)
          (𝓝 (fanoProfile (P / (Real.pi * c x * τ x)) (X / Γ)))) ∧
      (τ x = 0 →
        Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in Ω, (τ u : ℂ) * ψ r u).im))
          (𝓝[>] 0) (𝓝 (P ^ 2 * Γ / (X ^ 2 + Γ ^ 2)))) := by
  intro T Δ Γ P X
  let z (r : ℝ) : ℂ := (x : ℂ) + (r : ℂ) * I
  let C (g : ℝ → ℝ) (r : ℝ) : ℂ := ∫ u in Ω, unboundedDriveKernel (z r) g u
  let N (r : ℝ) : ℂ := d + C (fun u => c u * τ u) r
  let H (r : ℝ) : ℂ := z r - E - C (fun u => c u ^ 2) r
  let A (r : ℝ) : ℂ := N r / H r
  let ψ (r u : ℝ) : ℂ := ((c u : ℂ) * A r + τ u) / (z r - u)
  let κ := Real.pi * (c x * τ x)
  let s := Real.pi * τ x ^ 2
  let n₀ : ℂ := (P : ℂ) - (κ : ℂ) * I
  let h₀ : ℂ := (X : ℂ) + (Γ : ℂ) * I
  have hz (r : ℝ) : (z r).im = r := by simp [z]
  have hInt (r : ℝ) (hr : 0 < r) (g : ℝ → ℝ) (hg : Continuous g)
      (hi : IntegrableOn g Ω) :
      IntegrableOn (unboundedDriveKernel (z r) g) Ω :=
    unbounded_drive_integrable_kernel Ω (z r) (by rwa [hz]) g hg hi
  have hnegC (r : ℝ) (hr : 0 < r) : (C (fun u => c u ^ 2) r).im ≤ 0 := by
    change Complex.imCLM (∫ u in Ω, unboundedDriveKernel (z r) (fun u => c u ^ 2) u) ≤ 0
    have hccI : Integrable (unboundedDriveKernel (z r) (fun u => c u ^ 2)) (volume.restrict Ω) :=
      hInt r hr (fun u => c u ^ 2) (hc.pow 2) hc2
    rw [← Complex.imCLM.integral_comp_comm hccI]
    refine integral_nonpos (fun u => ?_)
    simp only [Complex.imCLM_apply, unboundedDriveKernel, Complex.div_im, Complex.sub_im,
      Complex.ofReal_im, Complex.ofReal_re, hz, sub_zero, zero_mul, zero_div, zero_sub]
    exact neg_nonpos.mpr
      (div_nonneg (mul_nonneg (sq_nonneg _) hr.le) (Complex.normSq_nonneg _))
  have hHne (r : ℝ) (hr : 0 < r) : H r ≠ 0 := by
    have him : 0 < (H r).im := by
      simpa only [H, Complex.sub_im, Complex.ofReal_im, sub_zero, hz] using
        sub_pos.mpr ((hnegC r hr).trans_lt hr)
    exact ne_of_apply_ne Complex.im (by simpa using him.ne')
  have hprod (r : ℝ) (hr : 0 < r) (f : ℝ → ℝ) (hf : Continuous f)
      (hfc : IntegrableOn (fun u => c u * f u) Ω)
      (hfτ : IntegrableOn (fun u => f u * τ u) Ω) :
      (∫ u in Ω, (f u : ℂ) * ψ r u) =
        A r * C (fun u => c u * f u) r + C (fun u => f u * τ u) r := by
    unfold C
    have hcI : Integrable (unboundedDriveKernel (z r) (fun u => c u * f u)) (volume.restrict Ω) :=
      hInt r hr (fun u => c u * f u) (hc.mul hf) hfc
    have hτI : Integrable (unboundedDriveKernel (z r) (fun u => f u * τ u)) (volume.restrict Ω) :=
      hInt r hr (fun u => f u * τ u) (hf.mul hτ) hfτ
    rw [← integral_const_mul, ← integral_add (hcI.const_mul (A r)) hτI]
    apply integral_congr_ae
    filter_upwards with u
    simp only [ψ, unboundedDriveKernel]
    push_cast
    ring
  have hcprod (r : ℝ) (hr : 0 < r) :
      (∫ u in Ω, (c u : ℂ) * ψ r u) = A r * C (fun u => c u ^ 2) r +
        C (fun u => c u * τ u) r := by
    simpa only [sq] using hprod r hr c hc (by simpa only [sq] using hc2) hct
  have hτprod (r : ℝ) (hr : 0 < r) :
      (∫ u in Ω, (τ u : ℂ) * ψ r u) = A r * C (fun u => c u * τ u) r +
        C (fun u => τ u ^ 2) r := by
    simpa only [sq] using hprod r hr τ hτ hct (by simpa only [sq] using ht2)
  have hsol (r : ℝ) (hr : 0 < r) : Continuous (ψ r) ∧
      (z r - E) * A r - (∫ u in Ω, (c u : ℂ) * ψ r u) = d ∧
      ∀ u : ℝ, (z r - u) * ψ r u = (c u : ℂ) * A r + τ u := by
    have hzn := unbounded_drive_z_sub_ne (z r) (by rwa [hz] : 0 < (z r).im)
    refine ⟨(((Complex.continuous_ofReal.comp hc).mul continuous_const).add
        (Complex.continuous_ofReal.comp hτ)).div
        (continuous_const.sub Complex.continuous_ofReal) hzn, ?_, ?_⟩
    · rw [hcprod r hr]
      have hAH : A r * H r = N r := div_mul_cancel₀ _ (hHne r hr)
      dsimp only [H, N] at hAH
      linear_combination hAH
    · intro u
      exact mul_div_cancel₀ _ (hzn u)
  have ha : x - D < x := by linarith
  have hb : x < x + D := by linarith
  have hCcc : Tendsto (C (fun u => c u ^ 2)) (𝓝[>] 0)
      (𝓝 ((Δ : ℂ) - (Γ : ℂ) * I)) := by
    simpa only [C, z, unboundedDriveKernel, Δ, T, Γ] using
      fano_unbounded_cauchy_boundary (x - D) (x + D) x Scc Ω
        (fun u => c u ^ 2) ha hb hΩ hcore (hc.pow 2) (hc2.mono_set sdiff_subset) hscc
  have hCct := fano_unbounded_cauchy_boundary (x - D) (x + D) x Sct Ω
    (fun u => c u * τ u) ha hb hΩ hcore (hc.mul hτ) (hct.mono_set sdiff_subset) hsct
  have hCtt : Tendsto (fun r => -(C (fun u => τ u ^ 2) r).im) (𝓝[>] 0) (𝓝 s) := by
    simpa only [C, z, unboundedDriveKernel, s] using fano_unbounded_cauchy_imag_limit
      x D Ω (fun u => τ u ^ 2) hD hΩ hcore (hτ.pow 2) (ht2.mono_set sdiff_subset)
  have hzlim : Tendsto z (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hzcont : Continuous z :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    simpa [z] using (hzcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hHlim : Tendsto H (𝓝[>] 0) (𝓝 h₀) := by
    have h := (hzlim.sub_const (E : ℂ)).sub hCcc
    have heq : (x : ℂ) - E - ((Δ : ℂ) - (Γ : ℂ) * I) = h₀ := by
      dsimp only [h₀, X]
      push_cast
      ring
    rwa [heq] at h
  have hNlim : Tendsto N (𝓝[>] 0) (𝓝 n₀) := by
    have h := (tendsto_const_nhds (x := (d : ℂ))).add hCct
    have heq : (d : ℂ) +
        (((Sct + ∫ u in T, c u * τ u / (x - u) : ℝ) : ℂ) - (κ : ℂ) * I) = n₀ := by
      dsimp only [n₀, P]
      push_cast
      ring
    rw [heq] at h
    exact h
  have hΓ : 0 < Γ := mul_pos Real.pi_pos (sq_pos_of_ne_zero hcx)
  have hh₀ : h₀ ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    exact hΓ.ne' (by simpa [h₀, Complex.mul_im] using hi)
  have hPole : Tendsto (fun r => N r * A r) (𝓝[>] 0) (𝓝 (n₀ ^ 2 / h₀)) := by
    have hA : Tendsto A (𝓝[>] 0) (𝓝 (n₀ / h₀)) := by
      change Tendsto (N / H) (𝓝[>] 0) (𝓝 (n₀ / h₀))
      exact hNlim.div hHlim hh₀
    rw [show n₀ ^ 2 / h₀ = n₀ * (n₀ / h₀) by ring]
    exact hNlim.mul hA
  have hRaw : Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in Ω, (τ u : ℂ) * ψ r u).im))
      (𝓝[>] 0) (𝓝 (s - (n₀ ^ 2 / h₀).im)) := by
    have hPoleIm := ((Complex.continuous_im.tendsto _).comp hPole).neg
    have hsum := hPoleIm.add hCtt
    rw [show -(n₀ ^ 2 / h₀).im + s = s - (n₀ ^ 2 / h₀).im by ring] at hsum
    apply hsum.congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have heq : N r * A r + C (fun u => τ u ^ 2) r =
        (d : ℂ) * A r + ∫ u in Ω, (τ u : ℂ) * ψ r u := by
      rw [hτprod r hr]
      dsimp only [N]
      ring
    change -(N r * A r).im + -(C (fun u => τ u ^ 2) r).im = _
    rw [← heq, Complex.add_im]
    ring
  refine ⟨A, ψ, hsol, ?_, ?_⟩
  · intro hτx
    have hs : 0 < s := mul_pos Real.pi_pos (sq_pos_of_ne_zero hτx)
    have hκ : κ ≠ 0 := mul_ne_zero Real.pi_ne_zero (mul_ne_zero hcx hτx)
    have hrel : s * Γ = κ ^ 2 := by dsimp [s, Γ, κ]; ring
    have heq : s - (n₀ ^ 2 / h₀).im = s * fanoProfile (P / κ) (X / Γ) :=
      unbounded_response_algebra P κ X Γ s hΓ hκ hrel
    rw [heq] at hRaw
    simpa only [s, κ, ← mul_assoc, mul_div_cancel_left₀ _ hs.ne'] using hRaw.div_const s
  · intro hτx
    have heq : s - (n₀ ^ 2 / h₀).im = P ^ 2 * Γ / (X ^ 2 + Γ ^ 2) := by
      simp only [s, κ, n₀, h₀, hτx, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Complex.ofReal_zero, zero_mul, sub_zero, zero_sub, Complex.div_im, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, add_zero, zero_add, sq,
        zero_div, zero_sub, neg_neg]
    rwa [heq] at hRaw

end Coelestis.AMOPhysics
