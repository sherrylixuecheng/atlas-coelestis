import Mathlib

/-!
# QD-11 · The geometric π obstruction

A differentiable path on a real Hilbert sphere needs at least π of
integrated speed to connect antipodes. Regularize its angle to the
initial vector by multiplying the scalar overlap by k<1 before applying
arccos. The tangent condition bounds the derivative of this angle even
near either pole. The result supplies the geometric step of the Magnus
logarithm criterion. The bound on normalized dynamical paths and the
analytic logarithm of the coupling-dependent evolution require further
arguments.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Coelestis.QuantumDynamics

/-- An antipodal unit-sphere path has length at least π. -/
theorem magnus_antipodal_path_length {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q dq : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivAt q (dq t) t)
    (hUnit : ∀ t ∈ Icc 0 T, ‖q t‖ = 1)
    (hTangent : ∀ t ∈ Icc 0 T, ⟪q t, dq t⟫_ℝ = 0)
    (hContinuous : ContinuousOn dq (Icc 0 T))
    (hOpposite : q T = -q 0) :
    Real.pi ≤ ∫ t in 0..T, ‖dq t‖ := by
  let p := q 0
  let w : ℝ → ℝ := fun t => ⟪p, q t⟫_ℝ
  let dw : ℝ → ℝ := fun t => ⟪p, dq t⟫_ℝ
  have hp : ‖p‖ = 1 := hUnit 0 ⟨le_rfl, hT⟩
  have hwAbs (t : ℝ) (ht : t ∈ Icc 0 T) : |w t| ≤ 1 := by
    simpa [w, hp, hUnit t ht] using abs_real_inner_le_norm p (q t)
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt w (dw t) t := by
    simpa [w, dw] using HasDerivAt.inner ℝ (hasDerivAt_const t p) (hDeriv t ht)
  have hW : ContinuousOn w (Icc 0 T) := fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hDW : ContinuousOn dw (Icc 0 T) := continuousOn_const.inner hContinuous
  have hW0 : w 0 = 1 := by
    change ⟪p, p⟫_ℝ = 1
    simp [hp]
  have hWT : w T = -1 := by
    unfold w
    rw [hOpposite]
    change ⟪p, -p⟫_ℝ = -1
    simp [hp]
  have hBound (k : ℝ) (hk : k ∈ Ioo 0 1) :
      Real.arccos (-k) - Real.arccos k ≤ ∫ t in 0..T, ‖dq t‖ := by
    let r : ℝ → ℝ := fun t => Real.sqrt (1 - (k * w t) ^ 2)
    let θ : ℝ → ℝ := fun t => Real.arccos (k * w t)
    let dθ : ℝ → ℝ := fun t => -(k * dw t) / r t
    have hAbs (t : ℝ) (ht : t ∈ Icc 0 T) : |k * w t| < 1 := by
      rw [abs_mul, abs_of_pos hk.1]
      have h := mul_le_mul_of_nonneg_left (hwAbs t ht) hk.1.le
      linarith [hk.2]
    have hPos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < r t := by
      have h := abs_lt.mp (hAbs t ht)
      apply Real.sqrt_pos.2
      nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith : 0 < 1 + k * w t)]
    have hθ (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt θ (dθ t) t := by
      have h := abs_lt.mp (hAbs t ht)
      have hd := (Real.hasDerivAt_arccos (ne_of_gt h.1) (ne_of_lt h.2)).comp t
        ((hw t ht).const_mul k)
      change HasDerivAt θ (-(1 / r t) * (k * dw t)) t at hd
      convert hd using 1
      change -(k * dw t) / r t = -(1 / r t) * (k * dw t)
      ring
    have hdθ : ContinuousOn dθ (Icc 0 T) := by
      refine ((continuousOn_const.mul hDW).neg).div ?_ (fun t ht => (hPos t ht).ne')
      exact (continuousOn_const.sub ((continuousOn_const.mul hW).pow 2)).sqrt
    have hSpeed (t : ℝ) (ht : t ∈ Icc 0 T) : dθ t ≤ ‖dq t‖ := by
      let a := p - w t • q t
      have hLeft : ⟪a, dq t⟫_ℝ = dw t := by
        simp [a, dw, inner_sub_left, real_inner_smul_left, hTangent t ht]
      have hSquare : ‖a‖ ^ 2 = 1 - (w t) ^ 2 := by
        dsimp only [a]
        rw [norm_sub_sq_real, norm_smul, real_inner_smul_right]
        simp [hp, hUnit t ht, w, Real.norm_eq_abs, sq_abs] <;> ring
      have ha : ‖a‖ = Real.sqrt (1 - (w t) ^ 2) := by
        rw [← hSquare, Real.sqrt_sq (norm_nonneg _)]
      have hs : ‖a‖ ≤ r t := by
        rw [ha]
        apply Real.sqrt_le_sqrt
        have hk2 : k ^ 2 ≤ 1 := by
          simpa only [one_pow] using pow_le_pow_left₀ hk.1.le hk.2.le 2
        have hprod := mul_le_mul_of_nonneg_right hk2 (sq_nonneg (w t))
        rw [mul_pow]
        linarith
      have hCS := abs_real_inner_le_norm a (dq t)
      rw [hLeft] at hCS
      have hK : k * |dw t| ≤ |dw t| := by
        simpa using mul_le_mul_of_nonneg_right hk.2.le (abs_nonneg (dw t))
      have hNeg := mul_le_mul_of_nonneg_left (neg_le_abs (dw t)) hk.1.le
      have hNorm := mul_le_mul_of_nonneg_right hs (norm_nonneg (dq t))
      exact (div_le_iff₀ (hPos t ht)).2 (by
        change -(k * dw t) ≤ ‖dq t‖ * r t
        nlinarith only [hNeg.trans (hK.trans (hCS.trans hNorm))])
    have hFTC : (∫ t in 0..T, dθ t) = θ T - θ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hθ t (uIcc_of_le hT ▸ ht)) (hdθ.intervalIntegrable_of_Icc hT)
    have hI := intervalIntegral.integral_mono_on (μ := volume) hT (hdθ.intervalIntegrable_of_Icc hT)
      (hContinuous.norm.intervalIntegrable_of_Icc hT) hSpeed
    rw [hFTC] at hI
    simpa [θ, hWT, hW0] using hI
  have hLim : Tendsto (fun k : ℝ => Real.arccos (-k) - Real.arccos k)
      (𝓝[<] 1) (𝓝 Real.pi) := by
    have h : Continuous (fun k : ℝ => Real.arccos (-k) - Real.arccos k) :=
      (Real.continuous_arccos.comp continuous_neg).sub Real.continuous_arccos
    have hc : ContinuousWithinAt (fun k : ℝ => Real.arccos (-k) - Real.arccos k)
        (Iio 1) 1 := h.continuousWithinAt
    simpa using hc.tendsto
  have hNear : ∀ᶠ k : ℝ in 𝓝[<] 1, k ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  exact le_of_tendsto hLim (hNear.mono hBound)

end Coelestis.QuantumDynamics
