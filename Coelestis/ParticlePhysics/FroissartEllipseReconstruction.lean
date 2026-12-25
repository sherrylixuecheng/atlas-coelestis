import Coelestis.ParticlePhysics.FroissartEllipseChebyshev
import Mathlib.Analysis.Fourier.AddCircle

/-!
# PP-21 · Chebyshev reconstruction from ellipse analyticity

A complex amplitude analytic near the Joukowski image of the closed annulus
has a continuous cosine pullback on the circle. Its nonnegative Fourier
modes agree with the angular contour modes. Reflection identifies the
negative modes, so the geometric estimate implies absolute summability of
the full Fourier series. Pair opposite frequencies and take the real part
to reconstruct the absorptive profile by its Chebyshev series. The resulting
Legendre decay is conditional on the ellipse analyticity and boundary cap.
A field-theoretic proof of those inputs, the sharp cross-section coefficient,
and the Pomeranchuk theorem remain beyond this statement.
-/

set_option autoImplicit false
open Complex Function Metric Set
open Polynomial.Chebyshev

namespace Coelestis.ParticlePhysics

local instance instFactZeroLtTwoPiFroissart : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem ellipse_unit_image (t : ℝ) :
    froissartJoukowski (circleMap 0 1 t) = (Real.cos t : ℂ) := by
  have hCircle : circleMap (0 : ℂ) 1 t = Complex.exp ((t : ℂ) * Complex.I) := by
    simp [circleMap]
  rw [froissartJoukowski, hCircle, ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos,
    ← Complex.ofReal_cos]
  ring

private theorem ellipse_interval_subset {R : ℝ} (hR : 1 ≤ R) :
    MapsTo ((↑) : ℝ → ℂ) (Icc (-1 : ℝ) 1)
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)) := by
  intro x hx
  let t := Real.arccos x
  have hNorm : ‖circleMap (0 : ℂ) 1 t‖ = 1 := by simp [norm_circleMap_zero]
  refine ⟨circleMap 0 1 t, ?_, ?_⟩
  · simp [mem_closedBall, mem_ball, dist_zero_right, hNorm, hR]
  · rw [ellipse_unit_image, Real.cos_arccos hx.1 hx.2]

private theorem ellipse_fourier_phase (k : ℤ) (t : ℝ) :
    AddCircle.fourier k (t : AddCircle (2 * Real.pi)) =
      Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ] <;> ring

private theorem ellipse_int_period (k : ℤ) :
    Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem ellipse_fourier_integral
    (f : ℂ → ℂ) (G : C(AddCircle (2 * Real.pi), ℂ))
    (hG : ∀ t : ℝ, G (t : AddCircle (2 * Real.pi)) = f (Real.cos t : ℂ))
    (k : ℤ) :
    AddCircle.fourierCoeff G k =
      (∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) * f (Real.cos t : ℂ)) /
        (2 * (Real.pi : ℂ)) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  simp_rw [ellipse_fourier_phase, Int.cast_neg, hG]
  rw [Complex.real_smul]
  push_cast
  simp only [div_eq_inv_mul, mul_one, smul_eq_mul, ← Complex.ofReal_cos]

private theorem ellipse_fourier_even
    (f : ℂ → ℂ) (G : C(AddCircle (2 * Real.pi), ℂ))
    (hG : ∀ t : ℝ, G (t : AddCircle (2 * Real.pi)) = f (Real.cos t : ℂ))
    (k : ℤ) :
    AddCircle.fourierCoeff G (-k) = AddCircle.fourierCoeff G k := by
  rw [ellipse_fourier_integral f G hG, ellipse_fourier_integral f G hG]
  apply congrArg (fun z : ℂ => z / (2 * (Real.pi : ℂ)))
  let g : ℝ → ℂ := fun t =>
    Complex.exp (-(k : ℂ) * (t : ℂ) * Complex.I) * f (Real.cos t : ℂ)
  have hReflect (t : ℝ) :
      Complex.exp (-((-k : ℤ) : ℂ) * (t : ℂ) * Complex.I) * f (Real.cos t : ℂ) =
        g (2 * Real.pi - t) := by
    dsimp [g]
    rw [Real.cos_two_pi_sub]
    push_cast
    have he : -(k : ℂ) * (2 * (Real.pi : ℂ) - (t : ℂ)) * Complex.I =
        ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          -((-k : ℤ) : ℂ) * (t : ℂ) * Complex.I := by
      push_cast
      ring
    rw [he, Complex.exp_add, ellipse_int_period, one_mul] <;> simp only [Int.cast_neg, neg_neg]
  simp_rw [hReflect]
  change (∫ t in (0 : ℝ)..2 * Real.pi, g (2 * Real.pi - t)) =
    ∫ t in (0 : ℝ)..2 * Real.pi, g t
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

/-- Ellipse analyticity and a finite contour cap determine the convergent
Chebyshev series of the real profile on the physical interval. -/
theorem froissart_chebyshev_reconstruction_of_ellipse
    (f : ℂ → ℂ) (R M : ℝ) (hR : 1 < R) (hM : 0 ≤ M)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ M)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    (f (x : ℂ)).re = ∑' n : ℕ, froissartChebyshevMode f n * (T ℝ (n : ℤ)).eval x := by
  let g : ℝ → ℂ := fun t => f (Real.cos t : ℂ)
  have hgper : Periodic g (2 * Real.pi) := fun t => by
    simp only [g, Real.cos_periodic t]
  have hg : Continuous g := by
    refine hAn.continuousOn.comp_continuous (continuous_ofReal.comp Real.continuous_cos) ?_
    intro t
    exact ellipse_interval_subset hR.le ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hgper.lift, continuous_coinduced_dom.mpr hg⟩
  have hG (t : ℝ) : G (t : AddCircle (2 * Real.pi)) = g t := by
    simp only [G, ContinuousMap.coe_mk, Periodic.lift_coe]
  let b : ℤ → ℂ := AddCircle.fourierCoeff G
  have hb (n : ℕ) : b (n : ℤ) = froissartAngularMode f n := by
    unfold b
    rw [ellipse_fourier_integral f G hG, froissartAngularMode]
    simp only [Int.cast_natCast]
  have hEven (k : ℤ) : b (-k) = b k := ellipse_fourier_even f G hG k
  let q := R⁻¹
  have hR0 : 0 < R := by linarith
  have hq : 0 ≤ q := inv_nonneg.mpr hR0.le
  have hqOne : q < 1 := by
    dsimp [q]
    rw [← one_div]
    exact (div_lt_iff₀ hR0).2 (by simpa using hR)
  have hPos : Summable (fun n : ℕ => b (n : ℤ)) := by
    refine ((hasSum_geometric_of_lt_one hq hqOne).mul_left M).summable.of_norm_bounded ?_
    intro n
    rw [hb, show q ^ n = (R ^ n)⁻¹ by exact inv_pow R n, ← div_eq_mul_inv]
    exact froissart_angular_mode_ellipse_bound f R M hR hAn hCap n
  have hB : Summable b := by
    apply Summable.of_nat_of_neg_add_one hPos
    simp only [hEven]
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hPos
  let t := Real.arccos x
  have ht : Real.cos t = x := Real.cos_arccos hx.1 hx.2
  let u : ℤ → ℝ := fun k => (b k * AddCircle.fourier k (t : AddCircle (2 * Real.pi))).re
  let v : ℕ → ℝ := fun n => froissartChebyshevMode f n * (T ℝ (n : ℤ)).eval x
  have hSumC := AddCircle.hasSum_fourier_series_apply_of_summable (f := G) hB
    (t : AddCircle (2 * Real.pi))
  have hSum : HasSum u (f (x : ℂ)).re := by
    simpa only [u, Complex.reCLM_apply, smul_eq_mul, hG, g, ht] using
      Complex.reCLM.hasSum hSumC
  have hZero : u 0 = v 0 := by
    have hb0 : b 0 = froissartAngularMode f 0 := hb 0
    simp [u, v, ellipse_fourier_phase, froissartChebyshevMode, hb0]
  have hPair (n : ℕ) (hn : n ≠ 0) : u (n : ℤ) + u (-(n : ℤ)) = v n := by
    have hExp :
        Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) +
          Complex.exp (-(n : ℂ) * (t : ℂ) * Complex.I) =
          2 * (Real.cos ((n : ℝ) * t) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.two_cos, Complex.ofReal_mul, Complex.ofReal_natCast]
      have he : -(n : ℂ) * (t : ℂ) * Complex.I =
          -((n : ℂ) * (t : ℂ)) * Complex.I := by ring
      rw [he]
    have hT : (T ℝ (n : ℤ)).eval x = Real.cos ((n : ℝ) * t) := by
      rw [← ht, T_real_cos]
      simp
    simp only [u, v, hEven, ellipse_fourier_phase, Int.cast_natCast, Int.cast_neg,
      ← Complex.add_re, ← mul_add, hExp, hb, hT, froissartChebyshevMode, if_neg hn]
    have hReal : 2 * (Real.cos ((n : ℝ) * t) : ℂ) =
        ((2 * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) := by push_cast <;> rfl
    rw [hReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hUP : Summable (fun n : ℕ => u (n : ℤ)) :=
    hSum.summable.comp_injective Nat.cast_injective
  have hUN : Summable (fun n : ℕ => u (-((n : ℤ) + 1))) := by
    have hInj : Injective (fun n : ℕ => -((n : ℤ) + 1)) := by
      intro i j h
      change -((i : ℤ) + 1) = -((j : ℤ) + 1) at h
      omega
    exact hSum.summable.comp_injective hInj
  have hUP' : Summable (fun n : ℕ => u ((n : ℤ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hUP
  have hTail (n : ℕ) : u ((n : ℤ) + 1) + u (-((n : ℤ) + 1)) = v (n + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hPair (n + 1) (Nat.succ_ne_zero n)
  have hVN : Summable (fun n : ℕ => v (n + 1)) := (hUP'.add hUN).congr hTail
  have hV : Summable v := (summable_nat_add_iff 1).mp hVN
  have hPsplit : (∑' n : ℕ, u (n : ℤ)) = u 0 + ∑' n : ℕ, u ((n : ℤ) + 1) := by
    simpa using (hUP.sum_add_tsum_nat_add 1).symm
  have hVsplit : (∑' n : ℕ, v n) = v 0 + ∑' n : ℕ, v (n + 1) := by
    simpa using (hV.sum_add_tsum_nat_add 1).symm
  change (f (x : ℂ)).re = ∑' n : ℕ, v n
  rw [← hSum.tsum_eq, tsum_of_nat_of_neg_add_one hUP hUN, hPsplit,
    add_assoc, ← hUP'.tsum_add hUN, hZero, hVsplit]
  simp_rw [hTail]

/-- The real profile of the analytic amplitude itself satisfies the
geometric Legendre bound. The series identity is obtained by reconstruction. -/
theorem froissart_projection_of_analytic_ellipse
    (f : ℂ → ℂ) (R M : ℝ) (hR : 1 < R) (hM : 0 ≤ M)
    (hAn : AnalyticOnNhd ℂ f
      (froissartJoukowski '' (closedBall (0 : ℂ) R \ ball 0 1)))
    (hCap : ∀ z ∈ sphere (0 : ℂ) R, ‖f (froissartJoukowski z)‖ ≤ M)
    (l : ℕ) (hl : 0 < l) :
    |froissartLegendreProjection (fun x => (f (x : ℂ)).re) l| ≤
      (2 * M) * (R⁻¹) ^ l / (1 - R⁻¹) := by
  have hRe : ContinuousOn (fun x : ℝ => (f (x : ℂ)).re) (Icc (-1 : ℝ) 1) :=
    continuous_re.comp_continuousOn (hAn.continuousOn.comp continuous_ofReal.continuousOn
      (ellipse_interval_subset hR.le))
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  let F : ℝ → ℝ := fun x => (f ((projIcc (-1 : ℝ) 1 hle x : ℝ) : ℂ)).re
  have hF : Continuous F :=
    hRe.domRestrict.comp continuous_projIcc
  have hEq (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : F x = (f (x : ℂ)).re := by
    simp only [F, projIcc_of_mem hle hx]
  have hSeries (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
      F x = ∑' n : ℕ, froissartChebyshevMode f n * (T ℝ (n : ℤ)).eval x :=
    (hEq x hx).trans (froissart_chebyshev_reconstruction_of_ellipse f R M hR hM hAn hCap x hx)
  have hProj : froissartLegendreProjection (fun x => (f (x : ℂ)).re) l =
      froissartLegendreProjection F l := by
    unfold froissartLegendreProjection
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hle] at hx
    dsimp only
    rw [hEq x hx]
  rw [hProj]
  exact froissart_projection_of_analytic_ellipse_series f F hF R M hR hM hAn hCap
    hSeries l hl

end Coelestis.ParticlePhysics
