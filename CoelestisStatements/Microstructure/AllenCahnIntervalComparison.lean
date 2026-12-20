import Mathlib

/-!
# MK-14 · Comparison on a bounded one-dimensional parabolic cylinder

A signed difference of a subsolution and a supersolution is nonpositive
on the initial and lateral boundaries. At points with positive
difference, its time derivative is bounded by diffusion plus a
constant one-sided reaction slope times the difference. Exponential
rescaling gives a strict contradiction at a positive space-time
maximum. We prove the comparison on a finite time interval, including
its final time. The cubic Allen–Cahn reaction obeys the needed one-sided estimate.
Higher-dimensional moving-interface construction is outside this result.
-/

set_option autoImplicit false
namespace Coelestis.Microstructure

open Filter Set
open scoped Topology

/-- The second derivative at a local maximum is nonpositive. -/
theorem allenCahn_second_derivative_nonpos {f : ℝ → ℝ} {x : ℝ}
    (hMax : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hPos
  have hMin := isLocalMin_of_deriv_deriv_pos hPos hMax.deriv_eq_zero hc
  have hConst : f =ᶠ[𝓝 x] fun _ => f x :=
    (hMin.and hMax).mono fun _ h => le_antisymm h.2 h.1
  have hZero := hConst.deriv.deriv_eq
  rw [show deriv (fun _ : ℝ => f x) = fun _ => 0 from funext fun y => deriv_const y (f x),
    deriv_const] at hZero
  linarith

/-- Parabolic comparison for a signed difference with a one-sided reaction bound. -/
theorem allenCahn_interval_comparison (f : ℝ × ℝ → ℝ) (T a b D L : ℝ)
    (hT : 0 < T) (hab : a < b) (hD : 0 ≤ D)
    (hCont : Continuous f)
    (hTime : ∀ x, Differentiable ℝ (fun t => f (t, x)))
    (hSpace : ∀ t, Differentiable ℝ (fun x => f (t, x)))
    (hSecond : ∀ t, Differentiable ℝ (deriv (fun x => f (t, x))))
    (hInitial : ∀ x ∈ Icc a b, f (0, x) ≤ 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, f (t, a) ≤ 0 ∧ f (t, b) ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b, 0 < f (t, x) →
      deriv (fun s => f (s, x)) t ≤
        D * deriv (deriv (fun y => f (t, y))) x + L * f (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, f (t, x) ≤ 0 := by
  let S := Icc (0 : ℝ) T ×ˢ Icc a b
  let h := fun p : ℝ × ℝ => Real.exp (-(L + 1) * p.1) * f p
  have hC : Continuous h := by unfold h; fun_prop
  obtain ⟨⟨t, x⟩, hp, hMax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr hT.le).prod (nonempty_Icc.mpr hab.le)) hC.continuousOn
  intro t₀ ht₀ x₀ hx₀
  by_contra! hPos
  have hPosMax : 0 < h (t, x) :=
    (mul_pos (Real.exp_pos _) hPos).trans_le (hMax (show (t₀, x₀) ∈ S from ⟨ht₀, hx₀⟩))
  have hFPos : 0 < f (t, x) := pos_of_mul_pos_right hPosMax (Real.exp_pos _).le
  have ht : t ∈ Ioc (0 : ℝ) T := by
    refine ⟨lt_of_le_of_ne hp.1.1 ?_, hp.1.2⟩
    intro he
    have hz := hInitial x hp.2
    rw [he] at hz
    linarith
  have hx : x ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hp.2.1 ?_, lt_of_le_of_ne hp.2.2 ?_⟩
    · intro he
      have hz := (hBoundary t hp.1).1
      rw [he] at hz
      linarith
    · intro he
      have hz := (hBoundary t hp.1).2
      rw [← he] at hz
      linarith
  have hTimeMax : IsMaxOn (fun s => h (s, x)) (Icc 0 T) t :=
    fun s hs => hMax (show (s, x) ∈ S from ⟨hs, hp.2⟩)
  have hCone : -t ∈ posTangentConeAt (Icc (0 : ℝ) T) t := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel, segment_eq_uIcc, uIcc_comm, uIcc_of_le ht.1.le]
    exact Icc_subset_Icc_right ht.2
  have hTimeDeriv := (hTime x t).hasDerivAt
  have hExpDeriv : HasDerivAt (fun s : ℝ => Real.exp (-(L + 1) * s))
      (Real.exp (-(L + 1) * t) * (-(L + 1))) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-(L + 1))).exp)
  have hDt := hTimeMax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hExpDeriv.mul hTimeDeriv).hasFDerivAt.hasFDerivWithinAt hCone
  have hTimeSign : 0 ≤ Real.exp (-(L + 1) * t) *
      (deriv (fun s => f (s, x)) t - (L + 1) * f (t, x)) := by
    change (-t) • (Real.exp (-(L + 1) * t) * (-(L + 1)) * f (t, x) +
      Real.exp (-(L + 1) * t) * deriv (fun s => f (s, x)) t) ≤ 0 at hDt
    rw [smul_eq_mul] at hDt
    by_contra! hNeg
    have hEq :
        Real.exp (-(L + 1) * t) * (-(L + 1)) * f (t, x) +
          Real.exp (-(L + 1) * t) * deriv (fun s => f (s, x)) t =
        Real.exp (-(L + 1) * t) *
          (deriv (fun s => f (s, x)) t - (L + 1) * f (t, x)) := by ring
    rw [hEq] at hDt
    exact (not_lt_of_ge hDt) (mul_pos_of_neg_of_neg (neg_neg_of_pos ht.1) hNeg)
  have hSpaceMaxOn : IsMaxOn (fun y => h (t, y)) (Icc a b) x :=
    fun y hy => hMax (show (t, y) ∈ S from ⟨hp.1, hy⟩)
  have hSpaceMax := hSpaceMaxOn.isLocalMaxOn.isLocalMax (Icc_mem_nhds hx.1 hx.2)
  have hSpaceDeriv : deriv (fun y => h (t, y)) =
      fun y => Real.exp (-(L + 1) * t) * deriv (fun z => f (t, z)) y := by
    funext y
    change deriv (fun z => Real.exp (-(L + 1) * t) * f (t, z)) y = _
    exact deriv_const_mul _ (hSpace t y)
  have hSpaceSign := allenCahn_second_derivative_nonpos hSpaceMax
    (hC.comp (continuous_const.prodMk continuous_id)).continuousAt
  rw [hSpaceDeriv, deriv_const_mul _ (hSecond t x)] at hSpaceSign
  have hLap := nonpos_of_mul_nonpos_right hSpaceSign (Real.exp_pos _)
  have hTimeLower := nonneg_of_mul_nonneg_right hTimeSign (Real.exp_pos _)
  have hEq := hPDE t ht x hx hFPos
  linarith [mul_nonpos_of_nonneg_of_nonpos hD hLap]

/-- Classical Allen–Cahn subsolution and supersolution comparison for the cubic reaction. -/
theorem allenCahn_cubic_sub_super_comparison (u v : ℝ × ℝ → ℝ) (T a b D c : ℝ)
    (hT : 0 < T) (hab : a < b) (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hu : Continuous u) (hv : Continuous v)
    (huTime : ∀ x, Differentiable ℝ (fun t => u (t, x)))
    (hvTime : ∀ x, Differentiable ℝ (fun t => v (t, x)))
    (huSpace : ∀ t, Differentiable ℝ (fun x => u (t, x)))
    (hvSpace : ∀ t, Differentiable ℝ (fun x => v (t, x)))
    (huSecond : ∀ t, Differentiable ℝ (deriv (fun x => u (t, x))))
    (hvSecond : ∀ t, Differentiable ℝ (deriv (fun x => v (t, x))))
    (hInitial : ∀ x ∈ Icc a b, u (0, x) ≤ v (0, x))
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, u (t, a) ≤ v (t, a) ∧ u (t, b) ≤ v (t, b))
    (hSub : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b,
      deriv (fun s => u (s, x)) t ≤ D * deriv (deriv (fun y => u (t, y))) x +
        c * (u (t, x) - u (t, x) ^ 3))
    (hSuper : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b,
      D * deriv (deriv (fun y => v (t, y))) x + c * (v (t, x) - v (t, x) ^ 3) ≤
        deriv (fun s => v (s, x)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, u (t, x) ≤ v (t, x) := by
  have hdSpace (t : ℝ) :
      deriv (fun x => u (t, x) - v (t, x)) =
        fun x => deriv (fun y => u (t, y)) x - deriv (fun y => v (t, y)) x :=
    funext fun x => deriv_fun_sub (huSpace t x) (hvSpace t x)
  have h := allenCahn_interval_comparison (fun p => u p - v p) T a b D c hT hab hD
    (hu.sub hv) (fun x => (huTime x).sub (hvTime x)) (fun t => (huSpace t).sub (hvSpace t))
    (fun t => by rw [hdSpace]; exact (huSecond t).sub (hvSecond t))
    (fun x hx => sub_nonpos.mpr (hInitial x hx))
    (fun t ht => ⟨sub_nonpos.mpr (hBoundary t ht).1, sub_nonpos.mpr (hBoundary t ht).2⟩) (by
      intro t ht x hx hPos
      change deriv (fun s => u (s, x) - v (s, x)) t ≤
        D * deriv (deriv (fun y => u (t, y) - v (t, y))) x + c * (u (t, x) - v (t, x))
      rw [deriv_fun_sub (huTime x t) (hvTime x t), hdSpace,
        deriv_fun_sub (huSecond t x) (hvSecond t x)]
      have hSq : 0 ≤ u (t, x) ^ 2 + u (t, x) * v (t, x) + v (t, x) ^ 2 := by
        nlinarith [sq_nonneg (u (t, x) + v (t, x)), sq_nonneg (u (t, x)),
          sq_nonneg (v (t, x))]
      have hCube : 0 ≤ u (t, x) ^ 3 - v (t, x) ^ 3 := by
        have hFactor : u (t, x) ^ 3 - v (t, x) ^ 3 =
            (u (t, x) - v (t, x)) * (u (t, x) ^ 2 + u (t, x) * v (t, x) + v (t, x) ^ 2) := by ring
        rw [hFactor]
        exact mul_nonneg hPos.le hSq
      linarith [hSub t ht x hx, hSuper t ht x hx, mul_nonneg hc hCube])
  exact fun t ht x hx => sub_nonpos.mp (h t ht x hx)

end Coelestis.Microstructure
