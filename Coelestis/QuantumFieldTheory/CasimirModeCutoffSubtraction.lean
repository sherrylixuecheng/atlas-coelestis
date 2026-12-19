import Mathlib

/-!
# QF-26 · Exponential mode cutoff and bulk subtraction for ideal parallel plates

For the separated ideal-conductor oscillator spectrum, positive normal indices
carry two polarizations and the zero index carries one. The frequency cutoff
is exponential. Integrating each radial transverse branch gives the weight
below, with the zero-point energy prefactor in plateRegulatedEnergy. Subtract
the continuum integral at the same cutoff, then remove the cutoff. The result
is the attractive electromagnetic coefficient. The construction here begins
with the separated oscillator spectrum and does not construct a Fock
quantization of the unbounded Maxwell operator.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- The dimensionless transverse branch after frequency integration. -/
noncomputable def plateCutoffWeight (x s : ℝ) : ℝ :=
  Real.exp (-(x * s)) * ((x * s)^2 + 2 * (x * s) + 2)

/-- One polarization at zero instead of two subtracts half of the zero-index weight. -/
noncomputable def plateCutoffRelative (x : ℝ) : ℝ :=
  ((∑' n : ℕ, plateCutoffWeight x (n : ℝ)) - plateCutoffWeight x 0 / 2 -
    ∫ s in Ioi 0, plateCutoffWeight x s) / x^3

/-- For plate separation a, the normal-mode spacing is π/a. -/
noncomputable def plateRegulatedEnergy (ℏ c A a ε : ℝ) : ℝ :=
  ℏ * c * A * (Real.pi / a)^3 / (2 * Real.pi) *
    plateCutoffRelative (ε * (Real.pi / a))

private theorem plateCutoff_integral_moment (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (∫ s in Ioi 0, s^n * Real.exp (-(x * s))) = (n.factorial : ℝ) / x^(n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := ((n : ℝ) + 1)) (by positivity) hx
  rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast <;> ring,
    Real.rpow_natCast] at h
  simpa [Nat.cast_add, Real.Gamma_nat_eq_factorial, one_div,
    inv_pow, div_eq_mul_inv, mul_comm] using h

private theorem plateCutoff_integrable_moment (x : ℝ) (hx : 0 < x) (n : ℕ) :
    IntegrableOn (fun s : ℝ => s^n * Real.exp (-(x * s))) (Ioi 0) := by
  have hbase : IntegrableOn (fun s : ℝ => Real.exp (-s) * s^n) (Ioi 0) := by
    simpa [Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  have hscaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun s : ℝ => Real.exp (-s) * s^n) 0 hx).2 (by simpa using hbase)
  have he (s : ℝ) :
      s^n * Real.exp (-(x * s)) =
        (1 / x^n) * (Real.exp (-(x * s)) * (x * s)^n) := by
    rw [mul_pow]
    field_simp [hx.ne']
  simp_rw [he]
  exact hscaled.const_mul _

/-- The continuum integral at the same cutoff is exactly the divergent bulk term. -/
theorem plate_cutoff_bulk (x : ℝ) (hx : 0 < x) :
    (∫ s in Ioi 0, plateCutoffWeight x s) = 6 / x := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (n : ℕ) (s : ℝ) : ℝ := s^n * Real.exp (-(x * s))
  have hi (n : ℕ) : Integrable (f n) μ := plateCutoff_integrable_moment x hx n
  have hm (n : ℕ) : (∫ s, f n s ∂μ) = (n.factorial : ℝ) / x^(n+1) :=
    plateCutoff_integral_moment x hx n
  have hweight (s : ℝ) : plateCutoffWeight x s =
      (x^2 * f 2 s + (2*x) * f 1 s) + 2 * f 0 s := by
    simp [plateCutoffWeight, f, pow_one]
    <;> ring
  simp_rw [hweight]
  change (∫ s, ((x^2 * f 2 s + (2*x) * f 1 s) + 2 * f 0 s) ∂μ) = _
  have hi2 := (hi 2).const_mul (x^2)
  have hi1 := (hi 1).const_mul (2*x)
  have hi0 := (hi 0).const_mul 2
  have hi21 : Integrable (fun s => x^2 * f 2 s + (2*x) * f 1 s) μ := hi2.add hi1
  rw [integral_add hi21 hi0, integral_add hi2 hi1]
  simp only [integral_const_mul, hm]
  norm_num
  field_simp [hx.ne'] <;> ring

/-- At positive cutoff the discrete sum is the sum of three geometric moments. -/
theorem plate_cutoff_sum (x : ℝ) (hx : 0 < x) :
    let q := Real.exp (-x)
    (∑' n : ℕ, plateCutoffWeight x (n : ℝ)) =
      x^2 * (q * (1+q) / (1-q)^3) + 2*x * (q / (1-q)^2) + 2 * (1-q)⁻¹ := by
  dsimp
  let q := Real.exp (-x)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hqNorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hq1
  have h₂ := (hasSum_sq_mul_geometric_of_norm_lt_one hqNorm).mul_left (x^2)
  have h₁ := (hasSum_coe_mul_geometric_of_norm_lt_one hqNorm).mul_left (2*x)
  have h₀ := (hasSum_geometric_of_lt_one hq hq1).mul_left 2
  have ht := ((h₂.add h₁).add h₀).tsum_eq
  have hWeight (n : ℕ) : plateCutoffWeight x (n : ℝ) =
      (x^2 * ((n : ℝ)^2 * q^n) + (2*x) * ((n : ℝ) * q^n)) + 2 * q^n := by
    have he : q^n = Real.exp (-(x * n)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    simp only [he, plateCutoffWeight]
    ring
  simp_rw [hWeight]
  exact ht

private noncomputable def plateCutoffTaylor (x : ℝ) : ℝ :=
  1 - x/2 + x^2/6 - x^3/24 + x^4/120

private noncomputable def plateCutoffSlope (x : ℝ) : ℝ := (1 - Real.exp (-x)) / x

private noncomputable def plateCutoffNumerator (x u : ℝ) : ℝ :=
  -(x+6)*u^3 + (x^2-2*x+2)*u^2 + (2-3*x)*u + 2

private theorem plateCutoff_slope_limit :
    Tendsto plateCutoffSlope (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h := ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
  have hs : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    simpa [id] using h
  change Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1)
  simpa only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using hs.tendsto_slope_zero_right

private theorem plateCutoff_taylor_quotient :
    Tendsto (fun x => (plateCutoffSlope x - plateCutoffTaylor x) / x^4)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hExp : Tendsto (fun x : ℝ =>
      (Real.exp x - ∑ n ∈ Finset.range 6, x^n / (n.factorial : ℝ)) / x^5) (𝓝 0) (𝓝 0) := by
    apply (Asymptotics.isLittleO_iff_tendsto ?_).mp
      (Real.exp_sub_sum_range_succ_isLittleO_pow 5)
    intro x hx
    have hx0 : x = 0 := by
      by_contra hn
      exact pow_ne_zero _ hn hx
    subst x
    norm_num [Finset.sum_range_succ]
  have hNeg : Tendsto (fun x : ℝ => -x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine (hExp.comp hNeg).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
  simp only [Function.comp_apply, plateCutoffSlope, plateCutoffTaylor]
  norm_num [Finset.sum_range_succ]
  field_simp [hx0]
  ring

set_option maxHeartbeats 400000 in
private theorem plateCutoff_numerator_limit :
    Tendsto (fun x => plateCutoffNumerator x (plateCutoffSlope x) / x^4)
      (𝓝[>] (0 : ℝ)) (𝓝 (-1/360)) := by
  let remainder (x : ℝ) :=
    -(x^9 - 9*x^8 + 45*x^7 - 215*x^6 + 870*x^5 - 2580*x^4 +
      6800*x^3 - 13200*x^2 + 21600*x + 4800) / 1728000
  let factor (x u v : ℝ) :=
    -(x+6)*(u^2+u*v+v^2) + (x^2-2*x+2)*(u+v) + (2-3*x)
  have hPoly (x : ℝ) :
      plateCutoffNumerator x (plateCutoffTaylor x) = x^4 * remainder x := by
    dsimp [plateCutoffNumerator, plateCutoffTaylor, remainder]
    ring
  have hDiff (x u v : ℝ) :
      plateCutoffNumerator x u - plateCutoffNumerator x v = (u-v) * factor x u v := by
    dsimp [plateCutoffNumerator, factor]
    ring
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : Tendsto plateCutoffTaylor (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous plateCutoffTaylor := by unfold plateCutoffTaylor; fun_prop
    have h0 : plateCutoffTaylor 0 = 1 := by norm_num [plateCutoffTaylor]
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hrem : Tendsto remainder (𝓝[>] (0 : ℝ)) (𝓝 (-1/360)) := by
    have hc : Continuous remainder := by unfold remainder; fun_prop
    have h0 : remainder 0 = -1/360 := by norm_num [remainder]
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfac : Tendsto (fun x => factor x (plateCutoffSlope x) (plateCutoffTaylor x))
      (𝓝[>] (0 : ℝ)) (𝓝 (factor 0 1 1)) := by
    let F (z : ℝ × ℝ × ℝ) := factor z.1 z.2.1 z.2.2
    have hc : Continuous F := by
      dsimp [F, factor]
      fun_prop
    have hTuple : Tendsto (fun x : ℝ => (x, plateCutoffSlope x, plateCutoffTaylor x))
        (𝓝[>] (0 : ℝ)) (𝓝 ((0, 1, 1) : ℝ × ℝ × ℝ)) :=
      hx.prodMk_nhds (plateCutoff_slope_limit.prodMk_nhds hv)
    change Tendsto (F ∘ (fun x => (x, plateCutoffSlope x, plateCutoffTaylor x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (F (0, 1, 1)))
    exact (hc.tendsto ((0, 1, 1) : ℝ × ℝ × ℝ)).comp hTuple
  have hLim := hrem.add (plateCutoff_taylor_quotient.mul hfac)
  simp only [zero_mul, add_zero] at hLim
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  have hn : x ≠ 0 := (mem_Ioi.mp hx).ne'
  have hs := hDiff x (plateCutoffSlope x) (plateCutoffTaylor x)
  rw [hPoly] at hs
  change remainder x + (plateCutoffSlope x - plateCutoffTaylor x) / x^4 *
    factor x (plateCutoffSlope x) (plateCutoffTaylor x) =
      plateCutoffNumerator x (plateCutoffSlope x) / x^4
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero 4 hn)).2
  rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 4 hn)]
  linarith only [hs]

/-- Removing the regulator after the continuum subtraction gives the finite mode coefficient. -/
theorem plate_cutoff_relative_limit :
    Tendsto plateCutoffRelative (𝓝[>] (0 : ℝ)) (𝓝 (-1/360)) := by
  have hDen := plateCutoff_slope_limit.pow 3
  have hLim := plateCutoff_numerator_limit.div hDen (by norm_num : (1 : ℝ)^3 ≠ 0)
  simp only [one_pow, div_one] at hLim
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  have hxpos : 0 < x := hx
  have hx0 := hxpos.ne'
  have hd : 1 - Real.exp (-x) ≠ 0 := sub_ne_zero.mpr
    (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
  rw [plateCutoffRelative, plate_cutoff_sum x hxpos, plate_cutoff_bulk x hxpos]
  have hzero : plateCutoffWeight x 0 = 2 := by norm_num [plateCutoffWeight]
  rw [hzero]
  dsimp [plateCutoffNumerator, plateCutoffSlope]
  field_simp [hx0, hd] <;> ring

/-- In the separated ideal-plate spectrum the cutoff-subtracted energy tends to
the electromagnetic parallel-plate coefficient in physical units. -/
theorem plate_electromagnetic_cutoff_limit (ℏ c A a : ℝ) (ha : 0 < a) :
    Tendsto (plateRegulatedEnergy ℏ c A a) (𝓝[>] (0 : ℝ))
      (𝓝 (-Real.pi^2 * ℏ * c * A / (720 * a^3))) := by
  have hscale : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have hε : Tendsto (fun ε : ℝ => ε * (Real.pi / a)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [id_eq, zero_mul] using
        (tendsto_id.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const
          (Real.pi / a)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
      exact mul_pos hε hscale
  let prefactor := ℏ * c * A * (Real.pi / a)^3 / (2 * Real.pi)
  have hconstant : prefactor * (-1/360) = -Real.pi^2 * ℏ * c * A / (720 * a^3) := by
    dsimp [prefactor]
    field_simp [ha.ne', Real.pi_ne_zero] <;> ring
  rw [← hconstant]
  exact (plate_cutoff_relative_limit.comp hε).const_mul prefactor

end Coelestis.QuantumFieldTheory
