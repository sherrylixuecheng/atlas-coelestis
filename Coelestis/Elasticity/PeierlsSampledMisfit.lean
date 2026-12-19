import Coelestis.Elasticity.PeierlsLorentzianPeriodization
import Coelestis.Elasticity.PeierlsNabarroArctan
import Coelestis.Elasticity.PeierlsSamplingStress

/-!
# EA-10 · Sampling the sinusoidal Peierls–Nabarro misfit energy

The energy of the sinusoidal misfit law on the arctangent core is exactly
a multiple of the Lorentzian. Poisson summation and two geometric sums
give its lattice-sampled energy. The derivative of the sampled energy has
the established exponential bound for every offset and positive widths for
which the Fourier ratio is at most one half. The model keeps the continuum
core shape fixed as it translates through the lattice.
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace Coelestis.Elasticity

/-- Sinusoidal misfit potential evaluated at the continuum arctangent core. -/
noncomputable def pnCoreMisfit (b w U y : ℝ) : ℝ :=
  U * (1 - Real.cos (2 * Real.pi * pnDisregistry b w y / b))

/-- The fixed continuum core, evaluated at lattice points with offset x. -/
noncomputable def pnSampledMisfit (b w U x : ℝ) : ℝ :=
  ∑' n : ℤ, pnCoreMisfit b w U (x + n * b)

/-- At an arctangent core the sinusoidal misfit is Lorentzian. -/
theorem pn_core_misfit_lorentzian (b w U y : ℝ) (hb : 0 < b) (hw : 0 < w) :
    (pnCoreMisfit b w U y : ℂ) =
      (2 * Real.pi * (w / b) * U : ℝ) * pnLorentzianSlope (w / b) (y / b) := by
  have hphase : 2 * Real.pi * pnDisregistry b w y / b =
      2 * Real.arctan (y / w) + Real.pi := by
    unfold pnDisregistry
    field_simp [hb.ne', Real.pi_ne_zero]
    ring
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + (y / w) ^ 2 by positivity)
  rw [pnCoreMisfit, hphase, Real.cos_add_pi, Real.cos_two_mul, Real.cos_arctan]
  unfold pnLorentzianSlope
  rw [← Complex.ofReal_mul]
  congr 1
  rw [div_pow, one_pow, hsq]
  have h1 : 1 + (y / w) ^ 2 ≠ 0 := by positivity
  have h2 : (w / b) ^ 2 + (y / b) ^ 2 ≠ 0 := by positivity
  field_simp [hb.ne', hw.ne', Real.pi_ne_zero, h1, h2] <;> ring

private theorem pn_poisson_kernel_series (q x : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℤ, (q : ℂ) ^ n.natAbs * AddCircle.fourier n (x : UnitAddCircle)) =
      ((1 - q ^ 2) / pnSamplingDenom q (2 * Real.pi) x : ℝ) := by
  let F := fun n : ℤ => AddCircle.fourier n (x : UnitAddCircle)
  let z : ℂ := q * F 1
  let t : ℂ := q * F (-1)
  have hnorm (n : ℤ) : ‖F n‖ = 1 := by
    change ‖AddCircle.fourier n (x : UnitAddCircle)‖ = 1
    rw [AddCircle.fourier_apply, Circle.norm_coe]
  have hz : ‖z‖ < 1 := by simpa [z, norm_mul, hnorm, Real.norm_of_nonneg hq] using hq1
  have ht : ‖t‖ < 1 := by simpa [t, norm_mul, hnorm, Real.norm_of_nonneg hq] using hq1
  have hpow (k : ℤ) (n : ℕ) : F ((n : ℤ) * k) = F k ^ n := by
    induction n with
    | zero => simp [F]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      change AddCircle.fourier ((n : ℤ) * k + k) (x : UnitAddCircle) = _
      rw [AddCircle.fourier_add]
      change F ((n : ℤ) * k) * F k = F k ^ (n + 1)
      rw [ih, pow_succ]
  let a := fun n : ℤ => (q : ℂ) ^ n.natAbs * F n
  have hpos (n : ℕ) : z ^ n = a n := by
    have h := hpow 1 n
    simp only [mul_one] at h
    dsimp only [z]
    rw [mul_pow, ← h]
    simp [a]
  have hneg (n : ℕ) : t * t ^ n = a (-((n : ℤ) + 1)) := by
    dsimp only [t]
    rw [← pow_succ', mul_pow, ← hpow (-1) (n + 1)]
    have h : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by simp
    rw [h]
    simp only [a, mul_neg, mul_one, Int.natAbs_neg, Int.natAbs_natCast]
  have hposSum : HasSum (fun n : ℕ => a n) (1 - z)⁻¹ :=
    (hasSum_geometric_of_norm_lt_one hz).congr_fun (fun n => (hpos n).symm)
  have hnegSum : HasSum (fun n : ℕ => a (-((n : ℤ) + 1))) (t * (1 - t)⁻¹) :=
    ((hasSum_geometric_of_norm_lt_one ht).mul_left t).congr_fun (fun n => (hneg n).symm)
  change (∑' n : ℤ, a n) = _
  rw [(hposSum.of_nat_of_neg_add_one hnegSum).tsum_eq]
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (fun h => by
    rw [← h, norm_one] at hz
    exact (lt_irrefl 1) hz)
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (fun h => by
    rw [← h, norm_one] at ht
    exact (lt_irrefl 1) ht)
  have hprod : z * t = (q : ℂ) ^ 2 := by
    have h : F 1 * F (-1) = 1 := by
      change AddCircle.fourier 1 (x : UnitAddCircle) *
          AddCircle.fourier (-1) (x : UnitAddCircle) = 1
      rw [← AddCircle.fourier_add, show (1 : ℤ) + -1 = 0 by norm_num]
      exact AddCircle.fourier_zero
    calc
      z * t = (q : ℂ) ^ 2 * (F 1 * F (-1)) := by dsimp [z, t]; ring
      _ = _ := by rw [h, mul_one]
  have hre : (F 1).re = Real.cos (2 * Real.pi * x) := by
    change (AddCircle.fourier 1 (x : UnitAddCircle)).re = _
    rw [AddCircle.fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * x =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I_re]
  have hsum : z + t = (2 * q * Real.cos (2 * Real.pi * x) : ℝ) := by
    change (q : ℂ) * F 1 + (q : ℂ) * F (-1) = _
    rw [← mul_add, show F (-1) = conj (F 1) from AddCircle.fourier_neg,
      Complex.add_conj, hre]
    push_cast
    ring
  have hden : ((pnSamplingDenom q (2 * Real.pi) x : ℝ) : ℂ) = (1 - z) * (1 - t) := by
    calc
      _ = 1 - (z + t) + z * t := by rw [hsum, hprod]; unfold pnSamplingDenom; push_cast; ring
      _ = _ := by ring
  push_cast
  rw [hden]
  calc
    (1 - z)⁻¹ + t * (1 - t)⁻¹ = (1 - z * t) / ((1 - z) * (1 - t)) := by
      field_simp [hz1, ht1] <;> ring
    _ = _ := by rw [hprod]

/-- The sampled sinusoidal misfit is the closed Poisson kernel, with its
amplitude fixed by the original potential. -/
theorem pn_sampled_misfit_profile (b w U x : ℝ) (hb : 0 < b) (hw : 0 < w) :
    pnSampledMisfit b w U x =
      (2 * Real.pi * (w / b) * U * (1 - pnSamplingRatio b w ^ 2)) /
        pnSamplingDenom (pnSamplingRatio b w) (2 * Real.pi / b) x := by
  let q := pnSamplingRatio b w
  let A : ℝ := 2 * Real.pi * (w / b) * U
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    unfold q pnSamplingRatio
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hFourier (n : ℤ) :
      (Real.exp (-(2 * Real.pi * (w / b)) * |(n : ℝ)|) : ℂ) = (q : ℂ) ^ n.natAbs := by
    rw [← Complex.ofReal_pow]
    apply congrArg (fun v : ℝ => (v : ℂ))
    unfold q pnSamplingRatio
    rw [← Real.exp_natCast_mul]
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact congrArg Real.exp (by ring)
  apply Complex.ofReal_injective
  unfold pnSampledMisfit
  rw [Complex.ofReal_tsum]
  simp_rw [pn_core_misfit_lorentzian b w U _ hb hw, add_div, mul_div_cancel_right₀ _ hb.ne']
  rw [tsum_mul_left, pn_lorentzian_periodization _ (div_pos hw hb)]
  simp_rw [hFourier]
  rw [pn_poisson_kernel_series q (x / b) hq0 hq1]
  have hphase : 2 * Real.pi * (x / b) = 2 * Real.pi / b * x := by ring
  have hden :
      pnSamplingDenom q (2 * Real.pi) (x / b) =
        pnSamplingDenom q (2 * Real.pi / b) x := by simp only [pnSamplingDenom, hphase]
  rw [hden, ← Complex.ofReal_mul]
  congr 1
  dsimp [q, A]
  ring

/-- The stress bound applies to the derivative of the actual sampled misfit law. -/
theorem pn_sampled_misfit_stress (b w U x : ℝ) (hb : 0 < b) (hw : 0 < w)
    (hq : pnSamplingRatio b w ≤ 1 / 2) :
    ∃ σ : ℝ, HasDerivAt (pnSampledMisfit b w U) σ x ∧
      |σ| ≤ 32 * |2 * Real.pi * (w / b) * U| * (2 * Real.pi / b) * pnSamplingRatio b w := by
  obtain ⟨σ, hd, hbound⟩ :=
    pn_sampled_stress_bound b w (2 * Real.pi * (w / b) * U) x hb hq
  have hProfile := funext fun y => pn_sampled_misfit_profile b w U y hb hw
  exact ⟨σ, hProfile.symm ▸ hd, hbound⟩

end Coelestis.Elasticity
