import Coelestis.CriticalPhenomena.IsingFiniteTransferSpectrum

/-!
# CP-05 · Onsager transfer rate at periodic widths one and two

For the zero-field isotropic square lattice at positive coupling, each site
contributes one forward horizontal bond, including the self-bond at width one
and both parallel bonds at width two. The constant vector at width one and the
aligned/opposed reduction at width two give positive eigenpairs. Strip pressure
uniqueness then identifies every positive eigenpair's rate. The characteristic
equations select the nonnegative inverse hyperbolic cosine branch at the
half-integer momenta. This calculation covers only these two widths.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)

private theorem one_site_eigenpair (K : ℝ) :
    isingTorusTransfer 0 K *ᵥ (fun _ => 1) =
      (Real.exp (2 * K) + 1) • (fun _ => 1) := by
  let row : Bool ≃ (Fin 1 → Bool) :=
    ⟨fun b _ => b, fun a => a 0, fun _ => rfl, fun a => by
      funext i
      rw [Subsingleton.elim i 0]⟩
  funext a
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp row, Fintype.sum_bool]
  have sumOne (f : Fin (0 + 1) → ℝ) : (∑ i, f i) = f 0 := Fin.sum_univ_one f
  have hlast : @Fin.lastCases 0 (fun _ => Fin 1) 0 Fin.succ 0 = 0 :=
    Subsingleton.elim _ _
  cases ha : a 0 <;>
    norm_num [row, isingTorusTransfer, sumOne, hlast, IsingModel.spin, ha] <;>
    ring_nf

private theorem log_of_characteristic (d y x : ℝ) (hd : 0 < d) (hdy : d ≤ y)
    (hpoly : y ^ 2 - 2 * d * x * y + d ^ 2 = 0) :
    Real.log y - Real.log d = Real.arcosh x := by
  have hy := hd.trans_le hdy
  have hc : Real.cosh (Real.log y - Real.log d) = x := by
    rw [Real.cosh_eq, Real.exp_sub, Real.exp_neg, Real.exp_sub,
      Real.exp_log hy, Real.exp_log hd]
    field_simp
    linarith
  rw [← hc, Real.arcosh_cosh (sub_nonneg.mpr (Real.log_le_log hd hdy))]

private theorem one_site_log (K : ℝ) (hK : 0 < K) :
    Real.log (Real.exp (2 * K) + 1) =
      1 / 2 * Real.log (2 * Real.sinh (2 * K)) +
      1 / 2 * onsagerDispersion K (1 / 2) := by
  let E := Real.exp (2 * K)
  let d := 2 * Real.sinh (2 * K)
  have hE : 0 < E := Real.exp_pos _
  have hd : 0 < d := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
  have hdE : d = E - E⁻¹ := by
    simp only [d, E, Real.sinh_eq, Real.exp_neg]
    ring
  have hdy : d ≤ (E + 1) ^ 2 := by
    rw [hdE]
    nlinarith [inv_pos.mpr hE]
  have hpoly : ((E + 1) ^ 2) ^ 2 -
      2 * d * (d / 2 + 2 / d + 1) * (E + 1) ^ 2 + d ^ 2 = 0 := by
    field_simp
    rw [hdE]
    field_simp
    ring
  have h := log_of_characteristic _ _ _ hd hdy hpoly
  rw [Real.log_pow] at h
  change Real.log (E + 1) = 1 / 2 * Real.log d + 1 / 2 * onsagerDispersion K (1 / 2)
  rw [onsagerDispersion, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi,
    show Real.sinh (2 * K) + 1 / Real.sinh (2 * K) - -1 = d / 2 + 2 / d + 1 by
      unfold d
      ring]
  norm_num at h
  linarith

private theorem two_site_log (K : ℝ) (hK : 0 < K) :
    Real.log (isingWidthTwoRate K) =
      Real.log (2 * Real.sinh (2 * K)) +
      Real.arcosh (Real.sinh (2 * K) + 1 / Real.sinh (2 * K)) := by
  let s := Real.sinh (2 * K)
  let r := isingWidthTwoRate K
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have hd : 0 < 2 * s := by positivity
  have hsum : Real.exp (4 * K) + Real.exp (-4 * K) = 4 * s ^ 2 + 2 := by
    have h := Real.cosh_sq_sub_sinh_sq (2 * K)
    rw [show 4 * K = 2 * (2 * K) by ring, show -4 * K = -(2 * (2 * K)) by ring]
    have hcos := Real.cosh_two_mul (2 * K)
    rw [Real.cosh_eq] at hcos
    unfold s
    linarith
  have hprod : Real.exp (4 * K) * Real.exp (-4 * K) = 1 := by
    rw [← Real.exp_add, show 4 * K + -4 * K = 0 by ring, Real.exp_zero]
  have hdy : 2 * s ≤ r := by
    have ha := ising_width_two_rate_strictly_above_aligned K
    have he : Real.exp (2 * K) ≤ Real.exp (4 * K) :=
      Real.exp_le_exp.mpr (by linarith)
    have hneg := Real.exp_pos (-(2 * K))
    unfold s r
    rw [Real.sinh_eq]
    linarith
  have hpoly : r ^ 2 - 2 * (2 * s) * (s + 1 / s) * r + (2 * s) ^ 2 = 0 := by
    have hc := ising_width_two_rate_characteristic K
    change (r - _) * (r - _) = 4 at hc
    rw [show 2 * (2 * s) * (s + 1 / s) = 4 * s ^ 2 + 4 by field_simp; ring]
    rw [show 4 * s ^ 2 + 4 = Real.exp (4 * K) + Real.exp (-4 * K) + 2 by linarith]
    linarith [hc, hprod, hsum]
  exact sub_eq_iff_eq_add'.mp (log_of_characteristic _ _ _ hd hdy hpoly)

/-- The exact half-integer momentum sum for every positive transfer eigenpair
at width `w + 1` with `w ≤ 1`. -/
theorem ising_small_width_onsager (K : ℝ) (hK : 0 < K) (w : ℕ) (hw : w ≤ 1)
    (r : ℝ) (v : (Fin (w+1) → Bool) → ℝ)
    (hr : 0 < r) (hv : ∀ i, 0 < v i) (he : isingTorusTransfer w K *ᵥ v = r • v) :
    Real.log r = ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
        onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1)) := by
  interval_cases w
  · have hu := ising_finite_width_positive_rate_pressure_unique 0 K r
      (Real.exp (2 * K) + 1) v (fun _ => 1) hr (by positivity) hv
      (fun _ => one_pos) he (one_site_eigenpair K)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at hu ⊢
    rw [hu]
    exact one_site_log K hK
  · obtain ⟨hp, u, hu, hvec⟩ := ising_width_two_positive_rate K
    have h := ising_finite_width_positive_rate_pressure_unique 1 K r
      (isingWidthTwoRate K) v u hr hp hv hu he hvec
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at h ⊢
    rw [show Real.log r = Real.log (isingWidthTwoRate K) by linarith, two_site_log K hK]
    unfold onsagerDispersion
    ring_nf
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring,
      show Real.pi * (3 / 2) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, sub_zero]
    ring

end Coelestis.CriticalPhenomena
