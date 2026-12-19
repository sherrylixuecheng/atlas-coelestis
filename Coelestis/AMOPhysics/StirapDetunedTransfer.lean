import Mathlib

/-!
# AM-20 · Detuned shaped-pulse STIRAP

The rotating dark, bright and intermediate amplitudes are d, b and −i c.
The suffixes R and I give their real and imaginary parts in these coordinates.
The common coupling is A Ω, the angle derivative is r Ω, and Δ is the
one-photon detuning. A second regular ratio s satisfies s Ω = r Δ.
A corrected dark amplitude cancels the fast coupling and detuning terms.
The estimate applies to differentiable solutions on normalized time [0,1].
-/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Coelestis.AMOPhysics

private theorem stirap_abs_add_three (x y z : ℝ) : |x + y + z| ≤ |x| + |y| + |z| :=
  (abs_add_le (x + y) z).trans (add_le_add (abs_add_le x y) le_rfl)

/-- In the counterintuitive endpoint configuration the target population equals
the dark population. A regular detuning profile preserves the transfer limit. -/
theorem stirap_detuned_transfer {A K L : ℝ} (hA : 0 < A)
    (Ω θ r s Δ dr ds dR dI bR bI cR cI : ℝ → ℝ)
    (hθ : ∀ t ∈ Icc 0 1, HasDerivAt θ (r t * Ω t) t)
    (hr : ∀ t ∈ Icc 0 1, HasDerivAt r (dr t) t)
    (hs : ∀ t ∈ Icc 0 1, HasDerivAt s (ds t) t)
    (hratio : ∀ t ∈ Icc 0 1, s t * Ω t = r t * Δ t)
    (hK : ∀ t ∈ Icc 0 1, |dr t| ≤ K)
    (hL : ∀ t ∈ Icc 0 1, |ds t| + |s t * (r t * Ω t)| ≤ L)
    (hdR : ∀ t ∈ Icc 0 1, HasDerivAt dR (-(r t * Ω t) * bR t) t)
    (hdI : ∀ t ∈ Icc 0 1, HasDerivAt dI (-(r t * Ω t) * bI t) t)
    (hbR : ∀ t ∈ Icc 0 1, HasDerivAt bR (r t * Ω t * dR t - A * Ω t * cR t) t)
    (hbI : ∀ t ∈ Icc 0 1, HasDerivAt bI (r t * Ω t * dI t - A * Ω t * cI t) t)
    (hcR : ∀ t ∈ Icc 0 1, HasDerivAt cR (A * Ω t * bR t + Δ t * cI t) t)
    (hcI : ∀ t ∈ Icc 0 1, HasDerivAt cI (A * Ω t * bI t - Δ t * cR t) t)
    (hθ0 : θ 0 = 0) (hθ1 : θ 1 = Real.pi / 2)
    (hdR0 : dR 0 = 1) (hdI0 : dI 0 = 0)
    (hbR0 : bR 0 = 0) (hbI0 : bI 0 = 0) (hcR0 : cR 0 = 0) (hcI0 : cI 0 = 0) :
    let P := (-Real.sin (θ 1) * dR 1 + Real.cos (θ 1) * bR 1) ^ 2 +
      (-Real.sin (θ 1) * dI 1 + Real.cos (θ 1) * bI 1) ^ 2
    0 ≤ 1 - P ∧ 1 - P ≤ 2 * (A * (K + |r 1|) + L + |s 1|) / A ^ 2 := by
  let N := fun t => dR t ^ 2 + dI t ^ 2 + bR t ^ 2 + bI t ^ 2 + cR t ^ 2 + cI t ^ 2
  have dN (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt N 0 t := by
    apply (((((((hdR t ht).pow 2).add ((hdI t ht).pow 2)).add
      ((hbR t ht).pow 2)).add ((hbI t ht).pow 2)).add
      ((hcR t ht).pow 2)).add ((hcI t ht).pow 2)).congr_deriv
    ring
  have hn (t : ℝ) (ht : t ∈ Icc 0 1) :
      dR t ^ 2 + dI t ^ 2 + bR t ^ 2 + bI t ^ 2 + cR t ^ 2 + cI t ^ 2 = 1 := by
    have h := constant_of_has_deriv_right_zero (f := N) (a := 0) (b := 1)
      (fun u hu => (dN u hu).continuousAt.continuousWithinAt)
      (fun u hu => (dN u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) t ht
    simpa [N, hdR0, hdI0, hbR0, hbI0, hcR0, hcI0] using h
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) :
      |cR t| ≤ 1 ∧ |bI t| ≤ 1 ∧ |dI t| ≤ 1 := by
    have h := hn t ht
    have hc' : cR t ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (dR t), sq_nonneg (dI t), sq_nonneg (bR t), sq_nonneg (bI t),
        sq_nonneg (cI t)]
    have hb' : bI t ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (dR t), sq_nonneg (dI t), sq_nonneg (bR t), sq_nonneg (cR t),
        sq_nonneg (cI t)]
    have hd' : dI t ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (dR t), sq_nonneg (bR t), sq_nonneg (bI t), sq_nonneg (cR t),
        sq_nonneg (cI t)]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_abs (cR t), sq_abs (bI t), sq_abs (dI t)]
  let F := fun t => A ^ 2 * dR t + A * (r t * cR t) + s t * bI t
  let G := fun t => A * (dr t * cR t) + ds t * bI t + (s t * (r t * Ω t)) * dI t
  have dF (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt F (G t) t := by
    apply ((((hdR t ht).const_mul (A ^ 2)).add
      (((hr t ht).mul (hcR t ht)).const_mul A)).add ((hs t ht).mul (hbI t ht))).congr_deriv
    dsimp [G]
    linear_combination -A * cI t * hratio t ht
  have hbprod (a b : ℝ) (h : |b| ≤ 1) : |a * b| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  have dFbound (t : ℝ) (ht : t ∈ Icc 0 1) : ‖G t‖ ≤ A * K + L := by
    rcases hb t ht with ⟨hc, hbi, hdi⟩
    rw [Real.norm_eq_abs]
    dsimp [G]
    calc
      _ ≤ |A * (dr t * cR t)| + |ds t * bI t| +
          |(s t * (r t * Ω t)) * dI t| :=
        stirap_abs_add_three (A * (dr t * cR t)) (ds t * bI t) ((s t * (r t * Ω t)) * dI t)
      _ ≤ A * |dr t| + |ds t| + |s t * (r t * Ω t)| := by
        rw [abs_mul A, abs_of_pos hA]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hbprod _ _ hc) hA.le)
          (hbprod _ _ hbi)) (hbprod _ _ hdi)
      _ ≤ A * K + L := by
        rw [add_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (hK t ht) hA.le) (hL t ht)
  have one : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have diff := norm_image_sub_le_of_norm_deriv_right_le_segment (f := F)
    (f' := G) (C := A * K + L) (a := 0) (b := 1)
    (fun t ht => (dF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dF t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht => dFbound t ⟨ht.1, ht.2.le⟩) 1 one
  rw [Real.norm_eq_abs, sub_zero, mul_one] at diff
  have lo := (abs_le.mp diff).1
  simp [F, hdR0, hcR0, hbI0] at lo
  have hc1 := (le_abs_self _).trans (hbprod (r 1) (cR 1) (hb 1 one).1)
  have hb1 := (le_abs_self _).trans (hbprod (s 1) (bI 1) (hb 1 one).2.1)
  have err : A ^ 2 * (1 - dR 1) ≤ A * (K + |r 1|) + L + |s 1| := by
    linarith [mul_le_mul_of_nonneg_left hc1 hA.le]
  dsimp
  rw [hθ1, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp only [neg_mul, one_mul, zero_mul, add_zero, even_two.neg_pow]
  constructor
  · nlinarith [hn 1 one, sq_nonneg (bR 1), sq_nonneg (bI 1),
      sq_nonneg (cR 1), sq_nonneg (cI 1)]
  · rw [le_div_iff₀ (sq_pos_of_pos hA)]
    nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (1 - dR 1)),
      mul_nonneg (sq_nonneg A) (sq_nonneg (dI 1))]

/-- The transfer population tends to one at fixed shape and detuning. -/
theorem stirap_detuned_limit {K L : ℝ} (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (hlim : Tendsto A atTop atTop)
    (Ω θ r s Δ dr ds : ℝ → ℝ) (dR dI bR bI cR cI : ℕ → ℝ → ℝ)
    (hθ : ∀ t ∈ Icc 0 1, HasDerivAt θ (r t * Ω t) t)
    (hr : ∀ t ∈ Icc 0 1, HasDerivAt r (dr t) t)
    (hs : ∀ t ∈ Icc 0 1, HasDerivAt s (ds t) t)
    (hratio : ∀ t ∈ Icc 0 1, s t * Ω t = r t * Δ t)
    (hK : ∀ t ∈ Icc 0 1, |dr t| ≤ K)
    (hL : ∀ t ∈ Icc 0 1, |ds t| + |s t * (r t * Ω t)| ≤ L)
    (hdR : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (dR n) (-(r t * Ω t) * bR n t) t)
    (hdI : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (dI n) (-(r t * Ω t) * bI n t) t)
    (hbR : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (bR n) (r t * Ω t * dR n t - A n * Ω t * cR n t) t)
    (hbI : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (bI n) (r t * Ω t * dI n t - A n * Ω t * cI n t) t)
    (hcR : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (cR n) (A n * Ω t * bR n t + Δ t * cI n t) t)
    (hcI : ∀ n t, t ∈ Icc 0 1 → HasDerivAt (cI n) (A n * Ω t * bI n t - Δ t * cR n t) t)
    (hθ0 : θ 0 = 0) (hθ1 : θ 1 = Real.pi / 2)
    (hdR0 : ∀ n, dR n 0 = 1) (hdI0 : ∀ n, dI n 0 = 0)
    (hbR0 : ∀ n, bR n 0 = 0) (hbI0 : ∀ n, bI n 0 = 0) (hcR0 : ∀ n, cR n 0 = 0) (hcI0 : ∀ n, cI n 0 = 0) :
    Tendsto (fun n => dR n 1 ^ 2 + dI n 1 ^ 2) atTop (𝓝 1) := by
  have bound (n : ℕ) := stirap_detuned_transfer (hA n) Ω θ r s Δ dr ds
    (dR n) (dI n) (bR n) (bI n) (cR n) (cI n) hθ hr hs hratio hK hL
    (hdR n) (hdI n) (hbR n) (hbI n) (hcR n) (hcI n) hθ0 hθ1
    (hdR0 n) (hdI0 n) (hbR0 n) (hbI0 n) (hcR0 n) (hcI0 n)
  have Pbound (n : ℕ) :
      0 ≤ 1 - (dR n 1 ^ 2 + dI n 1 ^ 2) ∧
        1 - (dR n 1 ^ 2 + dI n 1 ^ 2) ≤
          2 * (K + |r 1|) / A n + 2 * (L + |s 1|) / (A n) ^ 2 := by
    have h := bound n
    simp only [hθ1, Real.sin_pi_div_two, Real.cos_pi_div_two, neg_mul, one_mul,
      zero_mul, add_zero, even_two.neg_pow] at h
    have he : 2 * (A n * (K + |r 1|) + L + |s 1|) / (A n) ^ 2 =
        2 * (K + |r 1|) / A n + 2 * (L + |s 1|) / (A n) ^ 2 := by
      field_simp [(hA n).ne']
      <;> ring
    simpa only [he] using h
  have hfirst : Tendsto (fun n => 2 * (K + |r 1|) / A n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlim
  have hsquare : Tendsto (fun n => (A n) ^ 2) atTop atTop := by
    simpa only [pow_two] using hlim.atTop_mul_atTop₀ hlim
  have hsecond : Tendsto (fun n => 2 * (L + |s 1|) / (A n) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsquare
  have hup := hfirst.add hsecond
  rw [add_zero] at hup
  have hzero : Tendsto (fun n => 1 - (dR n 1 ^ 2 + dI n 1 ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => (Pbound n).1) (fun n => (Pbound n).2)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

end Coelestis.AMOPhysics
