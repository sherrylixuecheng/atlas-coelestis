import Coelestis.ContinuumMechanics.KolmogorovTrace

/-!
# FL-15 · From the trace flux to the longitudinal four-fifths estimate

There are two transverse components in dimension three. For one component
B is the mixed third moment and P is the derivative of the transverse
second moment. The two isotropic incompressibility identities are inputs.
The factor 4/5 follows by integration; it is not assumed in the balance.
-/

set_option autoImplicit false
open Set
namespace Coelestis.ContinuumMechanics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν G R : ℝ}

/-- Longitudinal and single-transverse data for the same separation.
Here D₂ denotes the derivative of the longitudinal second moment. -/
structure KHMIsotropy (A : KHMTrace H ν G R) where
  S₃ : ℝ → ℝ
  D₂ : ℝ → ℝ
  B : ℝ → ℝ
  P : ℝ → ℝ
  smooth₃ : ∀ s ∈ Icc 0 R, DifferentiableAt ℝ S₃ s
  smooth₂ : ∀ s ∈ Icc 0 R, DifferentiableAt ℝ D₂ s
  trace₃ : ∀ s ∈ Icc 0 R, A.T s = S₃ s + 2 * B s
  trace₂ : ∀ s ∈ Icc 0 R, A.D s = D₂ s + 2 * P s
  mixed : ∀ s ∈ Icc 0 R, 6 * B s = S₃ s + s * deriv S₃ s
  transverse : ∀ s ∈ Icc 0 R, 2 * P s = 3 * D₂ s + s * deriv D₂ s

/-- The isotropic tensor conversion, including the viscous term. -/
theorem khm_longitudinal_derivative {A : KHMTrace H ν G R} (I : KHMIsotropy A)
    {s : ℝ} (hs : s ∈ Icc 0 R) :
    HasDerivAt (fun r => r^4 * (I.S₃ r - 6 * ν * I.D₂ r))
      (3 * s^3 * (A.T s - 2 * ν * A.D s)) s := by
  have hd := ((hasDerivAt_id' s).pow 4).mul
    ((I.smooth₃ s hs).hasDerivAt.sub ((I.smooth₂ s hs).hasDerivAt.const_mul (6 * ν)))
  convert hd using 1
  norm_num
  rw [I.trace₃ s hs, I.trace₂ s hs]
  rw [show I.B s = (I.S₃ s + s * deriv I.S₃ s) / 6 by linarith [I.mixed s hs],
    I.transverse s hs]
  ring

/-- Forcing and viscous effects are kept separate. The forcing bound
shrinks linearly after dividing the third moment by separation. -/
theorem khm_four_fifths_error {A : KHMTrace H ν G R} (I : KHMIsotropy A)
    (U L : ℝ) (hu : ∀ s ∈ Icc 0 R, ‖A.u s‖ ≤ U)
    (hf : ∀ s ∈ Icc 0 R, ‖A.force s‖ ≤ L * s)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    |(I.S₃ r - 6 * ν * I.D₂ r) / r + (4/5 : ℝ) * (ν * G)| ≤ U * L * r / 4 := by
  let F := fun s => s^4 * (I.S₃ s - 6 * ν * I.D₂ s) + (4/5 : ℝ) * (ν * G) * s^5
  let D := fun s => 3 * s^3 * (A.T s - 2 * ν * A.D s + (4/3 : ℝ) * (ν * G) * s)
  let B := fun s : ℝ => U * L * s^6 / 4
  have dF (s : ℝ) (hs : s ∈ Icc 0 R) : HasDerivAt F (D s) s := by
    convert (khm_longitudinal_derivative I hs).add
      (((hasDerivAt_id' s).pow 5).const_mul ((4/5 : ℝ) * (ν * G))) using 1 <;>
      norm_num [F,D] <;> ring
  have dB (s : ℝ) : HasDerivAt B (3 * U * L * s^5 / 2) s := by
    convert ((((hasDerivAt_id' s).pow 6).const_mul (U * L)).div_const 4) using 1 <;>
      norm_num [B] <;> ring
  have hbound (s : ℝ) (hs : s ∈ Ico 0 R) : ‖D s‖ ≤ 3 * U * L * s^5 / 2 := by
    rcases hs.1.eq_or_lt with h | h
    · subst s
      simp [D]
    have ht := khm_four_thirds A U L hu hf (r := s) ⟨h,hs.2.le⟩
    unfold D
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 3 * s^3 by positivity)]
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3 * s^3)).trans_eq (by ring)
  have hb := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := R) (B := B) (B' := fun s => 3 * U * L * s^5 / 2)
    (f := F) (f' := D)
    (fun s hs => (dF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dF s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
    (by simp [F,B] : ‖F 0‖ ≤ B 0) dB hbound (show r ∈ Icc 0 R from ⟨hr.1.le,hr.2⟩)
  have he : F r = r^5 * ((I.S₃ r - 6 * ν * I.D₂ r) / r + (4/5 : ℝ) * (ν * G)) := by
    unfold F
    field_simp [hr.1.ne'] <;> ring
  rw [Real.norm_eq_abs, he, abs_mul, abs_of_pos (pow_pos hr.1 5)] at hb
  apply le_of_mul_le_mul_left _ (pow_pos hr.1 5)
  exact hb.trans_eq (by unfold B; ring)

end Coelestis.ContinuumMechanics
