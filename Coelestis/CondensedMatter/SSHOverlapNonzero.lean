import QM.Finite.Topology.SSH
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Neighbouring SSH overlaps never vanish on even grids with four or more points (CD-15)

Theory: the discrete Berry phase of the SSH lower band (CD-15.1) assumes that all overlaps of
neighbouring occupied vectors are nonzero.
Setting: positive unequal hoppings, a grid with `2 m` points and `m ≥ 2`.
Proved: under these conditions the overlap hypothesis is automatic, so the quantized value
holds without it.
Proof sketch: a zero overlap makes neighbouring hopping phases opposite, hence
`|z_k| sin θ' = -|z_{k+1}| sin θ`; neighbouring grid angles lie in one closed half circle, so
both sines vanish, which is impossible for `m ≥ 2`.
Not covered: the two-point grid, where the overlaps do vanish for `v < w`; odd grids.
Catalogue id: CD-15. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix QM.Finite ComplexConjugate

/-- Neighbouring sines on the `2 m`-point circle cannot cancel with positive weights. -/
theorem grid_sines_not_opposite {m : ℕ} (hm : 2 ≤ m) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {j : ℕ} (hj : j < m + m) :
    r * Real.sin (Real.pi * ((j : ℝ) + 1) / m) + s * Real.sin (Real.pi * j / m) ≠ 0 := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let a (i : ℕ) := Real.pi * (i : ℝ) / m
  have hNonneg {i : ℕ} (hi : i ≤ m) : 0 ≤ Real.sin (a i) := by
    have hiR : (i : ℝ) ≤ m := by exact_mod_cast hi
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [a]; positivity)
      ((div_le_iff₀ hmR).2 (mul_le_mul_of_nonneg_left hiR Real.pi_pos.le))
  have hPos {i : ℕ} (hi₀ : 0 < i) (hi₁ : i < m) : 0 < Real.sin (a i) := by
    have hiR : (i : ℝ) < m := by exact_mod_cast hi₁
    have hiPos : (0 : ℝ) < i := by exact_mod_cast hi₀
    exact Real.sin_pos_of_pos_of_lt_pi (by dsimp [a]; positivity)
      ((div_lt_iff₀ hmR).2 (mul_lt_mul_of_pos_left hiR Real.pi_pos))
  have hFirst {i : ℕ} (hi : i < m) : 0 < r * Real.sin (a (i + 1)) + s * Real.sin (a i) := by
    obtain rfl | hi₀ := i.eq_zero_or_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos hr (hPos (by omega) (by omega)))
        (mul_nonneg hs.le (hNonneg (by omega)))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le (hNonneg (by omega))) (mul_pos hs (hPos hi₀ hi))
  have hShift (i : ℕ) : Real.sin (a (m + i)) = -Real.sin (a i) := by
    rw [show a (m + i) = a i + Real.pi by dsimp [a]; push_cast; field_simp; ring,
      Real.sin_add_pi]
  change r * Real.sin (Real.pi * ((j : ℝ) + 1) / m) + s * Real.sin (a j) ≠ 0
  rw [show Real.pi * ((j : ℝ) + 1) / m = a (j + 1) by simp [a]]
  by_cases h : j < m
  · exact (hFirst h).ne'
  · let i := j - m
    have hji : j = m + i := by dsimp [i]; omega
    have hi : i < m := by dsimp [i]; omega
    rw [hji, Nat.add_assoc, hShift, hShift]
    have hp := hFirst hi
    linarith

/-- Imaginary part of the SSH hopping at the grid point with natural index `j`. -/
theorem sshHopping_natCast_im {L : ℕ} [NeZero L] (m : ℕ) (hm : 0 < m) (hL : L = m + m)
    (v w : ℝ) (j : ℕ) :
    (sshHopping v w (j : ZMod L)).im = w * Real.sin (Real.pi * j / m) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [sshHopping, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero, zero_add]
  have hArg : (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (L : ℂ)) =
      (Real.pi * (j : ℝ) / (m : ℝ) : ℝ) * Complex.I := by
    rw [hL]
    push_cast
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    <;> ring
  rw [hArg, Complex.exp_ofReal_mul_I_im]

/-- CD-15's overlap hypothesis is automatic on a `2 m`-point grid with `m ≥ 2`. -/
theorem ssh_overlapLink_ne_zero {L : ℕ} [NeZero L] {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hne : v ≠ w) (m : ℕ) (hm : 2 ≤ m) (hL : L = m + m) (k : ZMod L) :
    overlapLink (sshFrame v w) 1 k ≠ 0 := by
  let z (q : ZMod L) := sshHopping v w q
  let p (q : ZMod L) := z q / (‖z q‖ : ℂ)
  have hz (q : ZMod L) : z q ≠ 0 := by
    intro h
    have hNorm := congrArg norm (eq_neg_of_add_eq_zero_left
      (show (v : ℂ) + w * ZMod.stdAddChar q = 0 from h))
    exact hne (by simpa [ZMod.stdAddChar_apply, abs_of_pos hv, abs_of_pos hw] using hNorm)
  have hUnit (q : ZMod L) : conj (p q) * p q = 1 := by
    rw [Complex.conj_mul']
    simp [p, hz]
  let b : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hb : conj b = b := Complex.conj_ofReal _
  have hsq : b * b = (2 : ℂ)⁻¹ := by
    dsimp [b]
    rw [← Complex.ofReal_mul, ← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hEntry : overlapLink (sshFrame v w) 1 k =
      (1 + conj (p k) * p (k + 1)) / 2 := by
    unfold overlapLink
    rw [Matrix.det_unique]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change conj b * b + conj (-(b * p k)) * -(b * p (k + 1)) = _
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hb]
    linear_combination (1 + conj (p k) * p (k + 1)) * hsq
  intro h
  have hOpp : p k + p (k + 1) = 0 := by
    rw [hEntry, div_eq_zero_iff] at h
    rcases h with h | h
    · linear_combination p k * h - p (k + 1) * hUnit k
    · norm_num at h
  have hp₀ : (‖z k‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (hz k))
  have hp₁ : (‖z (k + 1)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (hz (k + 1)))
  change z k / (‖z k‖ : ℂ) + z (k + 1) / (‖z (k + 1)‖ : ℂ) = 0 at hOpp
  field_simp at hOpp
  have hIm := congrArg Complex.im hOpp
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_im, mul_zero, zero_mul, add_zero, zero_add] at hIm
  let j := k.val
  have he : (j : ZMod L) = k := ZMod.natCast_zmod_val k
  have he' : ((j + 1 : ℕ) : ZMod L) = k + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun q : ZMod L => q + 1) he
  have h0 : 0 < m := by omega
  rw [show (z k).im = w * Real.sin (Real.pi * j / m) by
    dsimp [z]; rw [← he, sshHopping_natCast_im m h0 hL],
    show (z (k + 1)).im = w * Real.sin (Real.pi * ((j : ℝ) + 1) / m) by
      dsimp [z]; rw [← he', sshHopping_natCast_im m h0 hL, Nat.cast_add, Nat.cast_one]] at hIm
  have hj : j < m + m := by simpa only [← hL] using k.val_lt
  apply grid_sines_not_opposite hm (norm_pos_iff.mpr (hz k))
    (norm_pos_iff.mpr (hz (k + 1))) hj
  apply (mul_right_inj' hw.ne').mp
  linear_combination hIm

/-- CD-15.1 without the overlap hypothesis: the discrete Berry phase of the SSH lower band on
an even grid of at least four points is `0` for `w < v` and `π` for `v < w`. -/
theorem ssh_berryPhase_of_four_le {L : ℕ} [NeZero L] {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hne : v ≠ w) (m : ℕ) (hm : 2 ≤ m) (hL : L = m + m) :
    (discreteBerryPhase (sshFrame v w : ZMod L → _) : Real.Angle) =
      if w < v then 0 else (Real.pi : Real.Angle) := by
  exact ssh_berryPhase hv hw hne m hL (ssh_overlapLink_ne_zero hv hw hne m hm hL)

end Coelestis.CondensedMatter
