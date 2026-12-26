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
Catalogue id: CD-15. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix QM.Finite ComplexConjugate

/-- Neighbouring sines on the `2 m`-point circle cannot cancel with positive weights. -/
theorem grid_sines_not_opposite {m : ℕ} (hm : 2 ≤ m) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {j : ℕ} (hj : j < m + m) :
    r * Real.sin (Real.pi * ((j : ℝ) + 1) / m) + s * Real.sin (Real.pi * j / m) ≠ 0 := by
  have hmPos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hHalf : ∀ i : ℕ, i < m →
      r * Real.sin (Real.pi * ((i : ℝ) + 1) / m) + s * Real.sin (Real.pi * i / m) ≠ 0 := by
    intro i hi hZero
    have hiReal : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
    have hiNonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hNext : 0 ≤ Real.sin (Real.pi * ((i : ℝ) + 1) / m) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [div_le_iff₀ hmPos]
      exact mul_le_mul_of_nonneg_left hiReal Real.pi_pos.le
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      have hStep : 0 < Real.sin (Real.pi * (((0 : ℕ) : ℝ) + 1) / m) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        rw [div_lt_iff₀ hmPos]
        have hTwo : (2 : ℝ) ≤ m := by exact_mod_cast hm
        push_cast
        nlinarith [Real.pi_pos]
      have hBase : Real.sin (Real.pi * ((0 : ℕ) : ℝ) / m) = 0 := by simp
      rw [hBase, mul_zero, add_zero] at hZero
      exact (mul_pos hr hStep).ne' hZero
    · have hiPos : (0 : ℝ) < i := Nat.cast_pos.mpr hi0
      have hHere : 0 < Real.sin (Real.pi * i / m) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        rw [div_lt_iff₀ hmPos]
        exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
      have := mul_pos hs hHere
      have := mul_nonneg hr.le hNext
      linarith
  rcases lt_or_ge j m with hLow | hHigh
  · exact hHalf j hLow
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hHigh
    have hi : i < m := by omega
    have hFirst : Real.sin (Real.pi * (((m + i : ℕ) : ℝ) + 1) / m) =
        -Real.sin (Real.pi * ((i : ℝ) + 1) / m) := by
      rw [← Real.sin_add_pi]
      congr 1
      push_cast
      field_simp
      ring
    have hSecond : Real.sin (Real.pi * ((m + i : ℕ) : ℝ) / m) =
        -Real.sin (Real.pi * i / m) := by
      rw [← Real.sin_add_pi]
      congr 1
      push_cast
      field_simp
      ring
    rw [hFirst, hSecond]
    intro hZero
    exact hHalf i hi (by linear_combination -hZero)

/-- Imaginary part of the SSH hopping at the grid point with natural index `j`. -/
theorem sshHopping_natCast_im {L : ℕ} [NeZero L] (m : ℕ) (hm : 0 < m) (hL : L = m + m)
    (v w : ℝ) (j : ℕ) :
    (sshHopping v w (j : ZMod L)).im = w * Real.sin (Real.pi * j / m) := by
  have hmNe : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hArg : 2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (L : ℂ) =
      ((Real.pi * j / m : ℝ) : ℂ) * Complex.I := by
    rw [hL]
    push_cast
    field_simp
    ring
  unfold sshHopping
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, hArg, Complex.add_im, Complex.ofReal_im,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, zero_add]

/-- CD-15's overlap hypothesis is automatic on a `2 m`-point grid with `m ≥ 2`. -/
theorem ssh_overlapLink_ne_zero {L : ℕ} [NeZero L] {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hne : v ≠ w) (m : ℕ) (hm : 2 ≤ m) (hL : L = m + m) (k : ZMod L) :
    overlapLink (sshFrame v w) 1 k ≠ 0 := by
  intro hZero
  let z := sshHopping v w k
  let z' := sshHopping v w (k + 1)
  let a := sshFrame v w k 0 ()
  let b := sshFrame v w k 1 ()
  let a' := sshFrame v w (k + 1) 0 ()
  let b' := sshFrame v w (k + 1) 1 ()
  -- entrywise form of the lower-band equations
  have hData (q : ZMod L) :
      conj (sshFrame v w q 0 ()) * sshFrame v w q 0 () +
          conj (sshFrame v w q 1 ()) * sshFrame v w q 1 () = 1 ∧
        conj (sshHopping v w q) * sshFrame v w q 1 () =
          -(‖sshHopping v w q‖ : ℂ) * sshFrame v w q 0 () ∧
        sshHopping v w q * sshFrame v w q 0 () =
          -(‖sshHopping v w q‖ : ℂ) * sshFrame v w q 1 () := by
    obtain ⟨hNorm, hEigen⟩ := sshFrame_lowerBand hv hw hne q
    have h00 := congrFun (congrFun hNorm ()) ()
    have h0 := congrFun (congrFun hEigen 0) ()
    have h1 := congrFun (congrFun hEigen 1) ()
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, sshHamiltonian, Matrix.smul_apply, smul_eq_mul] at h00 h0 h1
    simp at h0 h1
    exact ⟨h00, by linear_combination h0, by linear_combination h1⟩
  have hNonzero (q : ZMod L) : sshHopping v w q ≠ 0 := by
    intro h
    have hNorm := congrArg norm (eq_neg_of_add_eq_zero_left h)
    apply hne
    simpa [ZMod.stdAddChar_apply, abs_of_pos hv, abs_of_pos hw] using hNorm
  obtain ⟨hUnit, _, hUp⟩ := hData k
  obtain ⟨hUnit', _, hUp'⟩ := hData (k + 1)
  change conj a * a + conj b * b = 1 at hUnit
  change conj a' * a' + conj b' * b' = 1 at hUnit'
  change z * a = -(‖z‖ : ℂ) * b at hUp
  change z' * a' = -(‖z'‖ : ℂ) * b' at hUp'
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr (hNonzero k)
  have hr' : 0 < ‖z'‖ := norm_pos_iff.mpr (hNonzero (k + 1))
  have hrC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrC' : (‖z'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'.ne'
  have ha : a ≠ 0 := by
    intro h
    rw [h, mul_zero] at hUp
    have hb : b = 0 := by simpa [hrC] using hUp.symm
    simp [h, hb] at hUnit
  have ha' : a' ≠ 0 := by
    intro h
    rw [h, mul_zero] at hUp'
    have hb : b' = 0 := by simpa [hrC'] using hUp'.symm
    simp [h, hb] at hUnit'
  have hOverlap : conj a * a' + conj b * b' = 0 := by
    have hEntry : overlapLink (sshFrame v w) 1 k =
        ((sshFrame v w k)ᴴ * sshFrame v w (k + 1)) () () := Matrix.det_unique _
    rw [hEntry] at hZero
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using hZero
  have hUpConj : conj z * conj a = -(‖z‖ : ℂ) * conj b := by
    have h := congrArg conj hUp
    simpa only [map_mul, map_neg, Complex.conj_ofReal] using h
  have hProduct : conj z * z' = -((‖z‖ : ℂ) * (‖z'‖ : ℂ)) := by
    have hFactor : conj a * a' * (conj z * z' + (‖z‖ : ℂ) * (‖z'‖ : ℂ)) = 0 := by
      linear_combination (z' * a') * hUpConj - (‖z‖ : ℂ) * conj b * hUp' +
        (‖z‖ : ℂ) * (‖z'‖ : ℂ) * hOverlap
    have hLeft : conj a * a' ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr ha) ha'
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hFactor).resolve_left hLeft)
  have hOpposite : (‖z‖ : ℂ) * z' + (‖z'‖ : ℂ) * z = 0 := by
    have hSquare := Complex.conj_mul' z
    refine (mul_eq_zero.mp (?_ : (‖z‖ : ℂ) * ((‖z‖ : ℂ) * z' + (‖z'‖ : ℂ) * z) = 0)).resolve_left
      hrC
    linear_combination -z' * hSquare + z * hProduct
  have hImag := congrArg Complex.im hOpposite
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.zero_im] at hImag
  have hIndex : ((k.val : ℕ) : ZMod L) = k := ZMod.natCast_zmod_val k
  have hIndex' : ((k.val + 1 : ℕ) : ZMod L) = k + 1 := by
    rw [Nat.cast_add, Nat.cast_one, hIndex]
  have hz : z.im = w * Real.sin (Real.pi * (k.val : ℝ) / m) := by
    have h := sshHopping_natCast_im (L := L) m (by omega) hL v w k.val
    rwa [hIndex] at h
  have hz' : z'.im = w * Real.sin (Real.pi * ((k.val : ℝ) + 1) / m) := by
    have h := sshHopping_natCast_im (L := L) m (by omega) hL v w (k.val + 1)
    rw [hIndex', Nat.cast_add, Nat.cast_one] at h
    exact h
  rw [hz, hz'] at hImag
  have hRange : k.val < m + m := hL ▸ ZMod.val_lt k
  refine grid_sines_not_opposite hm hr hr' hRange ?_
  refine (mul_eq_zero.mp (?_ : w * _ = 0)).resolve_left hw.ne'
  linear_combination hImag

/-- CD-15.1 without the overlap hypothesis: the discrete Berry phase of the SSH lower band on
an even grid of at least four points is `0` for `w < v` and `π` for `v < w`. -/
theorem ssh_berryPhase_of_four_le {L : ℕ} [NeZero L] {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hne : v ≠ w) (m : ℕ) (hm : 2 ≤ m) (hL : L = m + m) :
    (discreteBerryPhase (sshFrame v w : ZMod L → _) : Real.Angle) =
      if w < v then 0 else (Real.pi : Real.Angle) :=
  ssh_berryPhase hv hw hne m hL (ssh_overlapLink_ne_zero hv hw hne m hm hL)

end Coelestis.CondensedMatter
