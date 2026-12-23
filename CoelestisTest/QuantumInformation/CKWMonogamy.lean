import Coelestis.QuantumInformation.CKWMonogamy

/-!
# QI-28 · Tests for Coffman–Kundu–Wootters monogamy

Known answers for the two standard three-qubit states. The amplitudes are written as real
numbers `w` and `g` with `w² = 1/3` and `g² = 1/2`, so that the states are normalised. The
non-vacuity checks below instantiate them with `(√3)⁻¹` and `(√2)⁻¹`.

* W state `w(|001⟩ + |010⟩ + |100⟩)`: `Det ψ = 0`, `C²(ρ_AB) = C²(ρ_AC) = 4/9` and
  `4 det ρ_A = 8/9`, so the monogamy inequality is an equality.
* GHZ state `g(|000⟩ + |111⟩)`: `C(ρ_AB) = C(ρ_AC) = 0`, `4 det ρ_A = 1`, and the residual
  three-tangle `4 |Det ψ|` is `1`.

The W state also shows that the concurrence definition is not degenerate: `C(ρ_AB) = 2/3 > 0`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.CKWMonogamyTest

open Coelestis.QuantumInformation

noncomputable section

private theorem complex_sq_eq_reciprocal {x : ℝ} {n : ℕ} (h : x ^ 2 = 1 / (n : ℝ)) :
    (x : ℂ) ^ 2 = 1 / (n : ℂ) := by
  rw [← Complex.ofReal_pow, h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]

/-- W-type amplitudes `w(|001⟩ + |010⟩ + |100⟩)`. -/
private def wState (w : ℝ) (x : Fin 2 × Fin 2 × Fin 2) : ℂ :=
  ![![![0, (w : ℂ)], ![(w : ℂ), 0]], ![![(w : ℂ), 0], ![0, 0]]] x.1 x.2.1 x.2.2

/-- GHZ-type amplitudes `g(|000⟩ + |111⟩)`. -/
private def ghzState (g : ℝ) (x : Fin 2 × Fin 2 × Fin 2) : ℂ :=
  ![![![(g : ℂ), 0], ![0, 0]], ![![0, 0], ![0, (g : ℂ)]]] x.1 x.2.1 x.2.2

/-! ### W state -/

private theorem wState_hyperdet (w : ℝ) : ckwHyperdet (wState w) = 0 := by
  simp [ckwHyperdet, wState]

private theorem wState_trace_AB (w : ℝ) (hw : w ^ 2 = 1 / 3) :
    (ckwRhoAB (wState w) * ckwSpinFlip (ckwRhoAB (wState w))).trace = ((4 / 9 : ℝ) : ℂ) := by
  have hs : star (w : ℂ) = w := Complex.conj_ofReal w
  have hwC : (w : ℂ) ^ 2 = 1 / 3 := complex_sq_eq_reciprocal (n := 3) hw
  rw [ckwRhoAB, ckw_trace_spinFlip_eq, ckw_trace_conjTranspose_mul_self]
  simp only [ckwTau_apply, ckwVecAB_apply, wState, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_add, star_sub, star_neg, star_mul', star_zero, hs]
  push_cast
  linear_combination (4 * (w : ℂ) ^ 2 + 4 / 3) * hwC

private theorem wState_trace_AC (w : ℝ) (hw : w ^ 2 = 1 / 3) :
    (ckwRhoAC (wState w) * ckwSpinFlip (ckwRhoAC (wState w))).trace = ((4 / 9 : ℝ) : ℂ) := by
  have hs : star (w : ℂ) = w := Complex.conj_ofReal w
  have hwC : (w : ℂ) ^ 2 = 1 / 3 := complex_sq_eq_reciprocal (n := 3) hw
  rw [ckwRhoAC, ckw_trace_spinFlip_eq, ckw_trace_conjTranspose_mul_self]
  simp only [ckwTau_apply, ckwVecAC_apply, wState, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_add, star_sub, star_neg, star_mul', star_zero, hs]
  push_cast
  linear_combination (4 * (w : ℂ) ^ 2 + 4 / 3) * hwC

private theorem wState_tangle (w : ℝ) (hw : w ^ 2 = 1 / 3) : ckwTangleA (wState w) = 8 / 9 := by
  have hs : star (w : ℂ) = w := Complex.conj_ofReal w
  have hwC : (w : ℂ) ^ 2 = 1 / 3 := complex_sq_eq_reciprocal (n := 3) hw
  have hdet : (ckwRhoA (wState w)).det = ((2 / 9 : ℝ) : ℂ) := by
    rw [ckwRhoA, Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, ckwVecA_apply, wState, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, hs]
    push_cast
    linear_combination (2 * (w : ℂ) ^ 2 + 2 / 3) * hwC
  rw [ckwTangleA, hdet, Complex.ofReal_re]
  norm_num

private theorem wState_concurrence_sq_AB (w : ℝ) (hw : w ^ 2 = 1 / 3) :
    ckwWoottersConcurrence (ckwRhoAB (wState w)) ^ 2 = 4 / 9 := by
  rw [ckw_concurrence_sq_AB, wState_trace_AB w hw, wState_hyperdet, norm_zero, Complex.ofReal_re]
  norm_num

private theorem wState_concurrence_sq_AC (w : ℝ) (hw : w ^ 2 = 1 / 3) :
    ckwWoottersConcurrence (ckwRhoAC (wState w)) ^ 2 = 4 / 9 := by
  rw [ckw_concurrence_sq_AC, wState_trace_AC w hw, wState_hyperdet, norm_zero, Complex.ofReal_re]
  norm_num

/-- For the W state the CKW inequality is an equality. -/
private theorem wState_monogamy_eq (w : ℝ) (hw : w ^ 2 = 1 / 3) :
    ckwWoottersConcurrence (ckwRhoAB (wState w)) ^ 2
      + ckwWoottersConcurrence (ckwRhoAC (wState w)) ^ 2 = ckwTangleA (wState w) := by
  rw [wState_concurrence_sq_AB w hw, wState_concurrence_sq_AC w hw, wState_tangle w hw]
  norm_num

/-! ### GHZ state -/

private theorem ghzState_hyperdet (g : ℝ) (hg : g ^ 2 = 1 / 2) :
    ckwHyperdet (ghzState g) = ((1 / 4 : ℝ) : ℂ) := by
  have hgC : (g : ℂ) ^ 2 = 1 / 2 := complex_sq_eq_reciprocal (n := 2) hg
  simp only [ckwHyperdet, ghzState, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination ((g : ℂ) ^ 2 + 1 / 2) * hgC

private theorem ghzState_trace_AB (g : ℝ) (hg : g ^ 2 = 1 / 2) :
    (ckwRhoAB (ghzState g) * ckwSpinFlip (ckwRhoAB (ghzState g))).trace
      = ((1 / 2 : ℝ) : ℂ) := by
  have hs : star (g : ℂ) = g := Complex.conj_ofReal g
  have hgC : (g : ℂ) ^ 2 = 1 / 2 := complex_sq_eq_reciprocal (n := 2) hg
  rw [ckwRhoAB, ckw_trace_spinFlip_eq, ckw_trace_conjTranspose_mul_self]
  simp only [ckwTau_apply, ckwVecAB_apply, ghzState, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_add, star_sub, star_neg, star_mul', star_zero, hs]
  push_cast
  linear_combination (2 * (g : ℂ) ^ 2 + 1) * hgC

private theorem ghzState_trace_AC (g : ℝ) (hg : g ^ 2 = 1 / 2) :
    (ckwRhoAC (ghzState g) * ckwSpinFlip (ckwRhoAC (ghzState g))).trace
      = ((1 / 2 : ℝ) : ℂ) := by
  have hs : star (g : ℂ) = g := Complex.conj_ofReal g
  have hgC : (g : ℂ) ^ 2 = 1 / 2 := complex_sq_eq_reciprocal (n := 2) hg
  rw [ckwRhoAC, ckw_trace_spinFlip_eq, ckw_trace_conjTranspose_mul_self]
  simp only [ckwTau_apply, ckwVecAC_apply, ghzState, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_add, star_sub, star_neg, star_mul', star_zero, hs]
  push_cast
  linear_combination (2 * (g : ℂ) ^ 2 + 1) * hgC

private theorem ghzState_tangle (g : ℝ) (hg : g ^ 2 = 1 / 2) : ckwTangleA (ghzState g) = 1 := by
  have hs : star (g : ℂ) = g := Complex.conj_ofReal g
  have hgC : (g : ℂ) ^ 2 = 1 / 2 := complex_sq_eq_reciprocal (n := 2) hg
  have hdet : (ckwRhoA (ghzState g)).det = ((1 / 4 : ℝ) : ℂ) := by
    rw [ckwRhoA, Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, ckwVecA_apply, ghzState, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, hs]
    push_cast
    linear_combination ((g : ℂ) ^ 2 + 1 / 2) * hgC
  rw [ckwTangleA, hdet, Complex.ofReal_re]
  norm_num

private theorem ghzState_concurrence_AB (g : ℝ) (hg : g ^ 2 = 1 / 2) :
    ckwWoottersConcurrence (ckwRhoAB (ghzState g)) = 0 := by
  have h : ckwWoottersConcurrence (ckwRhoAB (ghzState g)) ^ 2 = 0 := by
    rw [ckw_concurrence_sq_AB, ghzState_trace_AB g hg, ghzState_hyperdet g hg, Complex.ofReal_re,
      Complex.norm_of_nonneg (r := 1 / 4) (by norm_num)]
    norm_num
  exact (pow_eq_zero_iff two_ne_zero).1 h

private theorem ghzState_concurrence_AC (g : ℝ) (hg : g ^ 2 = 1 / 2) :
    ckwWoottersConcurrence (ckwRhoAC (ghzState g)) = 0 := by
  have h : ckwWoottersConcurrence (ckwRhoAC (ghzState g)) ^ 2 = 0 := by
    rw [ckw_concurrence_sq_AC, ghzState_trace_AC g hg, ghzState_hyperdet g hg, Complex.ofReal_re,
      Complex.norm_of_nonneg (r := 1 / 4) (by norm_num)]
    norm_num
  exact (pow_eq_zero_iff two_ne_zero).1 h

/-- For GHZ the whole A|BC tangle is residual three-tangle. -/
private theorem ghzState_residual (g : ℝ) (hg : g ^ 2 = 1 / 2) :
    4 * ‖ckwHyperdet (ghzState g)‖ = 1 := by
  rw [ghzState_hyperdet g hg, Complex.norm_of_nonneg (r := 1 / 4) (by norm_num)]
  norm_num

/-! ### Non-vacuity: normalised amplitudes exist -/

private theorem inv_sqrt_three_sq : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by
  rw [inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  norm_num

private theorem inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- The normalised W state has strictly positive AB concurrence (`= 2/3`). -/
example : 0 < ckwWoottersConcurrence (ckwRhoAB (wState (Real.sqrt 3)⁻¹)) := by
  have hsq := wState_concurrence_sq_AB _ inv_sqrt_three_sq
  have hnn : 0 ≤ ckwWoottersConcurrence (ckwRhoAB (wState (Real.sqrt 3)⁻¹)) := le_max_left _ _
  rcases hnn.lt_or_eq with hpos | hzero
  · exact hpos
  · rw [← hzero] at hsq
    norm_num at hsq

/-- The normalised GHZ state has zero two-qubit concurrences and unit A|BC tangle. -/
example : ckwWoottersConcurrence (ckwRhoAB (ghzState (Real.sqrt 2)⁻¹)) = 0
    ∧ ckwTangleA (ghzState (Real.sqrt 2)⁻¹) = 1 :=
  ⟨ghzState_concurrence_AB _ inv_sqrt_two_sq, ghzState_tangle _ inv_sqrt_two_sq⟩

/-- Through `ckw_residual_tangle`: for the normalised GHZ state the residual three-tangle
`4 |Det ψ|` is the full A|BC tangle `1`. -/
example : 4 * ‖ckwHyperdet (ghzState (Real.sqrt 2)⁻¹)‖ = 1 := by
  rw [← ckw_residual_tangle, ghzState_tangle _ inv_sqrt_two_sq,
    ghzState_concurrence_AB _ inv_sqrt_two_sq, ghzState_concurrence_AC _ inv_sqrt_two_sq]
  norm_num

end

end Coelestis.QuantumInformation.CKWMonogamyTest
