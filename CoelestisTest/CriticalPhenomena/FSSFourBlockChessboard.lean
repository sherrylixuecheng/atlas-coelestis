import Coelestis.CriticalPhenomena.FSSFourBlockChessboard

/-! # CP-89 tests

* Original: independent one-state halves (`S = ∅`) attain equality in the chessboard bound.
* Coupled two-state reflection planes: `ι = Bool` carries an Ising spin `±1`, one coupling
  `J = 1` across each cut, and block weights `(xy)²`. Both cut representations, positivity and the
  coupling sign are proved, and `fss_four_block_chessboard` is applied with nothing abstract
  except the block labels. Known answer: the transfer sum is `2e + 2/e`. -/

set_option autoImplicit false
open Coelestis.CriticalPhenomena Matrix
open scoped Matrix BigOperators

private def fourWeights (a b c d : ℝ) : ℝ := (a * b * c * d) ^ 2

example (a b c d : ℝ) :
    fourWeights a b c d ^ 4 =
      fourWeights a a a a * fourWeights b b b b * fourWeights c c c c * fourWeights d d d d := by
  unfold fourWeights
  ring

example (a b c d : ℝ) :
    fourWeights a b c d ^ 4 ≤
      fourWeights a a a a * fourWeights b b b b * fourWeights c c c c * fourWeights d d d d := by
  let W (x y : ℝ) (_ : Unit) : ℝ := (x * y) ^ 2
  apply fss_four_block_chessboard (ι := Unit) (κ := Unit)
    ∅ ∅ (fun _ => 0) (fun _ => 0) (by simp) (by simp) (fun _ _ => 0) (fun _ _ => 0)
    W W fourWeights (fun _ _ _ _ => sq_nonneg _) _ _ a b c d
  all_goals
    intro p q r s
    simp [fourWeights, W, dotProduct, Matrix.mulVec] <;> ring

namespace CoelestisTest.CriticalPhenomena.FSSFourBlockChessboard

/-- Ising spin on the two states of a reflection plane. -/
private noncomputable def spin : Unit → Bool → ℝ := fun _ i => if i then 1 else -1

/-- Transfer weight across one cut with coupling `J = 1`. -/
private noncomputable def M (i j : Bool) : ℝ :=
  Real.exp (∑ k ∈ ({()} : Finset Unit), (1 : ℝ) * (spin k i * spin k j))

private noncomputable def K : ℝ := ∑ i, ∑ j, M i j

/-- Four-block partition function. -/
private noncomputable def Zc (a b c d : ℝ) : ℝ := (a * b * c * d) ^ 2 * K

private theorem K_nonneg : 0 ≤ K :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- Headline theorem (CP-89) on coupled two-state planes. -/
example (a b c d : ℝ) :
    Zc a b c d ^ 4 ≤ Zc a a a a * Zc b b b b * Zc c c c c * Zc d d d d :=
  fss_four_block_chessboard (ι := Bool) (κ := Unit) {()} {()} (fun _ => 1) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) spin spin
    (fun x y _ => (x * y) ^ 2) (fun x y _ => (x * y) ^ 2) Zc
    (fun _ _ _ _ => mul_nonneg (sq_nonneg _) K_nonneg)
    (fun a b c d => by
      simp only [Zc, K, M, dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_bool]
      ring)
    (fun a b c d => by
      simp only [Zc, K, M, dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_bool]
      ring)
    a b c d

/-- Known answer: the transfer sum over aligned and anti-aligned spins is `2e + 2/e`. -/
example : K = 2 * Real.exp 1 + 2 * Real.exp (-1) := by
  simp [K, M, spin, Fintype.sum_bool] <;> ring

end CoelestisTest.CriticalPhenomena.FSSFourBlockChessboard
