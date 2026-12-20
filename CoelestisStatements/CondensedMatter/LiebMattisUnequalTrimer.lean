import CoelestisStatements.CondensedMatter.LiebMattisTrimer
import Mathlib

/-!
# CD-22 · Lieb–Mattis ordering for an unequal-exchange trimer

The polarized energy of the open spin-half trimer is (a+b)/4. In each
minority-spin block the shifted exchange is minus one half of the
weighted path Laplacian. Completing a square at its largest eigenvalue
a+b+√(a²−ab+b²) gives the exact ground energy for arbitrary positive
bond strengths. The equality conditions force both minority-spin block
sums and the polarized amplitudes to vanish, hence total spin one half.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- Largest eigenvalue of the weighted open-trimer path Laplacian. -/
noncomputable def unequalTrimerLaplaceTop (a b : ℝ) : ℝ :=
  a + b + Real.sqrt (a ^ 2 - a * b + b ^ 2)

/-- Exchange energy with the bonds adjacent to the minority-spin
coordinate block in the order `b,a`. -/
noncomputable def unequalTrimerEnergy (a b : ℝ) (v : Fin 8 → ℝ) : ℝ :=
  (a + b) / 4 * trimerNormSq v -
    (b * ((v 2 - v 3) ^ 2 + (v 5 - v 6) ^ 2) +
      a * ((v 4 - v 3) ^ 2 + (v 7 - v 6) ^ 2)) / 2

/-- Exact ground energy and spin for all positive open-trimer bond strengths. -/
theorem unequal_trimer_ground_spin_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let e := (a + b) / 4 - unequalTrimerLaplaceTop a b / 2
    (∀ v, e * trimerNormSq v ≤ unequalTrimerEnergy a b v) ∧
      (∃ v : Fin 8 → ℝ, v ≠ 0 ∧ unequalTrimerEnergy a b v = e * trimerNormSq v) ∧
      (∀ v, unequalTrimerEnergy a b v = e * trimerNormSq v →
        trimerTotalSpinSq v = fun i => 3 / 4 * v i) := by
  let s := Real.sqrt (a ^ 2 - a * b + b ^ 2)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ^ 2 = a ^ 2 - a * b + b ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (a - b), mul_nonneg ha.le hb.le])
  let L := unequalTrimerLaplaceTop a b
  let A := 2 * L / 3 - b
  let B := 2 * L / 3 - a
  have hL : L = a + b + s := rfl
  have hL₀ : 0 < L := by linarith
  have hA : 0 < A := by
    have htest : b / 2 - a < s := by
      by_contra! hh
      have hsq := pow_le_pow_left₀ hs₀ hh 2
      nlinarith [sq_pos_of_pos hb]
    dsimp [A]
    linarith
  have hAB : A * B = (L / 3) ^ 2 := by
    dsimp [A, B]
    rw [hL]
    linear_combination hs / 3
  let Q (x y z : ℝ) :=
    L / 3 * (x + y + z) ^ 2 + (A * (x - y) - L / 3 * (z - y)) ^ 2 / A
  have hQ (x y z : ℝ) : 0 ≤ Q x y z := by
    dsimp [Q]
    positivity
  have hblock (x y z : ℝ) :
      L * (x ^ 2 + y ^ 2 + z ^ 2) - b * (x - y) ^ 2 - a * (z - y) ^ 2 = Q x y z := by
    calc
      _ = L / 3 * (x + y + z) ^ 2 +
          (A * (x - y) ^ 2 - 2 * (L / 3) * (x - y) * (z - y) + B * (z - y) ^ 2) := by
        dsimp [A, B]
        ring
      _ = Q x y z := by
        dsimp [Q]
        have he : (A * (x - y) - L / 3 * (z - y)) ^ 2 / A =
            A * (x - y) ^ 2 - 2 * (L / 3) * (x - y) * (z - y) + B * (z - y) ^ 2 := by
          apply (div_eq_iff hA.ne').2
          linear_combination -(z - y) ^ 2 * hAB
        rw [he]
  have hgap (v : Fin 8 → ℝ) :
      2 * (unequalTrimerEnergy a b v - ((a + b) / 4 - L / 2) * trimerNormSq v) =
        L * (v 0 ^ 2 + v 1 ^ 2) + Q (v 2) (v 3) (v 4) + Q (v 5) (v 6) (v 7) := by
    rw [← hblock, ← hblock]
    unfold unequalTrimerEnergy trimerNormSq
    ring
  dsimp only
  change (∀ v, ((a + b) / 4 - L / 2) * trimerNormSq v ≤ unequalTrimerEnergy a b v) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro v
    linarith [hgap v, hQ (v 2) (v 3) (v 4), hQ (v 5) (v 6) (v 7),
      show 0 ≤ L * (v 0 ^ 2 + v 1 ^ 2) by positivity]
  · let u := L / 3
    let x := (2 * u - A) / 3
    let y := -(u + A) / 3
    let z := (2 * A - u) / 3
    let v : Fin 8 → ℝ := ![0, 0, x, y, z, 0, 0, 0]
    have hxy : x - y = u := by dsimp [x, y]; ring
    have hzy : z - y = A := by dsimp [z, y]; ring
    have hxyz : x + y + z = 0 := by dsimp [x, y, z]; ring
    refine ⟨v, ?_, ?_⟩
    · intro h
      have hx := congrFun h (2 : Fin 8)
      have hy := congrFun h (3 : Fin 8)
      norm_num [v] at hx hy
      rw [hx, hy, sub_self] at hxy
      dsimp [u] at hxy
      linarith
    · have hzero : Q x y z = 0 := by
        dsimp [Q]
        rw [hxyz, hxy, hzy]
        dsimp [u]
        rw [mul_comm A (L / 3)]
        simp
      have h := hgap v
      have hzero' : Q 0 0 0 = 0 := by simp [Q]
      change 2 * (unequalTrimerEnergy a b v - ((a + b) / 4 - L / 2) * trimerNormSq v) =
        L * ((0 : ℝ) ^ 2 + 0 ^ 2) + Q x y z + Q 0 0 0 at h
      rw [hzero, hzero'] at h
      change unequalTrimerEnergy a b v = ((a + b) / 4 - L / 2) * trimerNormSq v
      linarith only [h]
  · intro v hv
    have h := hgap v
    rw [hv, sub_self, mul_zero] at h
    have h01 : v 0 ^ 2 + v 1 ^ 2 = 0 := by
      have he : L * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
        linarith [hQ (v 2) (v 3) (v 4), hQ (v 5) (v 6) (v 7),
          show 0 ≤ L * (v 0 ^ 2 + v 1 ^ 2) by positivity]
      exact (mul_eq_zero.mp he).resolve_left hL₀.ne'
    have hv₀ : v 0 = 0 := eq_zero_of_pow_eq_zero
      (show v 0 ^ 2 = 0 by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have hv₁ : v 1 = 0 := eq_zero_of_pow_eq_zero
      (show v 1 ^ 2 = 0 by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have hblockzero (x y z : ℝ) (hq : Q x y z = 0) : x + y + z = 0 := by
      have hsquare : L / 3 * (x + y + z) ^ 2 = 0 := by
        linarith [show 0 ≤ L / 3 * (x + y + z) ^ 2 by positivity,
          show 0 ≤ (A * (x - y) - L / 3 * (z - y)) ^ 2 / A by positivity,
          show L / 3 * (x + y + z) ^ 2 +
            (A * (x - y) - L / 3 * (z - y)) ^ 2 / A = 0 from hq]
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsquare).resolve_left (by positivity))
    rw [h01, mul_zero, zero_add] at h
    have h₂ := hblockzero (v 2) (v 3) (v 4)
      (by linarith [hQ (v 2) (v 3) (v 4), hQ (v 5) (v 6) (v 7)])
    have h₅ := hblockzero (v 5) (v 6) (v 7)
      (by linarith [hQ (v 2) (v 3) (v 4), hQ (v 5) (v 6) (v 7)])
    funext i
    fin_cases i <;> norm_num [trimerTotalSpinSq, hv₀, hv₁, h₂, h₅]

end Coelestis.CondensedMatter
