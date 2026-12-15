import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

 
noncomputable section
open Matrix
open scoped ComplexOrder
namespace FiniteRecords
variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type*) := Matrix n n ℂ
abbrev Uni (n : Type*) [Fintype n] [DecidableEq n] := Matrix.unitaryGroup n ℂ

def rep (U : Uni n) (f : n → ℝ) : Mat n :=
  (U : Mat n) * diagonal (fun i => (f i : ℂ)) * star (U : Mat n)

theorem spectralRep {H : Mat n} (h : H.IsHermitian) :
    rep h.eigenvectorUnitary h.eigenvalues = H := h.spectral_theorem.symm

theorem rep_add (U : Uni n) (f g : n → ℝ) :
    rep U (fun i => f i + g i) = rep U f + rep U g := by
  unfold rep
  simp only [Complex.ofReal_add]
  rw [← diagonal_add (fun i => (f i : ℂ)) (fun i => (g i : ℂ)), mul_add, add_mul]

theorem rep_sub (U : Uni n) (f g : n → ℝ) :
    rep U (fun i => f i - g i) = rep U f - rep U g := by
  unfold rep
  simp only [Complex.ofReal_sub]
  rw [← diagonal_sub (fun i => (f i : ℂ)) (fun i => (g i : ℂ)), mul_sub, sub_mul]

private theorem cancelL (U : Uni n) (M : Mat n) :
    star (U : Mat n) * ((U : Mat n) * M) = M := by
  rw [← mul_assoc, Unitary.coe_star_mul_self, one_mul]

private theorem cancelR (U : Uni n) (M : Mat n) :
    (U : Mat n) * (star (U : Mat n) * M) = M := by
  rw [← mul_assoc, Unitary.mul_star_self_of_mem U.2, one_mul]

theorem rep_sq (U : Uni n) (f : n → ℝ) :
    rep U (fun i => f i ^ 2) = rep U f * rep U f := by
  unfold rep
  simp only [pow_two, Complex.ofReal_mul]
  rw [← diagonal_mul_diagonal (fun i => (f i : ℂ)) (fun i => (f i : ℂ))]
  simp only [mul_assoc, cancelL]

theorem rep_one (U : Uni n) : rep U (fun _ => 1) = 1 := by
  simp [rep, diagonal_one]

theorem rep_scale (U : Uni n) (t : ℝ) (f : n → ℝ) :
    rep U (fun i => t * f i) = (t : ℂ) • rep U f := by
  unfold rep
  simp only [Complex.ofReal_mul]
  rw [show (fun i => (t : ℂ) * f i) = (t : ℂ) • (fun i => (f i : ℂ)) from rfl,
    diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem rep_const (U : Uni n) (t : ℝ) :
    rep U (fun _ => t) = (t : ℂ) • (1 : Mat n) := by
  simpa only [mul_one, rep_one] using rep_scale U t (fun _ => 1)

theorem rep_pos_iff (U : Uni n) (f : n → ℝ) :
    (rep U f).PosSemidef ↔ ∀ i, 0 ≤ f i := by
  constructor
  · intro h
    have hh := h.conjTranspose_mul_mul_same (U : Mat n)
    change (star (U : Mat n) * ((U : Mat n) * _ * star (U : Mat n)) * (U : Mat n)).PosSemidef at hh
    simp only [mul_assoc, cancelL, Unitary.coe_star_mul_self, mul_one] at hh
    exact fun i => Complex.zero_le_real.mp (posSemidef_diagonal_iff.mp hh i)
  · intro h
    exact (Matrix.PosSemidef.diagonal (d := fun i => (f i : ℂ))
      (fun i => Complex.zero_le_real.mpr (h i))).mul_mul_conjTranspose_same _

 
theorem rep_congr_fun (U V : Uni n) (s t : n → ℝ) (h : rep U s = rep V t) (f : ℝ → ℝ) :
    rep U (fun i => f (s i)) = rep V (fun i => f (t i)) := by
  let W : Mat n := star (U : Mat n) * (V : Mat n)
  have inter : diagonal (fun i => (s i : ℂ)) * W = W * diagonal (fun i => (t i : ℂ)) := by
    have he := congrArg (fun M : Mat n => star (U : Mat n) * M * (V : Mat n)) h
    simp only [rep, mul_assoc, cancelL, Unitary.coe_star_mul_self, mul_one] at he
    simpa only [W, mul_assoc, Unitary.coe_star_mul_self, mul_one] using he
  have inter' : diagonal (fun i => (f (s i) : ℂ)) * W = W * diagonal (fun i => (f (t i) : ℂ)) := by
    ext i j
    have he := congrArg (fun M : Mat n => M i j) inter
    simp only [diagonal_mul, mul_diagonal] at he ⊢
    by_cases hz : W i j = 0
    · simp [hz]
    · rw [mul_comm (W i j)] at he
      have hst : s i = t j := Complex.ofReal_injective (mul_right_cancel₀ hz he)
      rw [hst, mul_comm]
  have he := congrArg (fun M : Mat n => (U : Mat n) * M * star (V : Mat n)) inter'
  simpa only [W, rep, mul_assoc, cancelR, Unitary.mul_star_self_of_mem V.2, mul_one] using he

#print axioms rep_congr_fun
#print axioms rep_pos_iff
end FiniteRecords
