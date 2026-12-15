import Mathlib.Analysis.Matrix.Order
import BiasedQueries
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace FiniteRecords
variable {n : Type*} [Fintype n] [DecidableEq n]

def ev (M R : Mat n) : ℝ := (trace (M*R)).re

theorem ev_add (M N R : Mat n) : ev (M+N) R = ev M R + ev N R := by
  simp [ev, add_mul, trace_add]

theorem ev_sub (M N R : Mat n) : ev (M-N) R = ev M R - ev N R := by
  simp [ev, sub_mul, trace_sub]

theorem ev_scale (c : ℝ) (M R : Mat n) : ev ((c:ℂ) • M) R = c * ev M R := by
  simp [ev, Matrix.smul_mul, trace_smul]

theorem ev_add_right (M N R : Mat n) : ev M (N+R) = ev M N + ev M R := by
  simp [ev, mul_add, trace_add]

theorem ev_sub_right (M N R : Mat n) : ev M (N-R) = ev M N - ev M R := by
  simp [ev, mul_sub, trace_sub]

theorem ev_nonneg {M R : Mat n} (hM : M.PosSemidef) (hR : R.PosSemidef) :
    0 ≤ ev M R := by
  let S := CFC.sqrt R
  have hS : Sᴴ = S := (CFC.sqrt_nonneg R).isSelfAdjoint.star_eq
  have h := hM.conjTranspose_mul_mul_same S
  rw [hS] at h
  have t : 0 ≤ (trace (S * M * S)).re := (RCLike.nonneg_iff.mp h.trace_nonneg).1
  rw [trace_mul_cycle, CFC.sqrt_mul_sqrt_self R hR.nonneg, trace_mul_comm] at t
  exact t

theorem ev_le_of_dom {M N R : Mat n} (h : (N-M).PosSemidef) (hr : R.PosSemidef) :
    ev M R ≤ ev N R := by
  have ht := ev_nonneg h hr
  rw [ev_sub] at ht
  linarith

theorem rep_mul (U : Uni n) (f g : n → ℝ) :
    rep U (fun i => f i * g i) = rep U f * rep U g := by
  unfold rep
  simp only [Complex.ofReal_mul]
  rw [← diagonal_mul_diagonal (fun i => (f i : ℂ)) (fun i => (g i : ℂ))]
  have cancel (L : Mat n) : star (U : Mat n) * ((U : Mat n) * L) = L := by
    rw [← mul_assoc,Unitary.coe_star_mul_self,one_mul]
  simp only [mul_assoc,cancel]

theorem rep_herm (U : Uni n) (x : n → ℝ) : (rep U x).IsHermitian := by
  change (rep U x)ᴴ = _
  simp [rep, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, mul_assoc,
    Matrix.star_eq_conjTranspose, Pi.star_def, Function.comp_def]

def xsign (u : ℝ) := if 0≤u then (1:ℝ) else -1

 
theorem optimalSign (L : Mat n) (hL : L.IsHermitian) :
    ∃ S : Mat n, S.IsHermitian ∧ S*S=1 ∧
      ((1:Mat n)-S).PosSemidef ∧ ((1:Mat n)+S).PosSemidef ∧
      ∀ O : Mat n, ((1:Mat n)-O).PosSemidef → ((1:Mat n)+O).PosSemidef →
        ev O L ≤ ev S L := by
  let U := hL.eigenvectorUnitary
  let x := hL.eigenvalues
  let S := rep U (fun i => xsign (x i))
  let P := rep U (fun i => max (x i) 0)
  let N := rep U (fun i => max (-x i) 0)
  have hp : P.PosSemidef := (rep_pos_iff _ _).mpr (fun _ => le_max_right _ _)
  have hn : N.PosSemidef := (rep_pos_iff _ _).mpr (fun _ => le_max_right _ _)
  have diff : L=P-N := by
    rw [← spectralRep hL]
    change rep U x = rep U _ - rep U _
    rw [← rep_sub]
    apply congrArg (rep U)
    funext i
    simp only [max_def]
    split_ifs <;> linarith
  have prod : S*L=P+N := by
    rw [← spectralRep hL]
    change rep U _ * rep U x = rep U _ + rep U _
    rw [← rep_mul, ← rep_add]
    apply congrArg (rep U)
    funext i
    simp only [xsign,max_def]
    split_ifs <;> linarith
  refine ⟨S, rep_herm _ _, ?_, ?_, ?_, ?_⟩
  · change rep U _ * rep U _ = 1
    rw [← rep_mul, ← rep_one U]
    apply congrArg (rep U)
    funext i
    simp only [xsign]
    split_ifs <;> norm_num
  · change ((1:Mat n)-rep U _).PosSemidef
    rw [← rep_one U, ← rep_sub]
    apply (rep_pos_iff _ _).mpr
    intro i
    simp only [xsign]; split_ifs <;> norm_num
  · change ((1:Mat n)+rep U _).PosSemidef
    rw [← rep_one U, ← rep_add]
    apply (rep_pos_iff _ _).mpr
    intro i
    simp only [xsign]; split_ifs <;> norm_num
  · intro O hpo hmo
    have p := ev_nonneg hpo hp
    have q := ev_nonneg hmo hn
    rw [ev_sub] at p
    rw [ev_add] at q
    have hs : ev S L = ev 1 P + ev 1 N := by simp [ev,prod,trace_add]
    rw [hs,diff,ev_sub_right]
    linarith

#print axioms optimalSign
end FiniteRecords
