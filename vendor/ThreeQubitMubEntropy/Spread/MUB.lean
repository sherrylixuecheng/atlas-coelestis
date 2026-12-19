module

public import Spread.Born

/-! Orthonormality and unbiasedness of the concrete columns, obtained
from the additive character and the anticommutation relation. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [System K] [DecidableEq K]

theorem orthonormal (a : Rows K) (i j : K) :
    pair (ket a i) (ket a j) = if i=j then 1 else 0 := by
  cases a with
  | none => simp [pair,ket,eq_comm]
  | some t =>
    have e (x : K) : conj (ket (some t) i x) * ket (some t) j x =
        (c (i*x) : ℂ)*c (j*x) / (dim K : ℂ) := by
      simp only [ket,map_div₀,Complex.conj_ofReal,map_mul,starRingEnd_self_apply,
        div_mul_div_comm,←sq,←Complex.ofReal_pow,Real.sq_sqrt (dim_pos K).le]
      rw [mul_mul_mul_comm,q_conj,one_mul]
    unfold pair
    simp_rw [e]
    rw [←sum_div,c_pairC]
    split <;> simp [dim_ne K]

lemma ket_unit (a : Rows K) (i : K) : UnitState (ket a i) := by
  unfold UnitState
  apply Complex.ofReal_injective
  rw [←self_pair,orthonormal];simp

theorem eigen (a : Rows K) (x j i : K) :
    op a x (ket a j) i = c (j*x) * ket a j i := by
  cases a with
  | none =>
    simp only [vertical,ket]
    by_cases h : i=j
    · rw [h,mul_comm x j]
    simp [h]
  | some t =>
    simp only [finite_row,ket,q_add,map_mul,Complex.conj_ofReal,
      c_add,mul_add,Complex.ofReal_mul]
    rw [show t*i*x=t*x*i by ac_rfl]
    calc
      _ = q t x * conj (q t x) * ((c (t*x*i):ℂ) * c (t*x*i)) *
          ((c (j*x):ℂ) * (conj (q t i) * c (j*i) / (Real.sqrt (dim K):ℂ))) := by ring
      _ = _ := by rw [q_conj,←Complex.ofReal_mul,c_mul];simp

omit [Fintype K] [DecidableEq K] in
lemma conjugate_rows {a b : Rows K} (h : a ≠ b) {x : K} (hx : x ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ ∀ y, freq a x * disp b y + freq b y * disp a x = s*y := by
  cases a <;> cases b
  · exact (h rfl).elim
  · exact ⟨x,hx,fun y => by simp [freq,disp]⟩
  · exact ⟨x,hx,fun y => by simp [freq,disp,mul_comm x y]⟩
  rename_i t u
  refine ⟨(t+u)*x,mul_ne_zero ?_ hx,fun y => ?_⟩
  · exact fun z => h (congrArg some (add_iff.mp z))
  simp only [freq,disp]
  ring

omit [Fintype K] [DecidableEq K] in
lemma find_anti {a b : Rows K} (h : a ≠ b) {x : K} (hx : x ≠ 0) :
    ∃ y : K, ∀ (v : Vec K) (i : K),
      op a x (op b y v) i = -op b y (op a x v) i := by
  obtain ⟨s,hs,e⟩ := conjugate_rows h hx
  obtain ⟨u,hu⟩ := System.nontrivial (K:=K)
  let y := u/s
  have w : c (freq a x * disp b y) = -c (freq b y * disp a x) := by
    have t := e y
    rw [show s*y=u from mul_div_cancel₀ _ hs] at t
    have t' := congrArg c t
    rw [c_add,hu] at t'
    rw [←one_mul (c (freq a x * disp b y)),←c_mul (freq b y * disp a x),mul_comm,
       ←mul_assoc,t',neg_one_mul]
  refine ⟨y,fun v i => ?_⟩
  simp only [op,mul_add,c_add,w,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [show i+disp a x+disp b y=i+disp b y+disp a x by ac_rfl]
  ring

lemma cross_zero {a b : Rows K} (h : a ≠ b) (i : K) {x : K} (hx : x ≠ 0) :
    r (ket b i) a x = 0 := by
  obtain ⟨y,e⟩ := find_anti h hx
  let v := ket b i
  have t : pair (op b y v) (op a x (op b y v)) = pair v (op a x v) := by
    unfold v pair
    have l (j : K) : op a x (op b y (ket b i)) j = c (i*y) * op a x (ket b i) j := by
      rw [op,eigen,op]
      ring
    simp only [l,eigen,map_mul,Complex.conj_ofReal]
    exact sum_congr rfl fun j _ => by
      rw [mul_mul_mul_comm,←Complex.ofReal_mul,c_mul,Complex.ofReal_one,one_mul]
  have q : pair (op b y v) (op a x (op b y v)) = -pair v (op a x v) := by
    rw [←op_unitary v (op a x v) b y]
    simp only [pair,e,mul_neg,sum_neg_distrib]
  change (pair v (op a x v)).re = 0
  have hz := congrArg Complex.re (t.symm.trans q)
  rw [Complex.neg_re] at hz
  linarith

theorem unbiased {a b : Rows K} (h : a ≠ b) (i j : K) :
    Complex.normSq (pair (ket a i) (ket b j)) = 1 / dim K := by
  have hv := ket_unit b j
  have e (x : K) : r (ket b j) a x = if x=0 then 1 else 0 := by
    by_cases hx : x=0
    · simpa [hx] using (show weight (ket b j) = 1 from hv)
    rw [cross_zero h _ hx,ite_eq_right hx]
  have g := inverse (ket b j) a i
  simp [walsh,e] at g
  change prob (ket b j) a i = _
  exact (eq_div_iff (dim_ne K)).mpr (by rw [mul_comm]; exact g.symm)

end Spread
