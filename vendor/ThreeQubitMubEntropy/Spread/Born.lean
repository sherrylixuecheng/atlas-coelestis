module

public import Spread.Charts

/-! Probabilities refer to columns, with the usual complex inner product.
The Fourier index is the outcome within a basis, not the slope of a row. -/
@[expose] public section
noncomputable section
namespace Spread
open Finset
open scoped ComplexConjugate
variable {K : Type} [Field K] [Fintype K] [System K] [DecidableEq K]

/-- Column j in basis b, in computational coordinates. -/
def ket : Rows K → K → Vec K
  | none, j, i => if i = j then 1 else 0
  | some t, j, i => conj (q t i) * c (j*i) / (Real.sqrt (dim K) : ℂ)

/-- Born's rule. -/
def prob (v : Vec K) (b : Rows K) (j : K) := Complex.normSq (pair (ket b j) v)

theorem amplitude (v : Vec K) (b : Rows K) (j : K) : pair (ket b j) v = chart v b j := by
  cases b with
  | none => simp [ket,pair,chart]
  | some t =>
    simp only [pair,ket,map_div₀,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,
      chart,rot,fourier,shear,sum_div]
    exact sum_congr rfl fun i _ => by ring

theorem prob_chart (v : Vec K) (b : Rows K) (j : K) :
    prob v b j = Complex.normSq (chart v b j) := by rw [prob,amplitude]

lemma chart_iso (v w : Vec K) (b : Rows K) : pair (chart v b) (chart w b) = pair v w := by
  cases b with
  | none => rfl
  | some t => rw [chart,chart,rot_iso]; exact (shearMap t).iso v w

lemma prob_total (v : Vec K) (b : Rows K) :
    ∑ j, prob v b j = weight v := by
  simp only [prob_chart]
  apply Complex.ofReal_injective
  change (weight (chart v b) : ℂ) = _
  rw [←self_pair,←self_pair,chart_iso]

lemma normalization {v : Vec K} (h : UnitState v) (b : Rows K) :
    ∑ j, prob v b j = 1 := (prob_total _ _).trans h

omit [DecidableEq K] in
lemma chart_op (v : Vec K) (b : Rows K) (x i : K) :
    chart (op b x v) b i = c (i*x) * chart v b i := by
  cases b with
  | none => simp [chart,mul_comm i x]
  | some t =>
    have e : shear t (op (some t) x v) = fun j => shear t v (j+x) := by
      funext j
      simp only [shear,finite_row,q_add]
      rw [show t*x*j=t*j*x by ac_rfl];ring
    rw [chart,e,chart,rot,rot,fourier_shift]
    ring

lemma bias (v : Vec K) (b : Rows K) (x : K) :
    r v b x = walsh (prob v b) x := by
  apply Complex.ofReal_injective
  rw [←expect,←chart_iso v (op b x v) b]
  simp only [pair,chart_op,walsh,prob_chart,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self]
  exact sum_congr rfl fun i _ => by rw [mul_comm x i];ring

lemma inverse (v : Vec K) (b : Rows K) (j : K) :
    walsh (r v b) j = dim K * prob v b j := by
  simp only [walsh,bias,walsh,mul_sum]
  rw [sum_comm]
  have e (i : K) : (∑ x, c (j*x)*(c (x*i)*prob v b i)) =
      if j=i then dim K * prob v b i else 0 := by
    rw [←ite_mul_off,←c_pair,sum_mul]
    exact sum_congr rfl fun x _ => by rw [mul_comm x i];ring
  simp_rw [e]
  rw [Fintype.sum_ite_eq]

lemma second_prob (v : Vec K) (b : Rows K) :
    second (r v b) = dim K * ∑ i, prob v b i ^ 2 := by
  have h := walsh_dot (prob v b) (prob v b)
  simpa only [second,bias,←sq] using h

lemma third_prob (v : Vec K) (b : Rows K) :
    third (r v b) = dim K ^ 2 * ∑ i, prob v b i ^ 3 := by
  have h (x : K) : (∑ y, r v b y * r v b (x+y)) =
      dim K * ∑ i, prob v b i * (c (x*i)*prob v b i) := by
    have e (y : K) : r v b (x+y) =
        walsh (fun i => c (x*i)*prob v b i) y := by
      rw [bias,walsh,walsh]
      refine sum_congr rfl fun i _ => ?_
      rw [add_mul,c_add];ring
    simp_rw [e,bias v b]
    exact walsh_dot _ _
  unfold third
  simp only [mul_assoc (r v b _),←mul_sum]
  simp_rw [h]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = dim K * prob v b i ^ 2 * walsh (r v b) i := by
      rw [walsh,mul_sum]
      exact sum_congr rfl fun x _ => by rw [mul_comm i x];ring
    _ = _ := by rw [inverse];ring

theorem variance_prob (v : Vec K) (b : Rows K) :
    variance (r v b) = dim K ^ 2 * ((∑ i, prob v b i ^ 3) -
        (∑ i, prob v b i ^ 2)^2) := by
  rw [variance,third_prob,second_prob]
  ring

/-- Collision identity, a corollary of the Pauli frame. -/
theorem collisions {v : Vec K} (hv : UnitState v) :
    ∑ b, ∑ i, prob v b i ^ 2 = 2 := by
  have h := purity hv
  simp only [second_prob,sum_sub_distrib,←mul_sum,sum_const,card_univ,
    Fintype.card_option,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at h
  apply mul_left_cancel₀ (dim_ne K)
  unfold dim at *
  linarith

end Spread
