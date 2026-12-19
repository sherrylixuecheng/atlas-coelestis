import Mathlib
import Coelestis.CriticalPhenomena.GHSLocalMoment

/-!
# CP-20 · From one-site positivity to an interacting four-replica system

Functions preserving all nonnegative mixed moments form a cone closed
under products. Euler's exponential limit handles arbitrarily strong
couplings, without a formal power-series interchange.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

variable {V : Type*} [Fintype V] [DecidableEq V]

def ghsLocalPower (f : GHSCell → ℝ) : Prop :=
  ∃ i j k l : ℕ, ∀ q, f q = ghsT q ^ i * ghsU q ^ j * ghsV q ^ k * ghsW q ^ l

def ghsPositive (f : (V → GHSCell) → ℝ) : Prop :=
  ∀ g : V → GHSCell → ℝ, (∀ i, ghsLocalPower (g i)) →
    0 ≤ ∑ q, f q * ∏ i, g i (q i)

def ghsPreserves (p : (V → GHSCell) → ℝ) : Prop :=
  ∀ f, ghsPositive f → ghsPositive (fun q => p q * f q)

/-- The independent counting measure has nonnegative mixed moments. -/
theorem ghs_positive_one : ghsPositive (fun _ : V → GHSCell => 1) := by
  intro g hg
  simp only [one_mul]
  rw [← Fintype.prod_sum g]
  apply Finset.prod_nonneg
  intro i _
  obtain ⟨a,b,c,d,h⟩ := hg i
  simp_rw [h]
  exact ghs_local_moment a b c d

/-- Multiplication by a one-site monomial increments the test powers. -/
theorem ghs_site (i : V) (p : GHSCell → ℝ) (hp : ghsLocalPower p) :
    ghsPreserves (fun q => p (q i)) := by
  classical
  intro f hf g hg
  let u := fun j : V => fun z : GHSCell => (if j = i then p z else 1) * g j z
  have hu (j : V) : ghsLocalPower (u j) := by
    by_cases h : j = i
    · subst j
      obtain ⟨a,b,c,d,he⟩ := hp
      obtain ⟨r,s,t,v,hf'⟩ := hg i
      refine ⟨a+r,b+s,c+t,d+v,fun z => ?_⟩
      simp only [u, if_true, he, hf', pow_add]
      ring
    · simpa [u, h] using hg j
  refine (hf u hu).trans_eq (Finset.sum_congr rfl fun q _ => ?_)
  simp only [u, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  ring

/-- Nonnegative constants preserve all moments. -/
theorem ghs_const (c : ℝ) (hc : 0 ≤ c) : ghsPreserves (fun _ : V → GHSCell => c) := by
  intro f hf g hg
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg hc (hf g hg)

/-- Addition preserves the cone. -/
theorem ghs_add {p r : (V → GHSCell) → ℝ} (hp : ghsPreserves p) (hr : ghsPreserves r) :
    ghsPreserves (fun q => p q + r q) := by
  intro f hf g hg
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hp f hf g hg) (hr f hf g hg)

/-- Composition of multipliers. -/
theorem ghs_mul {p r : (V → GHSCell) → ℝ} (hp : ghsPreserves p) (hr : ghsPreserves r) :
    ghsPreserves (fun q => p q * r q) := by
  intro f hf
  simp only [mul_assoc]
  exact hp _ (hr f hf)

/-- Sums over arbitrary finite edge and site sets. -/
theorem ghs_sum {I : Type*} [Fintype I] (p : I → (V → GHSCell) → ℝ)
    (hp : ∀ i, ghsPreserves (p i)) : ghsPreserves (fun q => ∑ i, p i q) := by
  intro f hf g hg
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun i _ => hp i f hf g hg

/-- Exponentiation by the Euler limit on each of the finitely many configurations. -/
theorem ghs_exp {p : (V → GHSCell) → ℝ} (hp : ghsPreserves p) :
    ghsPreserves (fun q => Real.exp (p q)) := by
  intro f hf g hg
  have step (n : ℕ) : ghsPreserves (fun q => 1 + p q / (n : ℝ)) := by
    simp only [div_eq_mul_inv]
    exact ghs_add (ghs_const 1 zero_le_one) (ghs_mul hp (ghs_const _ (by positivity)))
  have powers (n m : ℕ) : ghsPreserves (fun q => (1 + p q / (n : ℝ)) ^ m) := by
    induction m with
    | zero => simp only [pow_zero]; exact ghs_const 1 zero_le_one
    | succ m ih => simp only [pow_succ]; exact ghs_mul ih (step n)
  have lim := tendsto_finsetSum (Finset.univ : Finset (V → GHSCell)) fun q _ =>
    ((Real.tendsto_one_add_div_pow_exp (p q)).mul_const (f q)).mul_const (∏ i, g i (q i))
  exact ge_of_tendsto lim (Eventually.of_forall fun n => powers n n f hf g hg)

/-- Test the constant monomial. -/
theorem ghs_sum_nonneg {p : (V → GHSCell) → ℝ} (hp : ghsPreserves p) :
    0 ≤ ∑ q, p q := by
  have h := hp _ ghs_positive_one (fun _ _ => 1)
    (fun _ => ⟨0,0,0,0,fun _ => by simp⟩)
  simpa using h

end Coelestis.CriticalPhenomena
