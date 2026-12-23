import Coelestis.Thermodynamics.CoolingJointResources

/-!
# TH-37 · Cooling with gates of bounded energy support

Each gate may change at most K terms of a diagonal bath Hamiltonian.
A nonzero matrix element of the circuit has at least one contributing
path, even in the presence of interference. Summing the local losses
along that path bounds the inverse temperature. Gate count here measures
sequential operations, without assuming a relation to physical time.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N K : ℕ} {J : ℝ}

def CoolingGateSupport (e : Fin N → ι → ℝ) (K : ℕ)
    (U : Matrix (Bool × ι) (Bool × ι) ℂ) : Prop :=
  ∃ S : Finset (Fin N), S.card ≤ K ∧
    ∀ y x, U y x ≠ 0 → ∀ j, j ∉ S → e j x.2 = e j y.2

theorem cooling_gate_loss (e : Fin N → ι → ℝ) (lo : Fin N → ℝ)
    (gates : List (Matrix (Bool × ι) (Bool × ι) ℂ))
    (hJ : 0 ≤ J) (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hl : ∀ U ∈ gates, CoolingGateSupport e K U)
    (y x : Bool × ι) (h : gates.prod y x ≠ 0) :
    (∑ j, e j x.2) - (∑ j, e j y.2) ≤ (gates.length : ℝ) * K * J := by
  have gate_bound (U : Matrix (Bool × ι) (Bool × ι) ℂ)
      (hU : CoolingGateSupport e K U) (b a : Bool × ι) (hab : U b a ≠ 0) :
      (∑ j, e j a.2) ≤ (∑ j, e j b.2) + (K : ℝ) * J := by
    classical
    rcases hU with ⟨support, hsize, hagree⟩
    let cost : Fin N → ℝ := fun j => if j ∈ support then J else 0
    have hcost : ∑ j, cost j = (support.card : ℝ) * J := by
      classical
      simp [cost, Finset.sum_ite_mem]
    have hpoint (j : Fin N) : e j a.2 ≤ e j b.2 + cost j := by
      by_cases hj : j ∈ support
      · simpa [cost, hj] using (show e j a.2 ≤ e j b.2 + J by
          exact (he j a.2).2.trans (add_le_add_left (he j b.2).1 J))
      · simp [cost, hj, hagree b a hab j hj]
    have hcard : (support.card : ℝ) ≤ K := by exact_mod_cast hsize
    calc
      ∑ j, e j a.2 ≤ ∑ j, (e j b.2 + cost j) := Finset.sum_le_sum fun j _ => hpoint j
      _ = (∑ j, e j b.2) + (support.card : ℝ) * J := by rw [Finset.sum_add_distrib, hcost]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hcard hJ) _
  induction gates generalizing y x with
  | nil =>
    by_cases hdiag : y = x
    · subst y
      simp
    · exact False.elim (h (by simp [hdiag]))
  | cons U tail ih =>
    have hproduct : (∑ z : Bool × ι, U y z * tail.prod z x) ≠ 0 := by
      simpa only [List.prod_cons, Matrix.mul_apply] using h
    obtain ⟨z, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hproduct
    have hfirst := gate_bound U (hl U (List.mem_cons_self ..)) y z
      (left_ne_zero_of_mul hterm)
    have hrest := ih (fun V hV => hl V (List.mem_cons_of_mem U hV)) z x
      (right_ne_zero_of_mul hterm)
    push_cast [List.length_cons]
    linarith only [hfirst, hrest]

theorem cooling_local_gate_temperature [Nonempty ι] (β Δ T : ℝ)
    (e : Fin N → ι → ℝ) (lo : Fin N → ℝ)
    (gates : List (Matrix (Bool × ι) (Bool × ι) ℂ))
    (hu : ∀ U ∈ gates, U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hl : ∀ U ∈ gates, CoolingGateSupport e K U)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T) (hJ : 0 ≤ J)
    (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, e j i)
      (Matrix.of fun y x => Complex.normSq (gates.prod y x)) =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J))
      (β * (Δ + gates.length * (K : ℝ) * J) + Real.log (1 + Real.exp (β*Δ))) := by
  apply cooling_joint_resource_bound β Δ _ J T e lo _ hβ hΔ hT he
  · exact coolingTransition_of_unitary _ (list_prod_mem hu)
  · intro y x htransition
    have hentry : gates.prod y x ≠ 0 := fun hzero =>
      htransition (by simp [Matrix.of_apply, hzero])
    have hloss := cooling_gate_loss e lo gates hJ he hl y x hentry
    change (if x.1 then Δ else 0) + _ - ((if y.1 then Δ else 0) + _) ≤ _
    cases x.1 <;> cases y.1 <;> simp_all <;> linarith only [hloss, hΔ]
  · exact hg

end Coelestis.Thermodynamics
