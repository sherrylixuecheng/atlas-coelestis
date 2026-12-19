import Coelestis.Thermodynamics.CoolingBandwidth

/-!
# TH-36 · Joint work-loss and bath bandwidth bounds for finite Gibbs cooling

For a bistochastic transition of the joint system and bath, a bound W
on the energy lost by each populated input-output transition gives a
Gibbs-weight comparison separately for every excited output row.
The proof factors out the common bath partition sum and sums the work
inequality against the transition coefficients. Taking logarithms
then bounds the inverse temperature of a Gibbs target separately
from the bound obtained by summing the local bath energy ranges.
This loss is the energy gained by an ideal work register. An absolute
work cap is sufficient, whereas a cap on supplied work alone is not
the hypothesis used here. Neither argument uses a bound on the bath
Hilbert dimension.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable def coolingJointEnergy (Δ : ℝ) (E : ι → ℝ) (x : Bool × ι) : ℝ :=
  (if x.1 then Δ else 0) + E x.2

theorem cooling_work_population (β Δ W : ℝ) (E : ι → ℝ)
    (P : Matrix (Bool × ι) (Bool × ι) ℝ) (hβ : 0 < β)
    (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 → coolingJointEnergy Δ E x - coolingJointEnergy Δ E y ≤ W) :
    Real.exp (-(β*W)) * (1 / (1 + Real.exp (β*Δ))) ≤ coolingExcitedPopulation β Δ E P := by
  let q := Real.exp (-β * Δ)
  let bath := fun i => Real.exp (-β * E i)
  have hq : 0 < q := Real.exp_pos _
  have hground (i : ι) : coolingGibbsWeight β Δ E (false, i) = bath i := by
    simp [coolingGibbsWeight, bath]
  have hexcited (i : ι) : coolingGibbsWeight β Δ E (true, i) = q * bath i := by
    simp only [coolingGibbsWeight, q, bath, ite_true, mul_add, Real.exp_add]
  have hpartition : coolingPartition β Δ E = (1 + q) * ∑ i, bath i := by
    simp only [coolingPartition, Fintype.sum_prod_type, Fintype.sum_bool, hground, hexcited,
      ← Finset.mul_sum, add_mul, one_mul, add_comm]
  have hpartitionPos : 0 < coolingPartition β Δ E :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hfactor : 1 / (1 + Real.exp (β*Δ)) = q / (1 + q) := by
    have hqInv : Real.exp (β*Δ) = q⁻¹ := by
      unfold q
      rw [neg_mul, Real.exp_neg, inv_inv]
    rw [hqInv]
    field_simp [hq.ne']
    exact add_comm _ _
  have hstep (i : ι) (x : Bool × ι) :
      P (true, i) x * (Real.exp (-(β*W)) * (q * bath i)) ≤
        P (true, i) x * coolingGibbsWeight β Δ E x := by
    by_cases hzero : P (true, i) x = 0
    · simp [hzero]
    apply mul_le_mul_of_nonneg_left _ (hP.1 _ _)
    rw [← hexcited]
    change Real.exp (-(β*W)) * Real.exp (-β * coolingJointEnergy Δ E (true, i)) ≤
      Real.exp (-β * coolingJointEnergy Δ E x)
    rw [← Real.exp_add, Real.exp_le_exp]
    have henergy := (sub_le_iff_le_add).mp (hw (true, i) x hzero)
    calc
      _ = -β * (W + coolingJointEnergy Δ E (true, i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left henergy (neg_nonpos.mpr hβ.le)
  have hmass := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun x _ => hstep i x))
  simp only [← Finset.sum_mul, hP.2.1, one_mul, ← Finset.mul_sum] at hmass
  apply (le_div_iff₀ hpartitionPos).mpr
  calc
    _ = Real.exp (-(β*W)) * (q * ∑ i, bath i) := by
      rw [hfactor, hpartition]
      field_simp [show 1 + q ≠ 0 by positivity]
    _ ≤ _ := hmass

/-- A Gibbs target needs both enough bath energy range and enough allowed
energy exchange. Each of the N energy terms ranges over at most J. -/
theorem cooling_joint_resource_bound {N : ℕ} (β Δ W J T : ℝ)
    (e : Fin N → ι → ℝ) (lo : Fin N → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ e j i ∧ e j i ≤ lo j + J)
    (hP : IsCoolingTransition P)
    (hw : ∀ y x, P y x ≠ 0 →
      coolingJointEnergy Δ (fun i => ∑ j, e j i) x -
      coolingJointEnergy Δ (fun i => ∑ j, e j i) y ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, e j i) P =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J)) (β*W + Real.log (1 + Real.exp (β*Δ))) := by
  have hband : Δ / T ≤ β * (Δ + (((∑ j, lo j) + N*J) - ∑ j, lo j)) := by
    apply cooling_gap_over_temperature_le (fun i => ∑ j, e j i) P hβ hΔ _ hP hT hg
    intro i
    refine ⟨Finset.sum_le_sum (fun j _ => (he j i).1), ?_⟩
    calc
      ∑ j, e j i ≤ ∑ j, (lo j + J) := Finset.sum_le_sum (fun j _ => (he j i).2)
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [add_sub_cancel_left] at hband
  have hpop := cooling_work_population β Δ W (fun i => ∑ j, e j i) P hβ hP hw
  rw [hg, mul_one_div] at hpop
  have htarget :
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T)) ≤ Real.exp (-Δ/T) := by
    apply div_le_self (Real.exp_pos _).le
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hlog := Real.log_le_log (by positivity) (hpop.trans htarget)
  rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_exp,
    neg_div] at hlog
  exact le_min hband (by linarith)

end Coelestis.Thermodynamics
