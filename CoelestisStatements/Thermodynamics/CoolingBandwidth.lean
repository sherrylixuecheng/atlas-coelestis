import CoelestisStatements.Thermodynamics.ThirdLawCooling

/-!
# TH-23 · Cooling with finite accessible bath bandwidth

Compare the smallest and largest joint Gibbs weights before a doubly stochastic
map. Pair each excited output row with one ground row. This bounds the output
odds without a bath partition function. For the time corollary the accessible
bath energy span is assumed to grow at most linearly with elapsed time.
This is a finite-system result, not a derivation of the rate assumption.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Gibbs inverse temperature times the gap cannot exceed the initial log weight range. -/
theorem cooling_gap_over_temperature_le
    {β Δ lo hi T : ℝ} (E : ι → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : ∀ b, lo ≤ E b ∧ E b ≤ hi)
    (hP : IsCoolingTransition P)
    (hT : 0 < T)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T))) :
    Δ / T ≤ β * (Δ + (hi - lo)) := by
  let w := coolingGibbsWeight β Δ E
  let row := fun y : Bool × ι => ∑ x, P y x * w x
  let mass := fun a : Bool => ∑ b, row (a, b)
  let q := Real.exp (-β * (Δ + (hi - lo)))
  have hp : 0 < coolingPartition β Δ E :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hsum : mass true + mass false = coolingPartition β Δ E := by
    calc
      _ = ∑ y : Bool × ι, row y := by rw [Fintype.sum_prod_type, Fintype.sum_bool]
      _ = _ := by
        unfold row
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, hP.2.2, one_mul, coolingPartition, w]
  have hlow (x : Bool × ι) : q * Real.exp (-β * lo) ≤ w x := by
    unfold q w coolingGibbsWeight
    rw [← Real.exp_add, Real.exp_le_exp]
    have hlev : (if x.1 then Δ else 0) ≤ Δ := by split <;> linarith
    calc
      _ = -β * (Δ + hi) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_left (add_le_add hlev (hE x.2).2) (by linarith)
  have hupp (x : Bool × ι) : w x ≤ Real.exp (-β * lo) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (by linarith : -β ≤ 0)
    have hlev : (0 : ℝ) ≤ (if x.1 then Δ else 0) := by split <;> linarith
    exact le_add_of_nonneg_of_le hlev (hE x.2).1
  have hrow (b : ι) : q * row (false,b) ≤ row (true,b) := by
    calc
      _ ≤ q * Real.exp (-β * lo) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        calc
          _ ≤ ∑ x, P (false,b) x * Real.exp (-β * lo) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hupp x) (hP.1 _ _)
          _ = _ := by rw [← Finset.sum_mul, hP.2.1, one_mul]
      _ = ∑ x, P (true,b) x * (q * Real.exp (-β * lo)) := by
        rw [← Finset.sum_mul, hP.2.1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hlow x) (hP.1 _ _)
  have hbound : q * mass false ≤ mass true := by
    unfold mass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hrow b
  let z := Real.exp (-Δ / T)
  change mass true / coolingPartition β Δ E = z / (1 + z) at hG
  have hz : 0 < z := Real.exp_pos _
  have heq := (div_eq_div_iff hp.ne' (by positivity : 1 + z ≠ 0)).mp hG
  rw [← hsum] at heq hp
  have odds : mass true = z * mass false := by linarith
  have hg : 0 < mass false := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hz.le h]
  rw [odds] at hbound
  have hh := (mul_le_mul_iff_left₀ hg).mp hbound
  have hlog := Real.exp_le_exp.mp (show Real.exp (-β * (Δ + (hi - lo))) ≤
    Real.exp (-Δ / T) from hh)
  rw [neg_div] at hlog
  linarith

/-- Conditional minimum time for a specified final Gibbs temperature. -/
theorem cooling_time_lower_bound
    {β Δ lo hi T rate t : ℝ} (E : ι → ℝ) (P : Matrix (Bool × ι) (Bool × ι) ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hE : ∀ b, lo ≤ E b ∧ E b ≤ hi)
    (hP : IsCoolingTransition P) (hT : 0 < T)
    (hG : coolingExcitedPopulation β Δ E P =
      Real.exp (-Δ / T) / (1 + Real.exp (-Δ / T)))
    (hr : 0 < rate) (hAccess : hi - lo ≤ rate * t) :
    (Δ / T - β * Δ) / (β * rate) ≤ t := by
  apply (div_le_iff₀ (mul_pos hβ hr)).mpr
  linarith [cooling_gap_over_temperature_le E P hβ hΔ hE hP hT hG,
    mul_le_mul_of_nonneg_left hAccess hβ.le]

end Coelestis.Thermodynamics
