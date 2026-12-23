import Coelestis.QuantumFieldTheory.HaarGaugeSourceRemoval

open Set Filter Topology
open MeasureTheory
namespace Coelestis.QuantumFieldTheory

example : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
  haar_gauge_source_limit _ (fun _ => 0) 2 tendsto_const_nhds (by simp)

/-! Non-degenerate instance: the gauge group `Perm Bool ≅ ℤ₂` with its normalized Haar
measure acts on a single spin `Ω = Bool` carrying the counting measure. The centered
observable is `A(x) = ±1` and the source is `L = c · A` with coupling `c ≥ 0`, so the
orbit oscillation of `L` is at most `δ = 2c`. The theorem bounds the absolute tilted
expectation by `e^{2c} - 1`; letting `c = 1/(n+1)` gives a zero-source limit. -/

namespace HaarGaugeSourceWitness

open scoped ENNReal

local instance : MeasurableSpace (Equiv.Perm Bool) := ⊤

local instance : DiscreteMeasurableSpace (Equiv.Perm Bool) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

noncomputable def haar : Measure (Equiv.Perm Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + Measure.dirac (Equiv.swap true false))

instance : IsProbabilityMeasure haar := ⟨by
  simp only [haar, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

noncomputable def spins : Measure Bool := Measure.dirac true + Measure.dirac false

instance : IsFiniteMeasure spins := by
  unfold spins
  infer_instance

noncomputable def A (x : Bool) : ℝ := if x then 1 else -1

lemma A_cases (x : Bool) : A x = 1 ∨ A x = -1 := by
  cases x <;> simp [A]

lemma perm_cases (g : Equiv.Perm Bool) : g = 1 ∨ g = Equiv.swap true false := by
  revert g
  decide

lemma spins_invariant (g : Equiv.Perm Bool) :
    MeasurePreserving (fun x : Bool => g • x) spins spins := by
  have hm : Measurable (fun x : Bool => g • x) := measurable_of_countable _
  refine ⟨hm, ?_⟩
  rw [spins, Measure.map_add _ _ hm, Measure.map_dirac' hm, Measure.map_dirac' hm]
  rcases perm_cases g with rfl | rfl
  · simp
  · simp [Equiv.Perm.smul_def, add_comm]

lemma haar_average (x : Bool) : (∫ g, A (g • x) ∂haar) = 0 := by
  rw [haar, integral_smul_measure,
    integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
    integral_dirac]
  cases x <;> norm_num [A, Equiv.Perm.smul_def]

lemma tilted_bound (c : ℝ) (hc : 0 ≤ c) :
    |(∫ x, Real.exp (c * A x) * A x ∂spins) / (∫ x, Real.exp (c * A x) ∂spins)| ≤
      (Real.exp (2 * c) - 1) * 1 :=
  haar_gauge_source_bound haar spins (fun x => c * A x) A 1 (2 * c) spins_invariant
    Integrable.of_finite
    (by
      rw [spins, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_dirac, integral_dirac]
      positivity)
    Integrable.of_finite (fun _ => Integrable.of_finite) haar_average
    (fun x => by rcases A_cases x with h | h <;> simp [h])
    (by positivity)
    (fun g x => by
      rcases A_cases (g • x) with h1 | h1 <;> rcases A_cases x with h2 | h2 <;>
        simp only [h1, h2] <;> rw [abs_le] <;> constructor <;> linarith)

-- Known answer: at coupling `c = 1/2` the tilted numerator is `e^{1/2} - e^{-1/2}`.
example : (∫ x, Real.exp ((1 / 2 : ℝ) * A x) * A x ∂spins) =
    Real.exp (1 / 2) - Real.exp (-(1 / 2)) := by
  rw [spins, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  norm_num [A, sub_eq_add_neg]

-- Zero-source limit along `c_n = 1/(n+1)` with `δ_n = 2 c_n`.
example : Tendsto (fun n : ℕ =>
    (∫ x, Real.exp ((1 / ((n : ℝ) + 1)) * A x) * A x ∂spins) /
      (∫ x, Real.exp ((1 / ((n : ℝ) + 1)) * A x) ∂spins)) atTop (𝓝 0) :=
  haar_gauge_source_limit _ (fun n => 2 * (1 / ((n : ℝ) + 1))) 1
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    (fun n => tilted_bound _ (by positivity))

end HaarGaugeSourceWitness

end Coelestis.QuantumFieldTheory
