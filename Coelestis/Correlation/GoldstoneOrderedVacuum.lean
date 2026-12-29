import Coelestis.Correlation.GoldstoneConnectedSeries
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import Mathlib.Data.Real.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import Mathlib.LinearAlgebra.Matrix.Block
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.OrderedVacuum

/-!
# CR-07 · Direct time-ordered vacuum coefficient from the thermal linked cluster sum

For finitely many free fermion modes with a nondegenerate gapped occupation
ground state, the zero-temperature coefficient is the finite sum of connected
vacuum Wick diagrams evaluated by Goldstone's ordered energy denominators.
Each surviving diagram has nonzero ground-state contractions along the
internal arcs between its ordered vertices. Each cut between consecutive
vertices contributes the reciprocal of minus the sum of the line energies
crossing that cut. The statement retains the normalization used for the
labelled thermal diagrams.

The reduction organizes each diagram into oriented cyclic arcs before taking
the zero-temperature limit. Connectedness rules out two empty cyclic cuts.
A positive-energy wrap cut gives a zero limiting contribution, while a
zero-energy wrap cut gives the product of the internal excitation denominators.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Combinatorics Filter SecondQuantization SecondQuantization.Common
open SecondQuantization.Fermionic Topology
open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The cut indexed by `cut` follows that vertex. The last cut wraps around the ordered
time interval. A wrapping line takes the complementary arc to the internal arc. -/
def goldstoneArcCrosses {n : ℕ} (a b cut : Fin n) (wraps : Bool) : Prop :=
  if wraps then (a ≤ cut ↔ b ≤ cut) else ¬ (a ≤ cut ↔ b ≤ cut)

/-- The excitation energy at a cyclic cut is the sum of the energies of the propagating
lines that cross it. The left endpoint of the normalized pair sets the arc and its energy. -/
noncomputable def goldstonePairingCutEnergy {Leg : Type*} [Fintype Leg] [LinearOrder Leg] {n : ℕ}
    (pairing : PairingOn Leg) (vertex : Leg → Fin n) (wraps : Leg → Bool)
    (energy : Leg → ℝ) (cut : Fin n) : ℝ := by
  classical
  exact ∑ pair ∈ pairing.pairs,
    if goldstoneArcCrosses (vertex pair.1) (vertex pair.2) cut (wraps pair.1)
    then energy pair.1 else 0

/-- A single ordered Goldstone vacuum diagram, with one energy denominator for
each cut between consecutive vertices. A contraction that requires a nonzero
thermal occupation of an excitation makes the diagram vanish in this order. -/
def goldstoneOrderedVacuumAmplitude {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    {n : ℕ} (x : VertexDiagram.OrderedData (fun q => Fin (width q)) (n + 1)) : ℂ := by
  classical
  let field := fun a : Lex (Σ i : Fin (n + 1), Fin (width (x.1 i))) => legs (x.1 a.1) a.2
  let shift := fun a => (field a).energyShift ε
  exact if ∀ pr ∈ x.2.pairs, shift pr.1 ≤ 0 then
    (∏ i, g (x.1 i)) *
      x.2.evaluation (x.2.weight .fermion) (fun a b => (field a).exchangeValue .fermion (field b)) *
      ∏ cut : Fin n,
        ((-(goldstonePairingCutEnergy x.2 (fun a => a.1) (fun _ => false)
          (fun a => |shift a|) cut.castSucc) : ℝ) : ℂ)⁻¹
  else 0

/-- The connected, labelled vacuum coefficient with the thermal factorial normalization. -/
def goldstoneOrderedVacuumCoefficient {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    (n : ℕ) : ℂ :=
  ((n + 1).factorial : ℂ)⁻¹ *
    ∑ d : {d : VertexDiagram (fun q => Fin (width q))
        (Finset.univ : Finset (Fin (n + 1))) // d.IsConnected},
      ∑ order : Fin (n + 1) ≃ ↥(Finset.univ : Finset (Fin (n + 1))),
        goldstoneOrderedVacuumAmplitude legs ε g (VertexDiagram.orderedDataEquiv order d.1)

end

end Coelestis.Correlation


/-!
# CR-07 · Empty cyclic cuts in a connected vacuum pairing

The internal arc between two ordered vertices crosses a cut precisely when their
positions lie on opposite sides of it. The complementary arc crosses all other cuts.
In a connected diagram, two distinct cuts cannot both have no propagation lines.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Combinatorics
open scoped BigOperators

/-- Empty cyclic cuts of a connected pairing coincide. -/
theorem goldstone_empty_pairing_cuts_eq {Leg : Type*} {n : ℕ} (pairing : PairingOn Leg)
    (vertex : Leg → Fin n) (wraps : Leg → Bool)
    (hConnected : (pairing.vertexGraph vertex).Preconnected)
    {p q : Fin n}
    (hp : ∀ l, ¬ goldstoneArcCrosses (vertex l) (vertex (pairing.partner l)) p (wraps l))
    (hq : ∀ l, ¬ goldstoneArcCrosses (vertex l) (vertex (pairing.partner l)) q (wraps l)) :
    p = q := by
  have hNoTwo {i j : Fin n} (hij : i < j)
      (hi : ∀ l, ¬ goldstoneArcCrosses (vertex l) (vertex (pairing.partner l)) i (wraps l))
      (hj : ∀ l, ¬ goldstoneArcCrosses (vertex l) (vertex (pairing.partner l)) j (wraps l)) :
      False := by
    let Between (v : Fin n) : Prop := i < v ∧ v ≤ j
    have hAdj {a b} (h : (pairing.vertexGraph vertex).Adj a b) : Between a ↔ Between b := by
      obtain ⟨_, l, ha, hb⟩ := h
      have hLeft := hi l
      have hRight := hj l
      rw [ha, hb] at hLeft hRight
      have haMono : a ≤ i → a ≤ j := fun h => h.trans hij.le
      have hbMono : b ≤ i → b ≤ j := fun h => h.trans hij.le
      simp only [Between, ← not_le]
      simp only [goldstoneArcCrosses] at hLeft hRight
      split_ifs at hLeft hRight <;> tauto
    have hWalk {a b} (path : (pairing.vertexGraph vertex).Walk a b) : Between a ↔ Between b := by
      induction path with
      | nil => rfl
      | cons step _ ih => exact (hAdj step).trans ih
    obtain ⟨path⟩ := hConnected i j
    exact (lt_irrefl i) (((hWalk path).mpr ⟨hij, le_rfl⟩).1)
  rcases lt_trichotomy p q with h | h | h
  · exact (hNoTwo h hp hq).elim
  · exact h
  · exact (hNoTwo h hq hp).elim

private theorem goldstoneArcCrosses_comm {n : ℕ} (a b cut : Fin n) (wraps : Bool) :
    goldstoneArcCrosses a b cut wraps ↔ goldstoneArcCrosses b a cut wraps := by
  unfold goldstoneArcCrosses
  split_ifs <;> tauto

/-- Among the cyclic cuts of a connected ordered diagram, at most one can have
zero excitation energy when every line carries a positive energy. -/
theorem goldstone_zero_energy_pairing_cuts_eq {Leg : Type*} [Fintype Leg] [LinearOrder Leg] {n : ℕ}
    (pairing : PairingOn Leg) (vertex : Leg → Fin n) (wraps : Leg → Bool) (energy : Leg → ℝ)
    (hEnergy : ∀ l, 0 < energy l) (hConnected : (pairing.vertexGraph vertex).Preconnected)
    {p q : Fin n}
    (hp : goldstonePairingCutEnergy pairing vertex wraps energy p = 0)
    (hq : goldstonePairingCutEnergy pairing vertex wraps energy q = 0) : p = q := by
  classical
  have hNoArc {cut : Fin n}
      (hc : goldstonePairingCutEnergy pairing vertex wraps energy cut = 0)
      {a b : Leg} (hPair : (a, b) ∈ pairing.pairs) :
      ¬ goldstoneArcCrosses (vertex a) (vertex b) cut (wraps a) := by
    intro hCross
    unfold goldstonePairingCutEnergy at hc
    have hBounds (pair : Leg × Leg) :
        0 ≤ (if goldstoneArcCrosses (vertex pair.1) (vertex pair.2) cut (wraps pair.1)
          then energy pair.1 else 0) := by
      split_ifs
      · exact (hEnergy _).le
      · exact le_rfl
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun pair _ => hBounds pair)).mp hc (a, b) hPair
    simp only [ite_eq_left hCross] at hz
    exact (ne_of_gt (hEnergy a)) hz
  have hCut {cut : Fin n}
      (hc : goldstonePairingCutEnergy pairing vertex wraps energy cut = 0) (l : Leg) :
      ¬ goldstoneArcCrosses (vertex l) (vertex (pairing.partner l)) cut
        (wraps (min l (pairing.partner l))) := by
    by_cases h : l ≤ pairing.partner l
    · rw [min_eq_left h]
      exact hNoArc hc ((pairing.mem_pairs_iff _ _).mpr
        ⟨lt_of_le_of_ne h (pairing.partner_ne l).symm, rfl⟩)
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h)), goldstoneArcCrosses_comm]
      exact hNoArc hc ((pairing.mem_pairs_iff _ _).mpr
        ⟨lt_of_not_ge h, pairing.partner_partner l⟩)
  exact goldstone_empty_pairing_cuts_eq pairing vertex _ hConnected (hCut hp) (hCut hq)

end Coelestis.Correlation


/-!
# CR-07 · Thermal contractions along a cyclic time interval

For two time-ordered fields, a fermionic Gibbs contraction is the free particle
or hole propagation on the internal or complementary arc of the time interval.
The sign of the left field's energy shift selects the arc, and the exchange
coefficient makes contractions of mismatched labels zero.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic

private theorem thermal_arc_exponential (s β d : ℝ) :
    Real.exp (s * d) / (1 + Real.exp (s * β)) =
      Real.exp (-|s| * (if 0 < s then β - d else d)) / (1 + Real.exp (-|s| * β)) := by
  by_cases hs : 0 < s
  · rw [ite_eq_left hs, abs_of_pos hs]
    calc
      _ = (Real.exp (s * d) * Real.exp (-(s * β))) /
          ((1 + Real.exp (s * β)) * Real.exp (-(s * β))) := by
        rw [mul_div_mul_right _ _ (Real.exp_ne_zero _)]
      _ = _ := by
        simp only [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hNum : s * d + -(s * β) = -s * (β - d) := by ring
        have hDen : -(s * β) = -s * β := by ring
        rw [hNum, hDen, add_comm (Real.exp (-s * β)) 1]
  · simp [hs, abs_of_nonpos (le_of_not_gt hs)]

/-- A bare zero-chemical-potential thermal contraction is exponential propagation
over one of the two arcs between the vertex times. In an ordered simplex with
`0 ≤ t - u` and `t - u ≤ β`, both possible arc lengths are nonnegative. -/
theorem goldstone_thermal_pair_arc {Mode : Type*} [LinearOrder Mode] [Fintype Mode]
    (ε : Mode → ℝ) (β t u : ℝ) (A B : FieldLabel Mode) :
    let s := A.energyShift ε
    grandCanonicalTimedFieldPairContraction ε β 0 ⟨t, A⟩ ⟨u, B⟩ =
      A.exchangeValue .fermion B *
        (Complex.exp ((-|s| * (if 0 < s then β - (t - u) else t - u) : ℝ) : ℂ) /
          (1 + Complex.exp ((-|s| * β : ℝ) : ℂ))) := by
  dsimp only
  have hFree : grandCanonicalEnergy (Config := Occupation Mode) ε 0 =
      fermionEnergy (fun i => ε i - 0) := by
    funext i
    exact grandCanonicalEnergy_eq_shifted ε 0 i
  rw [grandCanonicalTimedFieldPairContraction_eq, ← hFree,
    grandCanonicalFiniteGibbsExpectation_pair]
  simp only [sub_zero]
  have hPair : A.exchangeValue .fermion B = 0 ∨ B.energyShift ε = -A.energyShift ε := by
    cases A <;> cases B <;> simp only [FieldLabel.exchangeValue, FieldLabel.energyShift]
    all_goals try (exact Or.inl rfl)
    all_goals
      rename_i i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]
  rcases hPair with hZero | hOpposite
  · simp [hZero]
  · have hTime : t * A.energyShift ε + u * B.energyShift ε = A.energyShift ε * (t - u) := by
      rw [hOpposite]
      ring
    rw [← Complex.exp_add, ← Complex.ofReal_add, hTime, ← mul_div_assoc,
      mul_comm (Complex.exp _), mul_div_assoc]
    let s := A.energyShift ε
    have hArc :
        Complex.exp ((s * (t - u) : ℝ) : ℂ) / (1 + Complex.exp ((s * β : ℝ) : ℂ)) =
          Complex.exp ((-|s| * (if 0 < s then β - (t - u) else t - u) : ℝ) : ℂ) /
            (1 + Complex.exp ((-|s| * β : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_exp]
        using congrArg (fun x : ℝ => (x : ℂ)) (thermal_arc_exponential s β (t - u))
    exact congrArg (fun x : ℂ => A.exchangeValue .fermion B * x) hArc

/-- Toggling one mode derives its occupation sign and excitation energy from
the gap for the actual free occupation Hamiltonian. -/
theorem goldstone_fermi_configuration_of_gap {Mode : Type*} [DecidableEq Mode]
    (ε : Mode → ℝ) {c₀ : Occupation Mode} {Δ : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    (i : Mode) : (i ∈ c₀ ↔ ε i < 0) ∧ Δ ≤ |ε i| := by
  by_cases hi : i ∈ c₀
  · have hne : removeOccupation i c₀ ≠ c₀ := by
      intro heq
      have hmem : i ∈ removeOccupation i c₀ := by simpa only [heq] using hi
      simpa [removeOccupation] using hmem
    have h := hGap (removeOccupation i c₀) hne
    rw [fermionEnergy_removeOccupation_of_mem hi] at h
    have hNeg : ε i < 0 := by linarith
    refine ⟨iff_of_true hi hNeg, ?_⟩
    rw [abs_of_neg hNeg]
    linarith
  · have hne : insertOccupation i c₀ ≠ c₀ := by
      intro heq
      exact hi (heq ▸ by simp [insertOccupation])
    have h := hGap (insertOccupation i c₀) hne
    rw [fermionEnergy_insertOccupation_of_not_mem hi] at h
    have hPos : 0 < ε i := by linarith
    refine ⟨iff_of_false hi (not_lt_of_ge hPos.le), ?_⟩
    rw [abs_of_pos hPos]
    linarith

end Coelestis.Correlation


/-!
# CR-07 · Length of an oriented contraction arc

Time is extended after the last vertex by the latest time minus the
period. Consecutive differences then include the wrap gap, and summing
the gaps crossed by an arc gives its internal or complementary length.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open scoped BigOperators

/-- Extend the ordered times by the time one period before the latest vertex. -/
def goldstonePeriodicTail {n : ℕ} (β : ℝ) (t : Fin (n + 1) → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n + 1 then t ⟨i, hi⟩ else t 0 - β

/-- The gap immediately after a vertex, including the wrap gap after the last vertex. -/
def goldstoneCyclicGap {n : ℕ} (β : ℝ) (t : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  goldstonePeriodicTail β t i.val - goldstonePeriodicTail β t (i.val + 1)

open scoped Classical in
/-- The cyclic gaps traversed by an ordered contraction have total length
equal to the time difference, or its complement in the period for a wrapping line. -/
theorem goldstone_sum_crossed_gaps_eq_arc_length {n : ℕ} (β : ℝ) (t : Fin (n + 1) → ℝ)
    (a b : Fin (n + 1)) (hab : a ≤ b) (wraps : Bool) :
    (∑ cut : Fin (n + 1), if goldstoneArcCrosses a b cut wraps then goldstoneCyclicGap β t cut else 0) =
      if wraps then β - (t a - t b) else t a - t b := by
  classical
  let T := goldstonePeriodicTail β t
  have hTime (i : Fin (n + 1)) : T i.val = t i := by
    simp [T, goldstonePeriodicTail, i.isLt]
  have hInside (cut : Fin (n + 1)) :
      ¬ (a ≤ cut ↔ b ≤ cut) ↔ a ≤ cut ∧ cut < b := by
    have hb : b ≤ cut → a ≤ cut := hab.trans
    simp only [← not_le]
    tauto
  have hInternal :
      (∑ cut : Fin (n + 1), if a ≤ cut ∧ cut < b then goldstoneCyclicGap β t cut else 0) =
        t a - t b := by
    rw [← Finset.sum_filter]
    calc
      _ = ∑ i ∈ Finset.Ico a.val b.val, (T i - T (i + 1)) := by
        refine Finset.sum_bij (fun cut _ => cut.val) ?_ ?_ ?_ ?_
        · intro cut hc
          exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hc).2
        · intro cut _ cut' _ hEq
          exact Fin.ext hEq
        · intro i hi
          have hi' := Finset.mem_Ico.mp hi
          exact ⟨⟨i, hi'.2.trans b.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩, rfl⟩
        · intros
          rfl
      _ = ∑ i ∈ Finset.Ico a.val b.val, -(T (i + 1) - T i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = -(∑ i ∈ Finset.Ico a.val b.val, (T (i + 1) - T i)) :=
        Finset.sum_neg_distrib (fun i => T (i + 1) - T i)
      _ = _ := by
        rw [Finset.sum_Ico_sub T (show a.val ≤ b.val from hab), hTime a, hTime b]
        ring
  have hTotal : (∑ cut : Fin (n + 1), goldstoneCyclicGap β t cut) = β := by
    rw [Finset.sum_fin_eq_sum_range]
    calc
      _ = ∑ i ∈ Finset.range (n + 1), (T i - T (i + 1)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [goldstoneCyclicGap, T, Finset.mem_range.mp hi]
      _ = β := by rw [Finset.sum_range_sub']; simp [T, goldstonePeriodicTail]
  cases wraps with
  | false =>
    simp only [goldstoneArcCrosses, Bool.false_eq_true, if_false, hInside]
    exact hInternal
  | true =>
    simp only [goldstoneArcCrosses, ite_true]
    have hPartition :
        (∑ cut, if a ≤ cut ∧ cut < b then goldstoneCyclicGap β t cut else 0) +
          (∑ cut, if a ≤ cut ↔ b ≤ cut then goldstoneCyclicGap β t cut else 0) =
            ∑ cut : Fin (n + 1), goldstoneCyclicGap β t cut := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun cut _ => ?_
      by_cases h : a ≤ cut ↔ b ≤ cut
      · have hNot := fun hBoth => (hInside cut).2 hBoth h
        simp [h, hNot]
      · simp [h, (hInside cut).1 h]
    linarith only [hPartition, hTotal, hInternal]

end Coelestis.Correlation


/-!
# CR-07 · Positive gaps in the zero-temperature ordered vacuum integral

An ordered diagram with positive internal excitation energies has an exponential weight
in its time gaps. After dividing by the total time, the integral over the origin of the
ordered vertex times gives a factor equal to the unused time divided by the total time.
Its limit is the product of the reciprocal excitation energies. When a zero-energy
internal cut is interchanged with the wrap cut, the corresponding factor is a single
positive-energy gap divided by the total time. That integral tends to zero.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Filter MeasureTheory Set Topology
open scoped BigOperators

noncomputable section

/-- Product Lebesgue measure for the positive time gaps in an ordered diagram. -/
def goldstonePositiveGapMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => (volume : Measure ℝ).restrict (Ioi 0)

/-- Propagation across the ordered gaps with the given excitation energies. -/
def goldstoneGapWeight {n : ℕ} (energy : Fin n → ℝ) (gap : Fin n → ℝ) : ℝ :=
  ∏ i, Real.exp (-(energy i) * gap i)

private theorem goldstone_gap_weight_continuous {n : ℕ} (energy : Fin n → ℝ) :
    Continuous (goldstoneGapWeight energy) := by
  unfold goldstoneGapWeight
  exact continuous_finsetProd _ fun i _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_apply i))

private theorem goldstone_gap_ae_positive (n : ℕ) :
    ∀ᵐ gap ∂goldstonePositiveGapMeasure n, ∀ i, 0 < gap i := by
  refine eventually_all.2 fun i => ?_
  exact (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi 0)) (i := i)).eventually
      (ae_restrict_mem measurableSet_Ioi)

private theorem goldstone_gap_weight_integrable {n : ℕ} (energy : Fin n → ℝ)
    (hEnergy : ∀ i, 0 < energy i) :
    Integrable (goldstoneGapWeight energy) (goldstonePositiveGapMeasure n) :=
  Integrable.fintype_prod
    (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi 0))
    (f := fun i x => Real.exp (-(energy i) * x))
    (fun i => integrableOn_exp_mul_Ioi (neg_neg_of_pos (hEnergy i)) 0)

private theorem goldstone_gap_weight_integral {n : ℕ} (energy : Fin n → ℝ)
    (hEnergy : ∀ i, 0 < energy i) :
    (∫ gap, goldstoneGapWeight energy gap ∂goldstonePositiveGapMeasure n) =
      ∏ i, (energy i)⁻¹ := by
  calc
    _ = ∏ i, ∫ x in Ioi (0 : ℝ), Real.exp (-(energy i) * x) :=
      integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi 0))
        (fun i x => Real.exp (-(energy i) * x))
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [integral_exp_mul_Ioi (neg_neg_of_pos (hEnergy i))]
      simp [div_eq_mul_inv]

private theorem goldstone_gap_integral_tendsto {n : ℕ} (energy : Fin n → ℝ)
    (hEnergy : ∀ i, 0 < energy i) (cutoff : ℝ → (Fin n → ℝ) → ℝ) (limit : ℝ)
    (hMeas : ∀ β, Measurable (cutoff β))
    (hBound : ∀ β > 0, ∀ gap, (∀ i, 0 < gap i) → ‖cutoff β gap‖ ≤ 1)
    (hLimit : ∀ gap, Tendsto (fun β => cutoff β gap) atTop (𝓝 limit)) :
    Tendsto (fun β => ∫ gap, cutoff β gap * goldstoneGapWeight energy gap
      ∂goldstonePositiveGapMeasure n) atTop (𝓝 (limit * ∏ i, (energy i)⁻¹)) := by
  have hDom : ∀ᶠ β : ℝ in atTop, ∀ᵐ gap ∂goldstonePositiveGapMeasure n,
      ‖cutoff β gap * goldstoneGapWeight energy gap‖ ≤ goldstoneGapWeight energy gap := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    filter_upwards [goldstone_gap_ae_positive n] with gap hGap
    have hWeight : 0 ≤ goldstoneGapWeight energy gap :=
      Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg hWeight]
    exact mul_le_of_le_one_left hWeight (hBound β hβ gap hGap)
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := goldstonePositiveGapMeasure n) (l := atTop)
    (F := fun β gap => cutoff β gap * goldstoneGapWeight energy gap)
    (f := fun gap => limit * goldstoneGapWeight energy gap) (goldstoneGapWeight energy)
    (Eventually.of_forall fun β =>
      ((hMeas β).mul (goldstone_gap_weight_continuous energy).measurable).aestronglyMeasurable)
    hDom (goldstone_gap_weight_integrable energy hEnergy)
    (Eventually.of_forall fun gap => (hLimit gap).mul tendsto_const_nhds)
  rwa [integral_const_mul, goldstone_gap_weight_integral energy hEnergy] at hDCT

/-- A zero-energy wrap cut leaves the product of the ordered internal energy denominators. -/
theorem goldstone_ordered_gap_integral_tendsto {n : ℕ} (energy : Fin n → ℝ)
    (hEnergy : ∀ i, 0 < energy i) :
    Tendsto (fun β : ℝ => ∫ gap, max 0 (1 - (∑ i, gap i) / β) * goldstoneGapWeight energy gap
      ∂goldstonePositiveGapMeasure n) atTop (𝓝 (∏ i, (energy i)⁻¹)) := by
  suffices h : Tendsto (fun β : ℝ => ∫ gap,
        max 0 (1 - (∑ i, gap i) / β) * goldstoneGapWeight energy gap
        ∂goldstonePositiveGapMeasure n) atTop (𝓝 (1 * ∏ i, (energy i)⁻¹)) by simpa using h
  refine goldstone_gap_integral_tendsto energy hEnergy _ 1 (fun β => ?_) ?_ ?_
  · fun_prop
  · intro β hβ gap hGap
    have hs : 0 ≤ ∑ i, gap i := Finset.sum_nonneg fun i _ => (hGap i).le
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (sub_le_self _ (div_nonneg hs hβ.le))
  · intro gap
    have h : Tendsto (fun β : ℝ => (∑ i, gap i) / β) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0)).const_mul (∑ i, gap i)
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max (h.const_sub 1)

/-- Once the zero-energy internal cut is eliminated, time-origin weight on the positive
wrap gap vanishes in the zero-temperature limit. -/
theorem goldstone_wrapping_gap_integral_tendsto_zero {n : ℕ} (energy : Fin n → ℝ)
    (hEnergy : ∀ i, 0 < energy i) (wrap : Fin n) :
    Tendsto (fun β : ℝ => ∫ gap,
      (if (∑ i, gap i) ≤ β then gap wrap / β else 0) * goldstoneGapWeight energy gap
      ∂goldstonePositiveGapMeasure n) atTop (𝓝 0) := by
  suffices h : Tendsto (fun β : ℝ => ∫ gap,
        (if (∑ i, gap i) ≤ β then gap wrap / β else 0) * goldstoneGapWeight energy gap
        ∂goldstonePositiveGapMeasure n) atTop (𝓝 (0 * ∏ i, (energy i)⁻¹)) by simpa using h
  refine goldstone_gap_integral_tendsto energy hEnergy _ 0 (fun β => ?_) ?_ ?_
  · apply Measurable.ite
    · exact measurableSet_le (by fun_prop) measurable_const
    · fun_prop
    · exact measurable_const
  · intro β hβ gap hGap
    split_ifs with hs
    · rw [Real.norm_of_nonneg (div_nonneg (hGap wrap).le hβ.le), div_le_one hβ]
      exact (Finset.single_le_sum (fun i _ => (hGap i).le) (Finset.mem_univ wrap)).trans hs
    · simp
  · intro gap
    have h : Tendsto (fun β : ℝ => gap wrap / β) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0)).const_mul (gap wrap)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (∑ i, gap i)] with β hβ
    exact (ite_eq_left hβ).symm

/-- If both the wrap energy and all internal excitation energies are positive,
the ordered diagram contributes zero after division by the total time. -/
theorem goldstone_positive_wrap_integral_tendsto_zero {n : ℕ} (energy : Fin n → ℝ)
    (hEnergy : ∀ i, 0 < energy i) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun β : ℝ => ∫ gap,
      (max 0 (1 - (∑ i, gap i) / β) * Real.exp (-w * max 0 (β - ∑ i, gap i))) *
        goldstoneGapWeight energy gap
      ∂goldstonePositiveGapMeasure n) atTop (𝓝 0) := by
  suffices h : Tendsto (fun β : ℝ => ∫ gap,
        (max 0 (1 - (∑ i, gap i) / β) * Real.exp (-w * max 0 (β - ∑ i, gap i))) *
          goldstoneGapWeight energy gap
        ∂goldstonePositiveGapMeasure n) atTop (𝓝 (0 * ∏ i, (energy i)⁻¹)) by simpa using h
  refine goldstone_gap_integral_tendsto energy hEnergy _ 0 (fun β => ?_) ?_ ?_
  · fun_prop
  · intro β hβ gap hGap
    have hs : 0 ≤ ∑ i, gap i := Finset.sum_nonneg fun i _ => (hGap i).le
    have hA : max 0 (1 - (∑ i, gap i) / β) ≤ 1 :=
      max_le (by norm_num) (sub_le_self _ (div_nonneg hs hβ.le))
    have hExp : Real.exp (-w * max 0 (β - ∑ i, gap i)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (le_max_left _ _))
    rw [norm_mul, Real.norm_of_nonneg (le_max_left _ _), Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_one₀ hA (Real.exp_pos _).le hExp
  · intro gap
    let s : ℝ := ∑ i, gap i
    have hFrac : Tendsto (fun β : ℝ => s / β) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0)).const_mul s
    have hA : Tendsto (fun β : ℝ => max 0 (1 - s / β)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max (hFrac.const_sub 1)
    have hBig : Tendsto (fun β : ℝ => w * max 0 (β - s)) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      filter_upwards [eventually_ge_atTop (M / w + s)] with β hβ
      have hDiv : M / w ≤ β - s := by linarith
      calc
        M ≤ (β - s) * w := (div_le_iff₀ hw).mp hDiv
        _ = w * (β - s) := mul_comm _ _
        _ ≤ w * max 0 (β - s) := mul_le_mul_of_nonneg_left (le_max_right _ _) hw.le
    have hExp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hBig
    simpa only [s, Function.comp_def, neg_mul, mul_zero] using hA.mul hExp

end

end Coelestis.Correlation


/-!
# CR-07 · Replacing a zero-energy internal gap by the wrap gap

This affine substitution exchanges one internal time gap with the unused
time in the period. It is an involution preserving both the open gap simplex
and product Lebesgue measure.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix MeasureTheory Set
open scoped BigOperators

/-- The linear part of replacing internal coordinate j by the wrap gap. -/
def goldstoneWrapSwapMatrix {n : ℕ} (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).updateRow j (fun _ => -1)

/-- Exchange gap j and the implicit wrap gap β − Σ d. -/
def goldstoneWrapGapSwap {n : ℕ} (j : Fin n) (β : ℝ) (d : Fin n → ℝ) : Fin n → ℝ :=
  goldstoneWrapSwapMatrix j *ᵥ d + Pi.single j β

theorem goldstone_wrap_gap_swap_measurePreserving {n : ℕ} (j : Fin n) (β : ℝ) :
    MeasurePreserving (goldstoneWrapGapSwap j β) := by
  have hRow :
      (∑ k : Fin n, (-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) k) = fun _ => -1 := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hDet : (goldstoneWrapSwapMatrix j).det = -1 := by
    simpa only [hRow, goldstoneWrapSwapMatrix, Matrix.det_one, smul_eq_mul, mul_one] using
      (Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) ℝ) j (fun _ => -1))
  have hMatrix : MeasurePreserving (goldstoneWrapSwapMatrix j).mulVecLin := by
    refine ⟨by fun_prop, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (M := goldstoneWrapSwapMatrix j)
      (by rw [hDet]; exact neg_ne_zero.mpr one_ne_zero), hDet]
    simp
  exact (measurePreserving_add_right volume (Pi.single j β)).comp hMatrix

theorem goldstone_wrap_gap_swap_at {n : ℕ} (j : Fin n) (β : ℝ) (d : Fin n → ℝ) :
    goldstoneWrapGapSwap j β d j = β - ∑ i, d i := by
  simp only [goldstoneWrapGapSwap, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct,
    goldstoneWrapSwapMatrix, Matrix.updateRow_self, neg_one_mul, Finset.sum_neg_distrib]
  ring

theorem goldstone_wrap_gap_swap_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (β : ℝ)
    (d : Fin n → ℝ) : goldstoneWrapGapSwap j β d i = d i := by
  simp only [goldstoneWrapGapSwap, Pi.add_apply, Pi.single_eq_of_ne hij, Matrix.mulVec, dotProduct,
    goldstoneWrapSwapMatrix, Matrix.updateRow_ne hij, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_zero]

theorem goldstone_wrap_gap_swap_sum {n : ℕ} (j : Fin n) (β : ℝ) (d : Fin n → ℝ) :
    (∑ i, goldstoneWrapGapSwap j β d i) = β - d j := by
  have hBefore := Finset.sum_erase_add Finset.univ d (Finset.mem_univ j)
  have hAfter := Finset.sum_erase_add Finset.univ (goldstoneWrapGapSwap j β d) (Finset.mem_univ j)
  have hAgree : (∑ i ∈ Finset.univ.erase j, goldstoneWrapGapSwap j β d i) =
      ∑ i ∈ Finset.univ.erase j, d i :=
    Finset.sum_congr rfl fun i hi => goldstone_wrap_gap_swap_ne (Finset.ne_of_mem_erase hi) β d
  rw [hAgree, goldstone_wrap_gap_swap_at] at hAfter
  linarith only [hBefore, hAfter]

theorem goldstone_wrap_gap_swap_involutive {n : ℕ} (j : Fin n) (β : ℝ) :
    Function.Involutive (goldstoneWrapGapSwap j β) := by
  intro d
  funext i
  by_cases hi : i = j
  · subst i
    rw [goldstone_wrap_gap_swap_at, goldstone_wrap_gap_swap_sum]
    ring
  · rw [goldstone_wrap_gap_swap_ne hi, goldstone_wrap_gap_swap_ne hi]

/-- The affine swap maps the strict positive time-gap simplex onto itself. -/
theorem goldstone_wrap_gap_swap_mem_simplex {n : ℕ} (j : Fin n) (β : ℝ) (d : Fin n → ℝ) :
    ((∀ i, 0 < goldstoneWrapGapSwap j β d i) ∧ (∑ i, goldstoneWrapGapSwap j β d i) < β) ↔
      ((∀ i, 0 < d i) ∧ (∑ i, d i) < β) := by
  have hPreserve (a : Fin n → ℝ) (ha : (∀ i, 0 < a i) ∧ (∑ i, a i) < β) :
      (∀ i, 0 < goldstoneWrapGapSwap j β a i) ∧ (∑ i, goldstoneWrapGapSwap j β a i) < β := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = j
      · subst i
        rw [goldstone_wrap_gap_swap_at]
        exact sub_pos.mpr ha.2
      · rw [goldstone_wrap_gap_swap_ne hi]
        exact ha.1 i
    · rw [goldstone_wrap_gap_swap_sum]
      exact sub_lt_self _ (ha.1 j)
  refine ⟨fun h => ?_, hPreserve d⟩
  simpa only [goldstone_wrap_gap_swap_involutive j β d] using hPreserve (goldstoneWrapGapSwap j β d) h

end Coelestis.Correlation

namespace Coelestis.Correlation

open Filter MeasureTheory Set Topology
open scoped BigOperators

noncomputable section

/-- Exponential propagation in all cyclic gaps, with the unused time
carrying the energy of the wrap cut. -/
def goldstoneCyclicWeight {n : ℕ} (energy : Fin (n + 1) → ℝ)
    (β : ℝ) (d : Fin n → ℝ) : ℝ :=
  Real.exp (-(energy (Fin.last n) * (β - ∑ i, d i) + ∑ i, energy i.castSucc * d i))

private theorem cyclicWeight_eq {n : ℕ} (energy : Fin (n + 1) → ℝ)
    (β : ℝ) (d : Fin n → ℝ) :
    goldstoneCyclicWeight energy β d =
      Real.exp (-energy (Fin.last n) * (β - ∑ i, d i)) *
        goldstoneGapWeight (fun i => energy i.castSucc) d := by
  unfold goldstoneCyclicWeight goldstoneGapWeight
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

private theorem gapPositiveMeasure_eq_restrict (n : ℕ) :
    goldstonePositiveGapMeasure n =
      (volume : Measure (Fin n → ℝ)).restrict (univ.pi fun _ => Ioi (0 : ℝ)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

/-- When an internal cut has zero energy, swap it with the wrap cut. The
resulting positive gap integrand carries the new wrap gap divided by β. -/
private theorem zero_internal_cut_swap_integral {n : ℕ} (energy : Fin (n + 1) → ℝ)
    (j : Fin n) (hj : energy j.castSucc = 0) {β : ℝ} (hβ : 0 < β) :
    (∫ d, max 0 (1 - (∑ i, d i) / β) * goldstoneCyclicWeight energy β d
      ∂goldstonePositiveGapMeasure n) =
    ∫ d, (if (∑ i, d i) < β then d j / β else 0) *
      goldstoneGapWeight (fun i => if i = j then energy (Fin.last n) else energy i.castSucc) d
      ∂goldstonePositiveGapMeasure n := by
  let P : Set (Fin n → ℝ) := univ.pi (fun _ => Ioi 0)
  let D : Set (Fin n → ℝ) := {d | (∀ i, 0 < d i) ∧ (∑ i, d i) < β}
  let a := fun i : Fin n => if i = j then energy (Fin.last n) else energy i.castSucc
  let swap := goldstoneWrapGapSwap j β
  let f := fun d => max 0 (1 - (∑ i, d i) / β) * goldstoneCyclicWeight energy β d
  let g := fun d => d j / β * goldstoneGapWeight a d
  have hP : MeasurableSet P := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hD : MeasurableSet D := by
    have hBelow : MeasurableSet {d : Fin n → ℝ | (∑ i, d i) < β} :=
      measurableSet_lt (by fun_prop) measurable_const
    have hSet : D = P ∩ {d | (∑ i, d i) < β} := by
      ext d
      simp [D, P]
    rw [hSet]
    exact hP.inter hBelow
  have hCont : Continuous f := by
    unfold f goldstoneCyclicWeight
    fun_prop
  have hSwap := goldstone_wrap_gap_swap_measurePreserving j β
  have hSwapD (d) : swap d ∈ D ↔ d ∈ D := goldstone_wrap_gap_swap_mem_simplex j β d
  have hEq (d : Fin n → ℝ) (hd : d ∈ D) : f (swap d) = g d := by
    have hPos : 0 < d j := hd.1 j
    have hTimeOrigin : max 0 (1 - (∑ i, swap d i) / β) = d j / β := by
      rw [show (∑ i, swap d i) = β - d j from goldstone_wrap_gap_swap_sum j β d, sub_div,
        div_self hβ.ne', sub_sub_cancel, max_eq_right (div_nonneg hPos.le hβ.le)]
    have hOld := Finset.sum_erase_add Finset.univ
      (fun i : Fin n => energy i.castSucc * swap d i) (Finset.mem_univ j)
    have hNew := Finset.sum_erase_add Finset.univ (fun i : Fin n => a i * d i) (Finset.mem_univ j)
    have hEqual : (∑ i ∈ Finset.univ.erase j, energy i.castSucc * swap d i) =
        ∑ i ∈ Finset.univ.erase j, a i * d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij := Finset.ne_of_mem_erase hi
      simp [a, hij, swap, goldstone_wrap_gap_swap_ne hij]
    have hSplit : energy (Fin.last n) * (β - ∑ i, swap d i) +
        (∑ i, energy i.castSucc * swap d i) = ∑ i, a i * d i := by
      rw [show (∑ i, swap d i) = β - d j from goldstone_wrap_gap_swap_sum j β d, sub_sub_cancel]
      rw [hEqual] at hOld
      simp only [hj, zero_mul, add_zero] at hOld
      simp only [a, ite_true] at hNew
      linarith only [hOld, hNew]
    unfold f g goldstoneCyclicWeight goldstoneGapWeight
    rw [hTimeOrigin, hSplit, ← Real.exp_sum]
    simp only [neg_mul, Finset.sum_neg_distrib]
  have hFirst (d : Fin n → ℝ) : P.indicator f d = D.indicator f d := by
    by_cases hd : d ∈ P
    · by_cases hs : (∑ i, d i) < β
      · have hDmem : d ∈ D := ⟨fun i => hd i (mem_univ _), hs⟩
        simp only [indicator_of_mem hd, indicator_of_mem hDmem]
      · have hNot : d ∉ D := fun hd' => hs hd'.2
        have hFrac : 1 ≤ (∑ i, d i) / β := (le_div_iff₀ hβ).mpr (by simpa using le_of_not_gt hs)
        rw [indicator_of_mem hd, indicator_of_notMem hNot]
        simp [f, max_eq_left (sub_nonpos.mpr hFrac)]
    · have hNot : d ∉ D := fun hd' => hd (fun i _ => hd'.1 i)
      simp only [indicator_of_notMem hd, indicator_of_notMem hNot]
  have hMiddle (d : Fin n → ℝ) : D.indicator f (swap d) = D.indicator g d := by
    by_cases hd : d ∈ D
    · rw [indicator_of_mem ((hSwapD d).mpr hd), indicator_of_mem hd, hEq d hd]
    · rw [indicator_of_notMem (fun h => hd ((hSwapD d).mp h)), indicator_of_notMem hd]
  have hLast (d : Fin n → ℝ) :
      D.indicator g d =
        P.indicator (fun d => (if (∑ i, d i) < β then d j / β else 0) * goldstoneGapWeight a d) d := by
    by_cases hd : d ∈ P
    · rw [indicator_of_mem hd]
      have hdPos : ∀ i, 0 < d i := fun i => hd i (mem_univ _)
      simp [D, indicator, hdPos, g]
    · have hNot : d ∉ D := fun hd' => hd (fun i _ => hd'.1 i)
      rw [indicator_of_notMem hNot, indicator_of_notMem hd]
  calc
    _ = ∫ d, P.indicator f d := by
      rw [integral_indicator hP, gapPositiveMeasure_eq_restrict]
    _ = ∫ d, D.indicator f d :=
      integral_congr_ae (Eventually.of_forall hFirst)
    _ = ∫ d, D.indicator f (swap d) := by
      calc
        _ = ∫ y, D.indicator f y ∂Measure.map swap volume := by rw [hSwap.map_eq]
        _ = _ := integral_map hSwap.measurable.aemeasurable
          (hCont.measurable.indicator hD).aestronglyMeasurable
    _ = ∫ d, D.indicator g d :=
      integral_congr_ae (Eventually.of_forall hMiddle)
    _ = _ := by
      rw [gapPositiveMeasure_eq_restrict, ← integral_indicator hP]
      exact integral_congr_ae (Eventually.of_forall hLast)

private theorem strict_wrapping_gap_limit {n : ℕ} (energy : Fin n → ℝ)
    (hEnergy : ∀ i, 0 < energy i) (j : Fin n) :
    Tendsto (fun β : ℝ => ∫ d,
      (if (∑ i, d i) < β then d j / β else 0) * goldstoneGapWeight energy d
      ∂goldstonePositiveGapMeasure n) atTop (𝓝 0) := by
  suffices h : Tendsto (fun β : ℝ => ∫ d,
      (if (∑ i, d i) < β then d j / β else 0) * goldstoneGapWeight energy d
      ∂goldstonePositiveGapMeasure n) atTop (𝓝 (0 * ∏ i, (energy i)⁻¹)) by simpa using h
  refine goldstone_gap_integral_tendsto energy hEnergy _ 0 (fun β => ?_) ?_ ?_
  · exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const
  · intro β hβ d hd
    split_ifs with hs
    · rw [Real.norm_of_nonneg (div_nonneg (hd j).le hβ.le), div_le_one hβ]
      exact (Finset.single_le_sum (fun i _ => (hd i).le) (Finset.mem_univ j)).trans hs.le
    · simp
  · intro d
    have h : Tendsto (fun β : ℝ => d j / β) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0)).const_mul (d j)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (∑ i, d i)] with β hβ
    exact (ite_eq_left hβ).symm

/-- For a connected diagram's nonnegative cut energies, at most one cut has
zero energy. The rescaled time-gap integral converges to the product of the
internal propagator denominators exactly when the wrap cut has zero energy. -/
theorem goldstone_cyclic_gap_integral_tendsto {n : ℕ} (energy : Fin (n + 1) → ℝ)
    (hNonneg : ∀ cut, 0 ≤ energy cut)
    (hUnique : ∀ {i j}, energy i = 0 → energy j = 0 → i = j) :
    Tendsto (fun β : ℝ =>
      ∫ d, max 0 (1 - (∑ i, d i) / β) * goldstoneCyclicWeight energy β d
      ∂goldstonePositiveGapMeasure n) atTop
      (𝓝 (if energy (Fin.last n) = 0 then ∏ i : Fin n, (energy i.castSucc)⁻¹ else 0)) := by
  by_cases hw : energy (Fin.last n) = 0
  · rw [ite_eq_left hw]
    have hInside (i : Fin n) : 0 < energy i.castSucc := by
      refine lt_of_le_of_ne (hNonneg _) fun hEq => ?_
      have hCut := hUnique hEq.symm hw
      exact Fin.castSucc_ne_last i hCut
    simpa only [cyclicWeight_eq, hw, neg_zero, zero_mul, Real.exp_zero, one_mul] using
      goldstone_ordered_gap_integral_tendsto (fun i => energy i.castSucc) hInside
  · rw [ite_eq_right hw]
    have hWrap : 0 < energy (Fin.last n) := lt_of_le_of_ne (hNonneg _) fun hEq => hw hEq.symm
    by_cases hAll : ∀ i : Fin n, 0 < energy i.castSucc
    · refine (goldstone_positive_wrap_integral_tendsto_zero _ hAll hWrap).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      apply integral_congr_ae
      filter_upwards with d
      by_cases hs : (∑ i, d i) ≤ β
      · rw [max_eq_right (sub_nonneg.mpr hs), cyclicWeight_eq, mul_assoc]
      · have hFrac : 1 ≤ (∑ i, d i) / β :=
          (le_div_iff₀ hβ).mpr (by simpa using (le_of_lt (lt_of_not_ge hs)))
        simp [max_eq_left (sub_nonpos.mpr hFrac)]
    · obtain ⟨j, hj⟩ := not_forall.mp hAll
      have hZero : energy j.castSucc = 0 := le_antisymm (le_of_not_gt hj) (hNonneg _)
      have hNew (i : Fin n) : 0 < if i = j then energy (Fin.last n) else energy i.castSucc := by
        split_ifs with hij
        · exact hWrap
        · refine lt_of_le_of_ne (hNonneg _) fun hEq => ?_
          exact hij (Fin.castSucc_injective n (hUnique hEq.symm hZero))
      refine (strict_wrapping_gap_limit _ hNew j).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      exact (zero_internal_cut_swap_integral energy j hZero hβ).symm

end

end Coelestis.Correlation


/-!
# CR-07 · Ordered simplex as a product-Lebesgue integral

The recursive interval integrals used for the vendored time-ordered
amplitudes agree with a single set integral against product Lebesgue measure.
The simplex uses the same half-open intervals as the interval integrals.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open MeasureTheory Set

/-- The ordered times with the earliest coordinate positive and each exposed
time bounded above by the previous time. -/
def goldstoneOrderedTimeRegion : (n : ℕ) → ℝ → Set (Fin n → ℝ)
  | 0, _ => univ
  | n + 1, β => {t | t 0 ∈ Ioc 0 β ∧ (fun i => t i.succ) ∈ goldstoneOrderedTimeRegion n (t 0)}

private theorem goldstoneOrderedTimeRegion_measurable_param (n : ℕ) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ goldstoneOrderedTimeRegion n p.1} := by
  induction n with
  | zero => simp [goldstoneOrderedTimeRegion]
  | succ n ih =>
    have hFirst : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) => p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have hTail : Measurable
        (fun p : ℝ × (Fin (n + 1) → ℝ) => (p.2 0, fun i : Fin n => p.2 i.succ)) :=
      hFirst.prodMk (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    change MeasurableSet (({p : ℝ × (Fin (n + 1) → ℝ) | (0 : ℝ) < p.2 0} ∩
      {p | p.2 0 ≤ p.1}) ∩
        (fun p : ℝ × (Fin (n + 1) → ℝ) => (p.2 0, fun i : Fin n => p.2 i.succ)) ⁻¹'
          {p | p.2 ∈ goldstoneOrderedTimeRegion n p.1})
    exact ((measurableSet_lt measurable_const hFirst).inter (measurableSet_le hFirst measurable_fst)).inter
      (hTail ih)

private theorem goldstoneOrderedTimeRegion_measurable (n : ℕ) (β : ℝ) :
    MeasurableSet (goldstoneOrderedTimeRegion n β) :=
  (measurable_const.prodMk measurable_id) (goldstoneOrderedTimeRegion_measurable_param n)

private theorem goldstoneOrderedTimeRegion_subset_box {n : ℕ} {β : ℝ} :
    goldstoneOrderedTimeRegion n β ⊆ univ.pi (fun _ => Icc 0 β) := by
  induction n generalizing β with
  | zero =>
    intro t _ i _
    exact Fin.elim0 i
  | succ n ih =>
    intro t ht i _
    have ht0 : t 0 ∈ Ioc 0 β := ht.1
    have hTail : (fun j : Fin n => t j.succ) ∈ univ.pi (fun _ => Icc 0 (t 0)) := ih ht.2
    refine Fin.cases ⟨ht0.1.le, ht0.2⟩ (fun j => ?_) i
    exact ⟨(hTail j (mem_univ _)).1, (hTail j (mem_univ _)).2.trans ht0.2⟩

/-- The vendored recursively ordered integral is the product-Lebesgue set integral
over the same ordered region for a continuous integrand and a nonnegative time bound. -/
theorem goldstone_orderedSimplex_eq_product_integral {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {f : (Fin n → ℝ) → ℂ} (hf : Continuous f) :
    (∫ t in goldstoneOrderedTimeRegion n β, f t) = intervalIntegral.orderedSimplexIntegral n β f := by
  induction n generalizing β with
  | zero =>
    have hConst : f = fun _ => f Fin.elim0 :=
      funext fun t => congrArg f (funext fun i => Fin.elim0 i)
    have hVol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      rw [volume_pi, Measure.pi_empty_univ]
    rw [goldstoneOrderedTimeRegion, Measure.restrict_univ, intervalIntegral.orderedSimplexIntegral_zero,
      hConst, integral_const]
    simp [measureReal_def, hVol]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    let F := (goldstoneOrderedTimeRegion (n + 1) β).indicator f
    have hMap : MeasurePreserving e
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have hCons (x : ℝ) (y : Fin n → ℝ) : e (x, y) = Fin.cons x y := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hF : Integrable F :=
      ((hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
        goldstoneOrderedTimeRegion_subset_box).integrable_indicator
          (goldstoneOrderedTimeRegion_measurable (n + 1) β)
    have hInt : Integrable (F ∘ e) ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      (hMap.integrable_comp_emb e.measurableEmbedding).2 hF
    calc
      _ = ∫ p : ℝ × (Fin n → ℝ), (F ∘ e) p ∂((volume : Measure ℝ).prod volume) := by
        calc
          _ = ∫ t, F t := (integral_indicator
            (goldstoneOrderedTimeRegion_measurable (n + 1) β)).symm
          _ = _ := (hMap.integral_comp' F).symm
      _ = ∫ x : ℝ, ∫ y : Fin n → ℝ, (F ∘ e) (x, y) := integral_prod _ hInt
      _ = _ := by
        rw [intervalIntegral.orderedSimplexIntegral_succ, intervalIntegral.integral_of_le hβ,
          ← integral_indicator measurableSet_Ioc]
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ Ioc 0 β
        · have hTailCont : Continuous (fun y : Fin n → ℝ => f (Fin.cons x y)) :=
            hf.comp (by fun_prop)
          rw [indicator_of_mem hx, ← ih hx.1.le hTailCont,
            ← integral_indicator (goldstoneOrderedTimeRegion_measurable n x)]
          apply integral_congr_ae
          filter_upwards with y
          change (goldstoneOrderedTimeRegion (n + 1) β).indicator f (e (x, y)) = _
          rw [hCons]
          have hRegion : Fin.cons x y ∈ goldstoneOrderedTimeRegion (n + 1) β ↔
              y ∈ goldstoneOrderedTimeRegion n x := by
            let time : Fin (n + 1) → ℝ := Fin.cons x y
            change (time 0 ∈ Ioc 0 β ∧
              (fun i : Fin n => time i.succ) ∈ goldstoneOrderedTimeRegion n (time 0)) ↔ _
            simp only [time, Fin.cons_zero, Fin.cons_succ, hx, true_and]
          by_cases hMem : y ∈ goldstoneOrderedTimeRegion n x
          · rw [indicator_of_mem (hRegion.mpr hMem), indicator_of_mem hMem]
          · rw [indicator_of_notMem (fun h => hMem (hRegion.mp h)), indicator_of_notMem hMem]
        · rw [indicator_of_notMem hx]
          have hZero (y : Fin n → ℝ) : (F ∘ e) (x, y) = 0 := by
            change (goldstoneOrderedTimeRegion (n + 1) β).indicator f (e (x, y)) = _
            rw [hCons]
            have hNot : ¬ (0 < x ∧ x ≤ β) := hx
            simp [goldstoneOrderedTimeRegion, hNot, indicator]
          simp only [hZero, integral_zero]

end Coelestis.Correlation


/-!
# CR-07 · Unit-Jacobian ordered-time differences

The triangular difference matrix converts an ordered time vector to consecutive
gaps and the earliest time. Its determinant is one, so Lebesgue measure is preserved.
The sum of the resulting coordinates is the latest time.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix MeasureTheory
open scoped BigOperators

/-- Subtract the next time from each time, with the last coordinate left unchanged. -/
def goldstoneTimeDifferenceMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => if j = i then 1 else if j.val = i.val + 1 then -1 else 0

private theorem timeDifference_det (n : ℕ) : (goldstoneTimeDifferenceMatrix n).det = 1 := by
  have hTriangular : (goldstoneTimeDifferenceMatrix n).IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    have hne : j ≠ i := fun hEq => (lt_irrefl i.val) (hEq ▸ h)
    have hSucc : j.val ≠ i.val + 1 := by omega
    simp [goldstoneTimeDifferenceMatrix, hne, hSucc]
  rw [Matrix.det_of_isUpperTriangular hTriangular]
  simp [goldstoneTimeDifferenceMatrix]

theorem goldstone_time_difference_measurePreserving (n : ℕ) :
    MeasurePreserving (goldstoneTimeDifferenceMatrix n).mulVecLin := by
  refine ⟨by fun_prop, ?_⟩
  have hdet := timeDifference_det n
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (M := goldstoneTimeDifferenceMatrix n)
    (by rw [hdet]; exact one_ne_zero), hdet]
  simp

theorem goldstone_time_difference_apply {n : ℕ} (time : Fin (n + 1) → ℝ) (i : Fin n) :
    (goldstoneTimeDifferenceMatrix n *ᵥ time) i.castSucc = time i.castSucc - time i.succ := by
  have hRow (j : Fin (n + 1)) :
      goldstoneTimeDifferenceMatrix n i.castSucc j =
        (if j = i.castSucc then 1 else 0) - (if j = i.succ then 1 else 0) := by
    have hSucc : j.val = i.castSucc.val + 1 ↔ j = i.succ := by
      constructor
      · intro h
        apply Fin.ext
        change j.val = i.val + 1
        exact h
      · rintro rfl
        rfl
    simp only [goldstoneTimeDifferenceMatrix, hSucc]
    by_cases h : j = i.castSucc
    · have hne : j ≠ i.succ := by
        intro h'
        have hval := congrArg Fin.val (h.symm.trans h')
        change i.val = i.val + 1 at hval
        omega
      simp only [ite_eq_left h, ite_eq_right hne, sub_zero]
    · by_cases h' : j = i.succ
      · simp only [ite_eq_right h, ite_eq_left h', zero_sub]
      · simp only [ite_eq_right h, ite_eq_right h', sub_zero]
  simp only [Matrix.mulVec, dotProduct, hRow, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem goldstone_time_difference_last {n : ℕ} (time : Fin (n + 1) → ℝ) :
    (goldstoneTimeDifferenceMatrix n *ᵥ time) (Fin.last n) = time (Fin.last n) := by
  have hRow (j : Fin (n + 1)) :
      goldstoneTimeDifferenceMatrix n (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
    have h : j.val ≠ (Fin.last n).val + 1 := fun hj => j.isLt.ne hj
    simp only [goldstoneTimeDifferenceMatrix, ite_eq_right h]
  simp only [Matrix.mulVec, dotProduct, hRow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem goldstone_time_difference_sum {n : ℕ} (time : Fin (n + 1) → ℝ) :
    (∑ i, (goldstoneTimeDifferenceMatrix n *ᵥ time) i) = time 0 := by
  have h₁ := Fin.sum_univ_castSucc time
  have h₂ := Fin.sum_univ_succ time
  rw [Fin.sum_univ_castSucc, goldstone_time_difference_last]
  simp_rw [goldstone_time_difference_apply, Finset.sum_sub_distrib]
  linarith


end Coelestis.Correlation


/-!
# CR-07 · Integrating the earliest time in gap coordinates

On the simplex in gap coordinates, the earliest time has an interval of
length equal to the unused time in the period. For an integrand depending
only on the internal gaps, Fubini evaluates that time integral exactly.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open MeasureTheory Set
open scoped BigOperators

/-- The positive internal gap coordinates and the compatible earliest time. -/
def goldstoneGapOriginRegion (n : ℕ) (β : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ univ.pi (fun _ => Ioi (0 : ℝ)) ∧ p.2 ∈ Ioc 0 (β - ∑ i, p.1 i)}

private theorem goldstoneGapOriginRegion_measurable (n : ℕ) (β : ℝ) :
    MeasurableSet (goldstoneGapOriginRegion n β) := by
  have hOrtho : MeasurableSet (univ.pi fun _ : Fin n => Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hTop : Measurable (fun p : (Fin n → ℝ) × ℝ => β - ∑ i, p.1 i) := by fun_prop
  change MeasurableSet ((Prod.fst ⁻¹' (univ.pi fun _ : Fin n => Ioi (0 : ℝ))) ∩
    ({p : (Fin n → ℝ) × ℝ | (0 : ℝ) < p.2} ∩ {p | p.2 ≤ β - ∑ i, p.1 i}))
  exact (measurable_fst hOrtho).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd hTop))

private theorem goldstoneGapOriginRegion_subset_box (n : ℕ) (β : ℝ) :
    goldstoneGapOriginRegion n β ⊆ (univ.pi fun _ => Icc (0 : ℝ) β).prod (Icc 0 β) := by
  intro p hp
  have hPos (i : Fin n) : 0 < p.1 i := hp.1 i (mem_univ _)
  have hs : 0 ≤ ∑ i, p.1 i := Finset.sum_nonneg fun i _ => (hPos i).le
  have hUpper : p.2 ≤ β - ∑ i, p.1 i := hp.2.2
  have hTime0 : 0 < p.2 := hp.2.1
  have hSum : (∑ i, p.1 i) ≤ β := by linarith
  refine ⟨fun i _ => ⟨(hPos i).le, ?_⟩, ⟨hTime0.le, by linarith⟩⟩
  exact (Finset.single_le_sum (fun i _ => (hPos i).le) (Finset.mem_univ i)).trans hSum

/-- Fubini removes the earliest time, leaving the nonnegative unused time as
a scalar weight on the positive internal gaps. -/
theorem goldstone_integral_gap_origin {n : ℕ} (β : ℝ)
    {f : (Fin n → ℝ) → ℂ} (hf : Continuous f) :
    (∫ p in goldstoneGapOriginRegion n β, f p.1) =
      ∫ d in univ.pi (fun _ => Ioi (0 : ℝ)), max 0 (β - ∑ i, d i) • f d := by
  let F := (goldstoneGapOriginRegion n β).indicator (fun p => f p.1)
  have hPos : MeasurableSet (univ.pi fun _ : Fin n => Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hBox : IsCompact ((univ.pi fun _ : Fin n => Icc (0 : ℝ) β).prod (Icc (0 : ℝ) β)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hInt : Integrable F ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) :=
    (((hf.comp continuous_fst).continuousOn.integrableOn_compact hBox).mono_set
      (goldstoneGapOriginRegion_subset_box n β)).integrable_indicator
        (goldstoneGapOriginRegion_measurable n β)
  calc
    _ = ∫ p, F p ∂((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) :=
      (integral_indicator (goldstoneGapOriginRegion_measurable n β)).symm
    _ = ∫ d : Fin n → ℝ, ∫ t : ℝ, F (d, t) := integral_prod _ hInt
    _ = _ := by
      rw [← integral_indicator hPos]
      apply integral_congr_ae
      filter_upwards with d
      by_cases hd : d ∈ univ.pi (fun _ => Ioi (0 : ℝ))
      · have hdPos : ∀ i, 0 < d i := by simpa only [mem_univ_pi, mem_Ioi] using hd
        rw [indicator_of_mem hd]
        have hSlice (t : ℝ) : F (d, t) = (Ioc 0 (β - ∑ i, d i)).indicator (fun _ => f d) t := by
          simp [F, goldstoneGapOriginRegion, hdPos, indicator]
        simp_rw [hSlice]
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc,
          sub_zero, max_comm]
      · have hdNeg : ¬ ∀ i, 0 < d i := by simpa only [mem_univ_pi, mem_Ioi] using hd
        rw [indicator_of_notMem hd]
        have hSlice (t : ℝ) : F (d, t) = 0 := by simp [F, goldstoneGapOriginRegion, hdNeg, indicator]
        simp only [hSlice, integral_zero]

end Coelestis.Correlation

namespace Coelestis.Correlation

open Filter Matrix MeasureTheory Set
open scoped BigOperators

noncomputable section

private theorem orderedTimeRegion_iff_chain {n : ℕ} (β : ℝ) (t : Fin (n + 1) → ℝ) :
    t ∈ goldstoneOrderedTimeRegion (n + 1) β ↔
      0 < t (Fin.last n) ∧ t 0 ≤ β ∧ Antitone t := by
  induction n generalizing β with
  | zero =>
    have hAnti : Antitone t := by
      intro i j _
      have heq : j = i := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
      exact (congrArg t heq).le
    simp [goldstoneOrderedTimeRegion, hAnti]
  | succ n ih =>
    let tail : Fin (n + 1) → ℝ := fun i => t i.succ
    change ((t 0 ∈ Ioc 0 β) ∧ tail ∈ goldstoneOrderedTimeRegion (n + 1) (t 0)) ↔ _
    rw [ih (t 0) tail]
    constructor
    · rintro ⟨hFirst, hLast, hLower, hAnti⟩
      refine ⟨by simpa [tail, Fin.succ_last] using hLast, hFirst.2,
        Fin.antitone_iff_succ_le.mpr ?_⟩
      intro i
      refine Fin.cases hLower (fun j => ?_) i
      exact hAnti (show j.castSucc ≤ j.succ by
        change j.val ≤ j.val + 1
        omega)
    · rintro ⟨hLast, hUpper, hAnti⟩
      refine ⟨⟨hLast.trans_le (hAnti (Fin.zero_le _)), hUpper⟩,
        by simpa [tail, Fin.succ_last] using hLast, hAnti (Fin.zero_le _), ?_⟩
      intro i j h
      exact hAnti (Fin.succ_le_succ_iff.mpr h)

/-- Consecutive internal time gaps together with the last, earliest time. -/
def goldstoneGapCoordinates {n : ℕ} (t : Fin (n + 1) → ℝ) : (Fin n → ℝ) × ℝ :=
  (fun i => t i.castSucc - t i.succ, t (Fin.last n))

private theorem gapCoordinates_sum {n : ℕ} (t : Fin (n + 1) → ℝ) :
    (∑ i, (goldstoneGapCoordinates t).1 i) + (goldstoneGapCoordinates t).2 = t 0 := by
  have h := goldstone_time_difference_sum t
  rw [Fin.sum_univ_castSucc, goldstone_time_difference_last] at h
  simpa only [goldstoneGapCoordinates, goldstone_time_difference_apply] using h

private theorem gapCoordinates_measurePreserving (n : ℕ) :
    MeasurePreserving (goldstoneGapCoordinates (n := n)) (volume : Measure (Fin (n + 1) → ℝ))
      ((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have he : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hEq : goldstoneGapCoordinates (n := n) =
      Prod.swap ∘ e ∘ (goldstoneTimeDifferenceMatrix n).mulVecLin := by
    funext t
    apply Prod.ext
    · funext i
      change t i.castSucc - t i.succ = (goldstoneTimeDifferenceMatrix n *ᵥ t) ((Fin.last n).succAbove i)
      rw [Fin.succAbove_last, goldstone_time_difference_apply]
    · change t (Fin.last n) = (goldstoneTimeDifferenceMatrix n *ᵥ t) (Fin.last n)
      rw [goldstone_time_difference_last]
  rw [hEq]
  exact Measure.measurePreserving_swap.comp (he.comp (goldstone_time_difference_measurePreserving n))

private theorem orderedTimeRegion_gapOrigin_ae {n : ℕ} (β : ℝ) :
    ∀ᵐ t : Fin (n + 1) → ℝ, t ∈ goldstoneOrderedTimeRegion (n + 1) β ↔
      goldstoneGapCoordinates t ∈ goldstoneGapOriginRegion n β := by
  have hNe : ∀ᵐ d : Fin n → ℝ, ∀ i, d i ≠ 0 := by
    change ∀ᵐ d ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)), ∀ i, d i ≠ 0
    exact eventually_all.2 fun i => Measure.ae_eval_ne (fun _ : Fin n => volume) i 0
  have hCoords : ∀ᵐ t : Fin (n + 1) → ℝ, ∀ i, (goldstoneGapCoordinates t).1 i ≠ 0 :=
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Fin n → ℝ)))
      (ν := (volume : Measure ℝ))).comp
        (gapCoordinates_measurePreserving n).quasiMeasurePreserving).ae hNe
  filter_upwards [hCoords] with t ht
  have hSum := gapCoordinates_sum t
  change (∑ i : Fin n, (t i.castSucc - t i.succ)) + t (Fin.last n) = t 0 at hSum
  rw [orderedTimeRegion_iff_chain, Fin.antitone_iff_succ_le]
  simp only [goldstoneGapOriginRegion, mem_setOf_eq, mem_univ_pi, mem_Ioi, mem_Ioc,
    goldstoneGapCoordinates]
  constructor
  · rintro ⟨hEarliest, hUpper, hChain⟩
    refine ⟨fun i => lt_of_le_of_ne (sub_nonneg.mpr (hChain i)) (Ne.symm (ht i)), hEarliest, ?_⟩
    linarith
  · rintro ⟨hChain, hEarliest, hUpper⟩
    refine ⟨hEarliest, ?_, fun i => sub_nonneg.mp (hChain i).le⟩
    linarith

/-- Changing from ordered times to internal gaps and integrating the earliest
time gives precisely the unused time in the integration window. -/
theorem goldstone_orderedSimplex_gap_integral {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {f : (Fin n → ℝ) → ℂ} (hf : Continuous f) :
    intervalIntegral.orderedSimplexIntegral (n + 1) β
        (fun t => f (goldstoneGapCoordinates t).1) =
      ∫ d in univ.pi (fun _ => Ioi (0 : ℝ)), max 0 (β - ∑ i, d i) • f d := by
  let region := goldstoneGapOriginRegion n β
  let F := region.indicator (fun p => f p.1)
  have hC : Continuous (fun t : Fin (n + 1) → ℝ => f (goldstoneGapCoordinates t).1) := by
    apply hf.comp
    unfold goldstoneGapCoordinates
    fun_prop
  have hF : Measurable F :=
    (hf.measurable.comp measurable_fst).indicator (goldstoneGapOriginRegion_measurable n β)
  have hp := gapCoordinates_measurePreserving n
  calc
    _ = ∫ t in goldstoneOrderedTimeRegion (n + 1) β, f (goldstoneGapCoordinates t).1 :=
      (goldstone_orderedSimplex_eq_product_integral hβ hC).symm
    _ = ∫ t, F (goldstoneGapCoordinates t) := by
      rw [← integral_indicator (goldstoneOrderedTimeRegion_measurable (n + 1) β)]
      apply integral_congr_ae
      filter_upwards [orderedTimeRegion_gapOrigin_ae (n := n) β] with t ht
      change (goldstoneOrderedTimeRegion (n + 1) β).indicator
          (fun s => f (goldstoneGapCoordinates s).1) t =
        (goldstoneGapOriginRegion n β).indicator (fun p => f p.1) (goldstoneGapCoordinates t)
      by_cases hTime : t ∈ goldstoneOrderedTimeRegion (n + 1) β
      · rw [indicator_of_mem hTime, indicator_of_mem (ht.mp hTime)]
      · rw [indicator_of_notMem hTime, indicator_of_notMem (fun h => hTime (ht.mpr h))]
    _ = ∫ p, F p ∂((volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ)) := by
      rw [← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ p in region, f p.1 := integral_indicator (goldstoneGapOriginRegion_measurable n β)
    _ = _ := goldstone_integral_gap_origin β hf

end

end Coelestis.Correlation

namespace Coelestis.Correlation

open Filter MeasureTheory Set Topology
open scoped BigOperators

noncomputable section

/-- Cyclic-cut propagation represented in ordered vertex times. -/
def goldstoneTimeCyclicWeight {n : ℕ} (energy : Fin (n + 1) → ℝ) (β : ℝ)
    (t : Fin (n + 1) → ℝ) : ℂ :=
  Complex.exp ((-(∑ cut, energy cut * goldstoneCyclicGap β t cut) : ℝ) : ℂ)

private theorem cyclicGap_at_internal {n : ℕ} (β : ℝ) (t : Fin (n + 1) → ℝ) (i : Fin n) :
    goldstoneCyclicGap β t i.castSucc = (goldstoneGapCoordinates t).1 i := by
  have hCast : i.castSucc.val < n + 1 := i.castSucc.isLt
  have hSucc : i.castSucc.val + 1 < n + 1 := i.succ.isLt
  simp only [goldstoneCyclicGap, goldstonePeriodicTail, dif_pos hCast, dif_pos hSucc]
  rfl

private theorem cyclicGap_at_last {n : ℕ} (β : ℝ) (t : Fin (n + 1) → ℝ) :
    goldstoneCyclicGap β t (Fin.last n) = β - ∑ i, (goldstoneGapCoordinates t).1 i := by
  have hSum := gapCoordinates_sum t
  have hLast : (Fin.last n).val < n + 1 := (Fin.last n).isLt
  have hWrap : ¬ (Fin.last n).val + 1 < n + 1 := by
    change ¬ n + 1 < n + 1
    exact lt_irrefl _
  simp only [goldstoneCyclicGap, goldstonePeriodicTail, dif_pos hLast, dif_neg hWrap]
  change t (Fin.last n) - (t 0 - β) = _
  change (∑ i, (goldstoneGapCoordinates t).1 i) + t (Fin.last n) = t 0 at hSum
  linarith

private theorem goldstoneTimeCyclicWeight_eq {n : ℕ} (energy : Fin (n + 1) → ℝ) (β : ℝ)
    (t : Fin (n + 1) → ℝ) :
    goldstoneTimeCyclicWeight energy β t =
      (goldstoneCyclicWeight energy β (goldstoneGapCoordinates t).1 : ℂ) := by
  unfold goldstoneTimeCyclicWeight goldstoneCyclicWeight
  rw [Complex.ofReal_exp, Fin.sum_univ_castSucc, cyclicGap_at_last]
  simp_rw [cyclicGap_at_internal]
  rw [add_comm]

/-- The direct zero-temperature limit of an ordered time propagator whose
nonnegative cyclic-cut energies can vanish on at most one cut. -/
theorem goldstone_ordered_cyclic_integral_tendsto {n : ℕ} (energy : Fin (n + 1) → ℝ)
    (hNonneg : ∀ cut, 0 ≤ energy cut)
    (hUnique : ∀ {i j}, energy i = 0 → energy j = 0 → i = j) :
    Tendsto (fun β : ℝ => (β : ℂ)⁻¹ *
      intervalIntegral.orderedSimplexIntegral (n + 1) β (goldstoneTimeCyclicWeight energy β)) atTop
      (𝓝 ((if energy (Fin.last n) = 0 then ∏ i : Fin n, (energy i.castSucc)⁻¹ else 0 : ℝ) : ℂ)) := by
  have hReal := goldstone_cyclic_gap_integral_tendsto energy hNonneg hUnique
  have hComplex := Complex.continuous_ofReal.continuousAt.tendsto.comp hReal
  refine hComplex.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hCont : Continuous (fun d : Fin n → ℝ => (goldstoneCyclicWeight energy β d : ℂ)) :=
    Complex.continuous_ofReal.comp (by unfold goldstoneCyclicWeight; fun_prop)
  have hInt : intervalIntegral.orderedSimplexIntegral (n + 1) β (goldstoneTimeCyclicWeight energy β) =
      ((∫ d, max 0 (β - ∑ i, d i) * goldstoneCyclicWeight energy β d
        ∂goldstonePositiveGapMeasure n : ℝ) : ℂ) := by
    calc
      _ = intervalIntegral.orderedSimplexIntegral (n + 1) β
          (fun t => (goldstoneCyclicWeight energy β (goldstoneGapCoordinates t).1 : ℂ)) :=
        intervalIntegral.orderedSimplexIntegral_congr (goldstoneTimeCyclicWeight_eq energy β)
      _ = _ := by
        rw [goldstone_orderedSimplex_gap_integral hβ.le hCont, ← gapPositiveMeasure_eq_restrict]
        simp only [Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal]
  symm
  change (β : ℂ)⁻¹ * intervalIntegral.orderedSimplexIntegral (n + 1) β
        (goldstoneTimeCyclicWeight energy β) =
    ((∫ d, max 0 (1 - (∑ i, d i) / β) * goldstoneCyclicWeight energy β d
        ∂goldstonePositiveGapMeasure n : ℝ) : ℂ)
  rw [hInt, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← integral_const_mul]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards with d
  have hScale : β⁻¹ * max 0 (β - ∑ i, d i) = max 0 (1 - (∑ i, d i) / β) := by
    by_cases hs : (∑ i, d i) ≤ β
    · have hFrac : (∑ i, d i) / β ≤ 1 := (div_le_one hβ).2 hs
      rw [max_eq_right (sub_nonneg.mpr hs), max_eq_right (sub_nonneg.mpr hFrac)]
      field_simp [hβ.ne'] <;> ring
    · have hs' : β ≤ ∑ i, d i := (lt_of_not_ge hs).le
      have hFrac : 1 ≤ (∑ i, d i) / β := (le_div_iff₀ hβ).mpr (by simpa using hs')
      simp [max_eq_left (sub_nonpos.mpr hs'), max_eq_left (sub_nonpos.mpr hFrac)]
  rw [← mul_assoc, hScale]

end

end Coelestis.Correlation


/-!
# CR-07 · Thermal ordered pairing as a product of time-gap propagators

The exact finite-temperature vacuum pairing separates into a vertex-time-independent
fermionic prefactor and an exponential determined by the sum of excitation energies
crossing each cyclic cut. No limit or diagram cancellation is used in this identity.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Combinatorics Filter Topology SecondQuantization SecondQuantization.Common SecondQuantization.Fermionic
open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {Label : Type*} {width : Label → ℕ}

/-- The exact thermal contraction product splits into a prefactor and cyclic gap
propagation. The left endpoint of a normalized pair is at a vertex of no greater
index than its right endpoint. -/
theorem goldstone_orderedVacuumPairing_factorizes
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ)
    (β : ℝ) {n : ℕ} (x : VertexDiagram.OrderedData (fun q => Fin (width q)) (n + 1))
    (t : Fin (n + 1) → ℝ) :
    let field := fun a : Lex (Σ i : Fin (n + 1), Fin (width (x.1 i))) => legs (x.1 a.1) a.2
    let shift := fun a => (field a).energyShift ε
    let wraps := fun a => decide (0 < shift a)
    orderedVacuumPairingEvaluation legs ε β x t =
      x.2.weight .fermion *
        (∏ pr ∈ x.2.pairs, (field pr.1).exchangeValue .fermion (field pr.2) /
          (1 + Complex.exp ((-|shift pr.1| * β : ℝ) : ℂ))) *
        Complex.exp ((-(∑ cut, goldstonePairingCutEnergy x.2 (fun a => a.1) wraps
          (fun a => |shift a|) cut * goldstoneCyclicGap β t cut) : ℝ) : ℂ) := by
  classical
  dsimp only
  let Leg := Lex (Σ i : Fin (n + 1), Fin (width (x.1 i)))
  let field := fun a : Leg => legs (x.1 a.1) a.2
  let shift := fun a => (field a).energyShift ε
  let wraps := fun a => decide (0 < shift a)
  let gap := goldstoneCyclicGap β t
  let crosses := fun (pr : Leg × Leg) cut => goldstoneArcCrosses pr.1.1 pr.2.1 cut (wraps pr.1)
  let arcLength := fun pr => ∑ cut, if crosses pr cut then gap cut else 0
  let scalar := fun pr : Leg × Leg => (field pr.1).exchangeValue .fermion (field pr.2) /
    (1 + Complex.exp ((-|shift pr.1| * β : ℝ) : ℂ))
  let lineExp := fun pr => Complex.exp ((-|shift pr.1| * arcLength pr : ℝ) : ℂ)
  let cutEnergy := goldstonePairingCutEnergy x.2 (fun a => a.1) wraps (fun a => |shift a|)
  have hLength (pr : Leg × Leg) (hp : pr ∈ x.2.pairs) :
      arcLength pr = if 0 < shift pr.1 then β - (t pr.1.1 - t pr.2.1) else t pr.1.1 - t pr.2.1 := by
    have hFirst : pr.1.1 ≤ pr.2.1 := by
      rcases Sigma.Lex.lt_def.mp (x.2.pairs_normalized hp) with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have h := goldstone_sum_crossed_gaps_eq_arc_length β t pr.1.1 pr.2.1 hFirst (wraps pr.1)
    simpa only [arcLength, crosses, gap, wraps, decide_eq_true_eq] using h
  have hProduct :
      (∏ pr ∈ x.2.pairs, lineExp pr) =
        Complex.exp ((-(∑ cut, cutEnergy cut * gap cut) : ℝ) : ℂ) := by
    have hExponent : (∑ pr ∈ x.2.pairs, -|shift pr.1| * arcLength pr) =
        -(∑ cut, cutEnergy cut * gap cut) := by
      calc
        _ = -(∑ pr ∈ x.2.pairs, ∑ cut,
            (if crosses pr cut then |shift pr.1| else 0) * gap cut) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun pr _ => ?_
          simp only [arcLength, neg_mul, Finset.mul_sum, Finset.sum_neg_distrib]
          apply congrArg (fun x : ℝ => -x)
          refine Finset.sum_congr rfl fun cut _ => ?_
          by_cases h : crosses pr cut <;> simp [h]
        _ = _ := by
          rw [Finset.sum_comm]
          simp only [cutEnergy, goldstonePairingCutEnergy, crosses, Finset.sum_mul]
    simp only [lineExp, ← Complex.exp_sum, ← Complex.ofReal_sum, hExponent]
  have hLines :
      (∏ pr ∈ x.2.pairs, grandCanonicalTimedFieldPairContraction ε β 0
            ⟨t pr.1.1, field pr.1⟩ ⟨t pr.2.1, field pr.2⟩) =
        (∏ pr ∈ x.2.pairs, scalar pr) * ∏ pr ∈ x.2.pairs, lineExp pr := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun pr hp => ?_
    rw [goldstone_thermal_pair_arc]
    dsimp only [scalar, lineExp, shift]
    rw [hLength pr hp]
    ring
  change x.2.weight .fermion *
    (∏ pr ∈ x.2.pairs, grandCanonicalTimedFieldPairContraction ε β 0
      ⟨t pr.1.1, field pr.1⟩ ⟨t pr.2.1, field pr.2⟩) =
      x.2.weight .fermion * (∏ pr ∈ x.2.pairs, scalar pr) *
        Complex.exp ((-(∑ cut, cutEnergy cut * gap cut) : ℝ) : ℂ)
  rw [hLines, hProduct, mul_assoc]

/-- The temperature dependence of each paired-line denominator disappears in
the zero-temperature limit. Positive line energies follow from the original free
occupation gap by toggling the corresponding mode. -/
theorem goldstone_ordered_pairing_prefactor_tendsto
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ)
    {c₀ : Occupation Mode} {Δ : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    {n : ℕ} (x : VertexDiagram.OrderedData (fun q => Fin (width q)) (n + 1)) :
    let field := fun a : Lex (Σ i : Fin (n + 1), Fin (width (x.1 i))) => legs (x.1 a.1) a.2
    let shift := fun a => (field a).energyShift ε
    Tendsto (fun β : ℝ => x.2.weight .fermion *
      ∏ pr ∈ x.2.pairs, (field pr.1).exchangeValue .fermion (field pr.2) /
        (1 + Complex.exp ((-|shift pr.1| * β : ℝ) : ℂ))) atTop
      (𝓝 (x.2.evaluation (x.2.weight .fermion)
        (fun a b => (field a).exchangeValue .fermion (field b)))) := by
  dsimp only
  let Leg := Lex (Σ i : Fin (n + 1), Fin (width (x.1 i)))
  let field := fun a : Leg => legs (x.1 a.1) a.2
  let shift := fun a => (field a).energyShift ε
  have hPos (a : Leg) : 0 < |shift a| := by
    refine hΔ.trans_le ?_
    cases h : field a with
    | annihilation i =>
      simpa only [shift, h, FieldLabel.energyShift, abs_neg] using
        (goldstone_fermi_configuration_of_gap ε hΔ hGap i).2
    | creation i =>
      simpa only [shift, h, FieldLabel.energyShift] using
        (goldstone_fermi_configuration_of_gap ε hΔ hGap i).2
  have hExp (a : Leg) :
      Tendsto (fun β : ℝ => Complex.exp ((-|shift a| * β : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun β : ℝ => Real.exp (-|shift a| * β)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul, id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop (hPos a) (tendsto_id : Tendsto id atTop atTop))
    simpa only [Function.comp_def, Complex.ofReal_exp, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  unfold PairingOn.evaluation
  refine (tendsto_finsetProd _ fun pr _ => ?_).const_mul _
  have hDen : Tendsto (fun β : ℝ => 1 + Complex.exp ((-|shift pr.1| * β : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa using (hExp pr.1).const_add 1
  change Tendsto (fun β : ℝ => (field pr.1).exchangeValue .fermion (field pr.2) /
    (1 + Complex.exp ((-|shift pr.1| * β : ℝ) : ℂ))) atTop
      (𝓝 ((field pr.1).exchangeValue .fermion (field pr.2)))
  have hNum : Tendsto (fun _ : ℝ => (field pr.1).exchangeValue .fermion (field pr.2)) atTop
      (𝓝 ((field pr.1).exchangeValue .fermion (field pr.2))) := tendsto_const_nhds
  have hDiv := hNum.div hDen (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [div_one] at hDiv
  exact hDiv.congr fun _ => rfl

/-- Ordering a connected labelled diagram preserves connectivity in the graph
whose adjacency records the paired legs. -/
theorem goldstone_ordered_pairing_preconnected
    {N : ℕ} {S : Finset (Fin N)} {Label : Type*} {width : Label → ℕ}
    (d : VertexDiagram (fun q => Fin (width q)) S) (hConn : d.IsConnected)
    {k : ℕ} (order : Fin k ≃ ↥S) :
    ((VertexDiagram.orderedDataEquiv order d).2.vertexGraph (fun leg => leg.1)).Preconnected := by
  let e := VertexDiagram.orderedLegEquiv (Leg := fun q => Fin (width q)) d.vertexLabel order
  let iso := d.pairing.vertexGraphTransportIso e.symm Sigma.fst (fun leg => leg.1)
    order.symm (by intro leg; rfl)
  exact hConn.1.map iso.toHom iso.surjective

end

end Coelestis.Correlation

namespace Coelestis.Correlation

open Combinatorics
open scoped BigOperators

/-- The last cut is traversed exactly by wrapping lines. -/
private theorem goldstoneArcCrosses_last {n : ℕ} (a b : Fin (n + 1)) (wraps : Bool) :
    goldstoneArcCrosses a b (Fin.last n) wraps ↔ wraps = true := by
  cases wraps <;> simp [goldstoneArcCrosses, Fin.le_last]

/-- The excitation energy at each cut is nonnegative. -/
theorem goldstone_pairing_cut_energy_nonneg {Leg : Type*} [Fintype Leg] [LinearOrder Leg] {n : ℕ}
    (pairing : PairingOn Leg) (vertex : Leg → Fin n) (wraps : Leg → Bool) (shift : Leg → ℝ)
    (i : Fin n) : 0 ≤ goldstonePairingCutEnergy pairing vertex wraps (fun l => |shift l|) i := by
  classical
  unfold goldstonePairingCutEnergy
  refine Finset.sum_nonneg fun pr _ => ?_
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- The wrap cut has zero energy exactly when every normalized contraction has
nonpositive left-field shift. With strictly positive line energies, this is the
ground-state admissibility test for the ordered Wick pairing. -/
theorem goldstone_wrap_cut_zero_iff {Leg : Type*} [Fintype Leg] [LinearOrder Leg] {n : ℕ}
    (pairing : PairingOn Leg) (vertex : Leg → Fin (n + 1)) (shift : Leg → ℝ)
    (hPos : ∀ l, 0 < |shift l|) :
    goldstonePairingCutEnergy pairing vertex (fun l => decide (0 < shift l))
        (fun l => |shift l|) (Fin.last n) = 0 ↔
      ∀ pr ∈ pairing.pairs, shift pr.1 ≤ 0 := by
  classical
  unfold goldstonePairingCutEnergy
  simp only [goldstoneArcCrosses_last, decide_eq_true_eq]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun pr _ => ?_)]
  · constructor
    · intro h pr hp
      by_contra hn
      have hp' : 0 < shift pr.1 := lt_of_not_ge hn
      have hTerm := h pr hp
      rw [ite_eq_left hp'] at hTerm
      exact (ne_of_gt (hPos pr.1)) hTerm
    · intro h pr hp
      exact ite_eq_right (not_lt_of_ge (h pr hp))
  · split_ifs
    · exact abs_nonneg _
    · exact le_rfl


end Coelestis.Correlation

namespace Coelestis.Correlation

open Combinatorics Filter SecondQuantization SecondQuantization.Common
open SecondQuantization.Fermionic Topology
open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {Label : Type*} {width : Label → ℕ}

/-- Each connected ordered thermal vacuum pairing has precisely its direct
zero-temperature Goldstone amplitude as its rescaled limiting value. -/
theorem goldstone_orderedVacuumPairing_tendsto_amplitude
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    {c₀ : Occupation Mode} {Δ : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    {n : ℕ} (x : VertexDiagram.OrderedData (fun q => Fin (width q)) (n + 1))
    (hConn : (x.2.vertexGraph (fun a => a.1)).Preconnected) :
    Tendsto (fun β : ℝ => (-(β : ℂ)⁻¹) * (-1 : ℂ) ^ (n + 1) *
      (∏ i, g (x.1 i)) * intervalIntegral.orderedSimplexIntegral (n + 1) β
        (orderedVacuumPairingEvaluation legs ε β x)) atTop
      (𝓝 (goldstoneOrderedVacuumAmplitude legs ε g x)) := by
  classical
  let Leg := Lex (Σ i : Fin (n + 1), Fin (width (x.1 i)))
  let field := fun a : Leg => legs (x.1 a.1) a.2
  let shift := fun a => (field a).energyShift ε
  let wraps := fun a => decide (0 < shift a)
  let W := goldstonePairingCutEnergy x.2 (fun a => a.1) wraps (fun a => |shift a|)
  let vertexWeight := ∏ i, g (x.1 i)
  let prefactor := fun β : ℝ => x.2.weight .fermion *
    ∏ pr ∈ x.2.pairs, (field pr.1).exchangeValue .fermion (field pr.2) /
      (1 + Complex.exp ((-|shift pr.1| * β : ℝ) : ℂ))
  let vacuumFactor := x.2.evaluation (x.2.weight .fermion)
    (fun a b => (field a).exchangeValue .fermion (field b))
  let denominators : ℂ := ((if W (Fin.last n) = 0 then
    ∏ i : Fin n, (W i.castSucc)⁻¹ else 0 : ℝ) : ℂ)
  have hPos (a : Leg) : 0 < |shift a| := by
    refine hΔ.trans_le ?_
    cases h : field a with
    | annihilation i =>
      simpa only [shift, h, FieldLabel.energyShift, abs_neg] using
        (goldstone_fermi_configuration_of_gap ε hΔ hGap i).2
    | creation i =>
      simpa only [shift, h, FieldLabel.energyShift] using
        (goldstone_fermi_configuration_of_gap ε hΔ hGap i).2
  have hZeroWrap : W (Fin.last n) = 0 ↔ ∀ pr ∈ x.2.pairs, shift pr.1 ≤ 0 :=
    goldstone_wrap_cut_zero_iff x.2 (fun a => a.1) shift hPos
  have hIntegral (β : ℝ) :
      intervalIntegral.orderedSimplexIntegral (n + 1) β
          (orderedVacuumPairingEvaluation legs ε β x) =
        prefactor β * intervalIntegral.orderedSimplexIntegral (n + 1) β
          (goldstoneTimeCyclicWeight W β) := by
    rw [← intervalIntegral.orderedSimplexIntegral_smul]
    apply intervalIntegral.orderedSimplexIntegral_congr
    intro time
    exact goldstone_orderedVacuumPairing_factorizes legs ε β x time
  have hValue : ((-1 : ℂ) ^ n * vertexWeight) * (vacuumFactor * denominators) =
      goldstoneOrderedVacuumAmplitude legs ε g x := by
    unfold denominators
    change _ = if ∀ pr ∈ x.2.pairs, shift pr.1 ≤ 0 then
      vertexWeight * vacuumFactor *
        ∏ i : Fin n, ((-(goldstonePairingCutEnergy x.2 (fun a => a.1) (fun _ => false)
          (fun a => |shift a|) i.castSucc) : ℝ) : ℂ)⁻¹ else 0
    by_cases hW : W (Fin.last n) = 0
    · have hadm := hZeroWrap.mp hW
      have hNonwrap (i : Fin n) : W i.castSucc =
          goldstonePairingCutEnergy x.2 (fun a => a.1) (fun _ => false) (fun a => |shift a|)
            i.castSucc := by
        unfold W goldstonePairingCutEnergy
        refine Finset.sum_congr rfl fun pr hp => ?_
        have hFalse : wraps pr.1 = false := by simp [wraps, not_lt_of_ge (hadm pr hp)]
        rw [hFalse]
      have hNegDenom :
          (∏ i : Fin n, ((-(W i.castSucc) : ℝ) : ℂ)⁻¹) =
            (-1 : ℂ) ^ n * ((∏ i : Fin n, (W i.castSucc)⁻¹ : ℝ) : ℂ) := by
        calc
          _ = ∏ i : Fin n, (-1 : ℂ) * (((W i.castSucc)⁻¹ : ℝ) : ℂ) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Complex.ofReal_neg, inv_neg, neg_one_mul, Complex.ofReal_inv]
          _ = _ := by
            rw [Finset.prod_mul_distrib]
            simp [Complex.ofReal_prod]
      rw [ite_eq_left hW, ite_eq_left hadm]
      simp_rw [← hNonwrap]
      rw [hNegDenom]
      ring
    · have hNot := fun hadm => hW (hZeroWrap.mpr hadm)
      simp only [ite_eq_right hW, ite_eq_right hNot, Complex.ofReal_zero, mul_zero]
  have hPref : Tendsto prefactor atTop (𝓝 vacuumFactor) :=
    goldstone_ordered_pairing_prefactor_tendsto legs ε hΔ hGap x
  have hProp : Tendsto (fun β : ℝ => (β : ℂ)⁻¹ *
      intervalIntegral.orderedSimplexIntegral (n + 1) β (goldstoneTimeCyclicWeight W β)) atTop
        (𝓝 denominators) :=
    goldstone_ordered_cyclic_integral_tendsto W
      (goldstone_pairing_cut_energy_nonneg x.2 (fun a => a.1) wraps shift)
      (fun hi hj => goldstone_zero_energy_pairing_cuts_eq x.2 (fun a => a.1) wraps _
        hPos hConn hi hj)
  have hLimit := (hPref.mul hProp).const_mul ((-1 : ℂ) ^ n * vertexWeight)
  rw [hValue] at hLimit
  refine hLimit.congr fun β => ?_
  rw [hIntegral β, pow_succ]
  change _ = -(β : ℂ)⁻¹ * ((-1 : ℂ) ^ n * -1) * vertexWeight * _
  ring

end

end Coelestis.Correlation

namespace Coelestis.Correlation

open Combinatorics Filter SecondQuantization SecondQuantization.Common
open SecondQuantization.Fermionic Topology
open scoped BigOperators

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]
variable {Label : Type*} [Fintype Label] {width : Label → ℕ}

private theorem scaled_wickDiagramAmplitude_eq_order_sum {N : ℕ} {S : Finset (Fin N)}
    (d : VertexDiagram (fun q => Fin (width q)) S)
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    (β : ℝ) {k : ℕ} (hCard : S.card = k) :
    (-(β : ℂ)⁻¹) * wickDiagramAmplitude legs ε β g d =
      ∑ order : Fin k ≃ ↥S,
        (-(β : ℂ)⁻¹) * (-1 : ℂ) ^ k *
          (∏ i, g ((VertexDiagram.orderedDataEquiv order d).1 i)) *
          intervalIntegral.orderedSimplexIntegral k β
            (orderedVacuumPairingEvaluation legs ε β (VertexDiagram.orderedDataEquiv order d)) := by
  subst k
  unfold wickDiagramAmplitude vertexDysonAmplitude
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun order _ => ?_
  have hInt :
      intervalIntegral.orderedSimplexIntegral S.card β
          (fun τ => orderedVertexPairingEvaluation .fermion
              (fun q l s => (⟨s, legs q l⟩ : TimedField Mode))
              (grandCanonicalTimedFieldPairContraction ε β 0) d order τ *
            sequenceTimeFactor (fun _ _ => 1) (fun i => d.vertexLabel (order i)) τ) =
        intervalIntegral.orderedSimplexIntegral S.card β
          (orderedVacuumPairingEvaluation legs ε β (VertexDiagram.orderedDataEquiv order d)) := by
    apply intervalIntegral.orderedSimplexIntegral_congr
    intro τ
    simp only [sequenceTimeFactor, Finset.prod_const_one, mul_one]
    rfl
  rw [hInt, d.vertexWeight_eq_prod_vertexLabel_order g order]
  have hWeight : (∏ i, g ((VertexDiagram.orderedDataEquiv order d).1 i)) =
      ∏ i, g (d.vertexLabel (order i)) := rfl
  rw [hWeight]
  ring

/-- At each positive order, the rescaled connected thermal diagram sum tends
to the direct Goldstone vacuum coefficient with its ordered energy denominators. -/
theorem goldstone_gap_connected_coeff_tendsto_ordered_vacuum
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    {c₀ : Occupation Mode} {Δ : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    (n : ℕ) :
    Tendsto (fun β : ℝ => (-(β : ℂ)⁻¹) * ((n + 1).factorial : ℂ)⁻¹ *
      ∑ d : {d : VertexDiagram (fun q => Fin (width q))
          (Finset.univ : Finset (Fin (n + 1))) // d.IsConnected},
        wickDiagramAmplitude legs ε β g d.1) atTop
      (𝓝 (goldstoneOrderedVacuumCoefficient legs ε g n)) := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ
  let Diagram := {d : VertexDiagram (fun q => Fin (width q)) S // d.IsConnected}
  have hCard : S.card = n + 1 := by simp [S]
  have hDiagram (d : Diagram) :
      Tendsto (fun β : ℝ => (-(β : ℂ)⁻¹) * wickDiagramAmplitude legs ε β g d.1) atTop
        (𝓝 (∑ order : Fin (n + 1) ≃ ↥S,
          goldstoneOrderedVacuumAmplitude legs ε g (VertexDiagram.orderedDataEquiv order d.1))) := by
    have hOrder := tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1) ≃ ↥S))
      (fun order _ => goldstone_orderedVacuumPairing_tendsto_amplitude legs ε g hΔ hGap
        (VertexDiagram.orderedDataEquiv order d.1)
        (goldstone_ordered_pairing_preconnected d.1 d.2 order))
    refine hOrder.congr fun β => ?_
    exact (scaled_wickDiagramAmplitude_eq_order_sum d.1 legs ε g β hCard).symm
  have hAll := (tendsto_finsetSum (Finset.univ : Finset Diagram)
    (fun d _ => hDiagram d)).const_mul (((n + 1).factorial : ℂ)⁻¹)
  refine hAll.congr fun β => ?_
  change (((n + 1).factorial : ℂ)⁻¹) *
      (∑ d : Diagram, (-(β : ℂ)⁻¹) * wickDiagramAmplitude legs ε β g d.1) =
    (-(β : ℂ)⁻¹) * ((n + 1).factorial : ℂ)⁻¹ *
      ∑ d : Diagram, wickDiagramAmplitude legs ε β g d.1
  rw [← Finset.mul_sum]
  ring

/-- On the explicit gap-controlled disk, the directly evaluated Goldstone
vacuum series sums to the interacting ground-energy shift for Hermitian
interactions and real coupling. -/
theorem goldstone_gap_ordered_vacuum_hasSum
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → FieldLabel Mode) (ε : Mode → ℝ) (g : Label → ℂ)
    {c₀ : Occupation Mode} {Δ v r : ℝ} (hΔ : 0 < Δ)
    (hGap : ∀ c, c ≠ c₀ → fermionEnergy ε c₀ + Δ ≤ fermionEnergy ε c)
    (hV : ∀ m, ∑ n, ‖matrixCoeff
      (fieldInteractionOn Finset.univ create annihilate legs g) m n‖ ≤ v)
    (hr : 0 < r) (hrv : r * v ≤ Δ / 8) :
    let V := fieldInteractionOn Finset.univ create annihilate legs g
    ∃ G : ℂ → ℂ,
      (∀ z ∈ Metric.ball (0 : ℂ) r,
        HasSum (fun n => goldstoneOrderedVacuumCoefficient legs ε g n * z ^ (n + 1)) (G z)) ∧
      ∀ _hHerm : ∀ m n, matrixCoeff V m n = star (matrixCoeff V n m),
        ∀ lam : ℝ, (lam : ℂ) ∈ Metric.ball (0 : ℂ) r → ∀ E E₀ : ℝ,
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε) V lam) E →
          IsGroundEnergy (continuousInteractingHamiltonian (fermionEnergy ε) V 0) E₀ →
          G lam = ((E - E₀ : ℝ) : ℂ) := by
  dsimp only
  obtain ⟨a, G, _, hCoeff, hSum, _, _, hGround⟩ :=
    goldstone_gap_connected_series heven legs ε g hΔ hGap hV hr hrv
  have ha (n : ℕ) : a n = goldstoneOrderedVacuumCoefficient legs ε g n :=
    tendsto_nhds_unique (hCoeff n)
      (goldstone_gap_connected_coeff_tendsto_ordered_vacuum heven legs ε g hΔ hGap n)
  exact ⟨G, fun z hz => by simpa only [ha] using hSum z hz, hGround⟩

end

end Coelestis.Correlation
