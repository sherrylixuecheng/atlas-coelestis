import Mathlib
import Coelestis.QuantumInformation.TypicalSpectrum
import Coelestis.QuantumInformation.SchumacherSubspaceCoding
import Coelestis.QuantumInformation.SchumacherStrongConverse

/-!
# QI-29 · Achievable rates above spectral entropy

Use the product eigenbasis on the support. Rates and entropy are in nats.
For every target amplitude below one, all sufficiently long blocks admit
a retained basis of the requested size. Splitting off its complement gives
the explicit trace-preserving replacement channel of SchumacherSubspaceCoding.
At any rate above the entropy the retained mass tends to one, and the
entanglement fidelity is at least the square of that mass.
-/

set_option autoImplicit false
open Set Filter Topology
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix
namespace Coelestis.QuantumInformation

/-- The retained dimension and mass come from the same spectral cutoff. -/
theorem schumacher_achievable_rate {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal) (R : ℝ) (hr : iidSpectralEntropy p < R)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (Fin n → ι), s.Nonempty ∧
      (s.card : ℝ) ≤ Real.exp (n * R) ∧ a < ∑ x ∈ s, ∏ j, (p (x j)).toReal := by
  classical
  let H := iidSpectralEntropy p
  let cutoffRate := (H + R) / 2
  let ε := cutoffRate - H
  let v := variance (iidSpectralInfo p) p.toMeasure
  have hε : 0 < ε := by dsimp [ε, cutoffRate, H]; linarith
  have hRate : cutoffRate ≤ R := by dsimp [cutoffRate, H]; linarith
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hBadTendsto : Tendsto (fun n : ℕ => v / ((n : ℝ) * ε ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hN.atTop_mul_const (sq_pos_of_pos hε))
  have hRoom : ∀ᶠ n : ℕ in atTop, v / ((n : ℝ) * ε ^ 2) < 1 - a :=
    hBadTendsto.eventually (gt_mem_nhds (sub_pos.mpr ha1))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hRoom] with n hn hsmall
  let w (x : Fin n → ι) := ∏ j, (p (x j)).toReal
  let threshold := Real.exp (-(n : ℝ) * cutoffRate)
  let s := Finset.univ.filter (fun x : Fin n → ι => threshold ≤ w x)
  have hw (x : Fin n → ι) : 0 < w x := Finset.prod_pos (fun j _ => hp (x j))
  have hTotal : ∑ x, w x = 1 := by
    simpa only [w, Finset.coe_univ, Measure.real, measure_univ, ENNReal.toReal_one] using
      schumacher_weight_sum p (n := n) Finset.univ
  have hAtypical (x : Fin n → ι) (hx : x ∈ sᶜ) :
      (n : ℝ) * ε ≤ |-Real.log (w x) - n * H| := by
    have hBelow : w x < threshold := by
      apply lt_of_not_ge
      intro h
      exact Finset.mem_compl.mp hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    have hLog : Real.log (w x) < -(n : ℝ) * cutoffRate :=
      (Real.log_lt_iff_lt_exp (hw x)).2 hBelow
    have hGap : (n : ℝ) * ε ≤ -Real.log (w x) - n * H := by
      dsimp only [ε]
      linarith only [hLog]
    exact hGap.trans (le_abs_self _)
  have hComplement : ∑ x ∈ sᶜ, w x < 1 - a :=
    (schumacher_bad_weight p hp hn ε hε sᶜ hAtypical).trans_lt hsmall
  have hMass : a < ∑ x ∈ s, w x := by
    have hPartition := Finset.sum_add_sum_compl s w
    rw [hTotal] at hPartition
    linarith only [hComplement, hPartition]
  have hCard : (s.card : ℝ) ≤ Real.exp ((n : ℝ) * cutoffRate) := by
    have hEach (x : Fin n → ι) (hx : x ∈ s) : threshold ≤ w x := (Finset.mem_filter.mp hx).2
    have h := typical_spectrum_card_le w (fun x => (hw x).le) hTotal s
      (Real.exp_pos (-(n : ℝ) * cutoffRate)) hEach
    simpa only [threshold, neg_mul, Real.exp_neg, one_div, inv_inv] using h
  refine ⟨s, ?_, hCard.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg n))), hMass⟩
  by_contra hs
  rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty] at hMass
  exact ha.not_gt hMass

/-- On the retained/discarded spectral splitting the actual Kraus fidelity
exceeds the squared target, including the discarded branches. -/
theorem schumacher_achievable_fidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (s : Finset ι) (k₀ : ↥s) (a : ℝ) (ha : 0 ≤ a)
    (hm : a < ∑ x ∈ s, w x) :
    let ρ := Matrix.diagonal (Sum.elim (fun k : ↥s => (w k.val : ℂ))
      (fun j : ↥(sᶜ : Finset ι) => (w j.val : ℂ)))
    a ^ 2 < ‖Matrix.trace (ρ * ((schumacherKeep (κ := ↥s) (η := ↥(sᶜ : Finset ι)))ᴴ *
      schumacherKeep))‖ ^ 2 + ∑ j : ↥(sᶜ : Finset ι),
        ‖Matrix.trace (ρ * (schumacherKeepᴴ * schumacherDrop k₀ j))‖ ^ 2 := by
  intro ρ
  let mass := ∑ x ∈ s, w x
  have hKeep :
      Matrix.trace (ρ * ((schumacherKeep (κ := ↥s) (η := ↥(sᶜ : Finset ι)))ᴴ *
        schumacherKeep)) = (mass : ℂ) := by
    rw [schumacher_keep_projection]
    dsimp only [ρ, schumacherProjection]
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
      mass, Complex.ofReal_sum]
    exact Finset.sum_coe_sort s (fun x => (w x : ℂ))
  have hDiscard (j : ↥(sᶜ : Finset ι)) :
      Matrix.trace (ρ * (schumacherKeepᴴ * schumacherDrop k₀ j)) = 0 := by
    let T : Matrix (↥s ⊕ ↥(sᶜ : Finset ι)) (↥s ⊕ ↥(sᶜ : Finset ι)) ℂ :=
      schumacherKeepᴴ * schumacherDrop k₀ j
    change Matrix.trace (ρ * T) = 0
    rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    change (ρ * T) i i = 0
    dsimp only [ρ]
    rw [Matrix.diagonal_mul]
    have hOff : T i i = 0 := by
      change (∑ k : ↥s, star (schumacherKeep k i) * schumacherDrop k₀ j k i) = 0
      cases i <;> simp [schumacherKeep, schumacherDrop]
    rw [hOff, mul_zero]
  have hMassNonneg : 0 ≤ mass := ha.trans hm.le
  simp only [hKeep, hDiscard, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, add_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hMassNonneg]
  exact pow_lt_pow_left₀ hm ha (by decide : (2 : ℕ) ≠ 0)

end Coelestis.QuantumInformation
