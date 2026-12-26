import Coelestis.NuclearPhysics.ExponentialDecayUniqueness
import Delphi.PassiveRCNetwork

/-!
# Mean relaxation of passive RC networks with unequal cells (EL-39)

Theory. Coupled leaky cells `C_i V_i' = -g_i (V_i - E) + Σ_j G_ij (V_j - V_i)`. For identical
cells and symmetric coupling the arithmetic mean relaxes at the single rate `g/C`
(`Delphi.PassiveRC.PassiveRCNetwork.meanVoltage_decay`).

Main results.
* `weighted_mean_relaxation`: for unequal cells with one common ratio `g_i = κ C_i` and symmetric
  coupling, the capacitance-weighted deviation `Σ C_i (V_i - E)` relaxes exactly at rate `κ`,
  whatever the topology.
* `uncoupled_weight_rate_necessary`: conversely, if a weighted deviation relaxes at rate `κ` for
  every state of uncoupled cells, every cell with nonzero weight has `g_i = κ C_i`.
* `unequal_capacitance_mean_not_exponential`: two uncoupled cells with equal leak and capacitances
  `1` and `2`; the arithmetic mean starts at `0` and is later nonzero, so it obeys no relation
  `mean(t) = mean(0) f(t)`.
* `asymmetric_coupling_mean_not_exponential`: with identical cells but one-way coupling the same
  happens, so `hSymm` in `meanVoltage_decay` is needed.

Proof sketch. Symmetric coupling currents sum to zero. Evaluate on unit displacements. Explicit
solutions `exp (-t)`, `-exp (-t/2)` and `exp (-t) - 2 exp (-2t)`, `exp (-t)`.

Not covered: voltage-dependent leaks, unequal rest potentials, cable limits.

Catalogue id: EL-39. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

/-- Drift of a passive network with cell-dependent capacitance and leak and common rest
potential. -/
noncomputable def unequalCellDrift {n : ℕ} (C g : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (E : ℝ)
    (V : Fin n → ℝ) (i : Fin n) : ℝ :=
  (-(g i * (V i - E)) + ∑ j, G i j * (V j - V i)) / C i

private lemma symmetric_currents_cancel {n : ℕ} (G : Fin n → Fin n → ℝ)
    (hSymm : ∀ i j, G i j = G j i) (V : Fin n → ℝ) :
    ∑ i, ∑ j, G i j * (V j - V i) = 0 := by
  have hSwap : ∑ i, ∑ j, G i j * (V j - V i) = ∑ i, ∑ j, -(G i j * (V j - V i)) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hSymm j i]
    ring
  simp only [sum_neg_distrib] at hSwap
  linarith

/-- **Capacitance-weighted relaxation.** -/
theorem weighted_mean_relaxation {n : ℕ} (C g : Fin n → ℝ) (G : Fin n → Fin n → ℝ) (E κ : ℝ)
    (hC : ∀ i, C i ≠ 0) (hRatio : ∀ i, g i = κ * C i) (hSymm : ∀ i j, G i j = G j i)
    (V : ℝ → Fin n → ℝ)
    (hODE : ∀ t i, HasDerivAt (fun s => V s i) (unequalCellDrift C g G E (V t) i) t) (t : ℝ) :
    ∑ i, C i * (V t i - E) = (∑ i, C i * (V 0 i - E)) * Real.exp (-κ * t) := by
  have hSum (s : ℝ) : HasDerivAt (fun r => ∑ i, C i * (V r i - E))
      (-κ * ∑ i, C i * (V s i - E)) s := by
    have h := HasDerivAt.fun_sum (u := univ) fun i _ =>
      ((hODE s i).sub_const E).const_mul (C i)
    refine h.congr_deriv ?_
    have hTerm (i : Fin n) : C i * unequalCellDrift C g G E (V s) i =
        -κ * (C i * (V s i - E)) + ∑ j, G i j * (V s j - V s i) := by
      unfold unequalCellDrift
      rw [mul_div_cancel₀ _ (hC i), hRatio i]
      ring
    simp_rw [hTerm]
    rw [sum_add_distrib, symmetric_currents_cancel G hSymm, add_zero, ← mul_sum]
  exact Coelestis.NuclearPhysics.exponential_decay_eq κ
    (fun r => ∑ i, C i * (V r i - E)) hSum t

/-- **Necessity of a common rate.** Without coupling, relaxation of a weighted deviation at rate
`κ` from every state forces `g_i = κ C_i` wherever the weight is nonzero. -/
theorem uncoupled_weight_rate_necessary {n : ℕ} (C g w : Fin n → ℝ) (E κ : ℝ)
    (hC : ∀ i, C i ≠ 0)
    (hRelax : ∀ V : Fin n → ℝ, ∑ i, w i * unequalCellDrift C g (fun _ _ => 0) E V i =
      -κ * ∑ i, w i * (V i - E)) (i : Fin n) (hw : w i ≠ 0) : g i = κ * C i := by
  have h := hRelax fun j => E + (Pi.single i (1 : ℝ) : Fin n → ℝ) j
  have hDrift (j : Fin n) : w j * unequalCellDrift C g (fun _ _ => 0) E
      (fun l => E + (Pi.single i (1 : ℝ) : Fin n → ℝ) l) j =
      w j * (-(g j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j) / C j) := by
    simp [unequalCellDrift]
  have hLeft : ∑ j, w j * unequalCellDrift C g (fun _ _ => 0) E
      (fun l => E + (Pi.single i (1 : ℝ) : Fin n → ℝ) l) j = w i * (-(g i) / C i) := by
    simp_rw [hDrift]
    rw [sum_eq_single i]
    · rw [Pi.single_eq_same, mul_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj]
      simp
    · intro hNot
      exact absurd (mem_univ i) hNot
  have hRight : ∑ j, w j * (E + (Pi.single i (1 : ℝ) : Fin n → ℝ) j - E) = w i := by
    rw [sum_eq_single i]
    · rw [Pi.single_eq_same]
      ring
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj]
      ring
    · intro hNot
      exact absurd (mem_univ i) hNot
  rw [hLeft, hRight] at h
  have hRate : -(g i) / C i = -κ := by
    apply mul_left_cancel₀ hw
    linarith
  rw [div_eq_iff (hC i)] at hRate
  linarith

private lemma exp_scaled_hasDerivAt (a c t : ℝ) :
    HasDerivAt (fun s : ℝ => c * Real.exp (-(a * s))) (-(a * (c * Real.exp (-(a * t))))) t :=
  ((((hasDerivAt_id' t).const_mul a).fun_neg).exp.const_mul c).congr_deriv (by ring)

/-- **Unequal capacitances.** The arithmetic mean of two uncoupled cells can start at the rest
value and leave it. -/
theorem unequal_capacitance_mean_not_exponential :
    ∃ V : ℝ → Fin 2 → ℝ,
      (∀ t i, HasDerivAt (fun s => V s i)
        (unequalCellDrift ![1, 2] ![1, 1] (fun _ _ => 0) 0 (V t) i) t) ∧
      Delphi.PassiveRC.meanVoltage (V 0) = 0 ∧ Delphi.PassiveRC.meanVoltage (V 1) ≠ 0 := by
  let V : ℝ → Fin 2 → ℝ := fun t =>
    ![1 * Real.exp (-(1 * t)), -1 * Real.exp (-(1 / 2 * t))]
  refine ⟨V, ?_, ?_, ?_⟩
  · intro t i
    fin_cases i
    · change HasDerivAt (fun s : ℝ => 1 * Real.exp (-(1 * s))) _ t
      refine (exp_scaled_hasDerivAt 1 1 t).congr_deriv ?_
      change _ = (-(1 * (1 * Real.exp (-(1 * t)) - 0)) + ∑ j, (0 : ℝ) * (V t j - V t 0)) / 1
      rw [Fin.sum_univ_two]
      ring
    · change HasDerivAt (fun s : ℝ => -1 * Real.exp (-(1 / 2 * s))) _ t
      refine (exp_scaled_hasDerivAt (1 / 2) (-1) t).congr_deriv ?_
      change _ = (-(1 * (-1 * Real.exp (-(1 / 2 * t)) - 0)) +
        ∑ j, (0 : ℝ) * (V t j - V t 1)) / 2
      rw [Fin.sum_univ_two]
      ring
  · unfold Delphi.PassiveRC.meanVoltage
    rw [Fin.sum_univ_two]
    change (1 * Real.exp (-(1 * 0)) + -1 * Real.exp (-(1 / 2 * 0))) / ((2 : ℕ) : ℝ) = 0
    simp only [mul_zero, neg_zero, Real.exp_zero]
    norm_num
  · have hLt : Real.exp (-(1 * 1)) < Real.exp (-(1 / 2 * 1)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    unfold Delphi.PassiveRC.meanVoltage
    rw [Fin.sum_univ_two]
    change (1 * Real.exp (-(1 * 1)) + -1 * Real.exp (-(1 / 2 * 1))) / ((2 : ℕ) : ℝ) ≠ 0
    apply div_ne_zero
    · intro hZero
      linarith
    · norm_num

/-- **One-way coupling.** For identical cells with `G 0 1 = 1`, `G 1 0 = 0` the arithmetic mean can
start at the rest value and leave it, so symmetry of the coupling is needed in
`meanVoltage_decay`. -/
theorem asymmetric_coupling_mean_not_exponential :
    ∃ (N : Delphi.PassiveRC.PassiveRCNetwork 2) (V : ℝ → Fin 2 → ℝ),
      (∀ t i, HasDerivAt (fun s => V s i) (N.networkDrift (V t) i) t) ∧
      Delphi.PassiveRC.meanVoltage (V 0) - N.cell.E_leak = 0 ∧
      Delphi.PassiveRC.meanVoltage (V 1) - N.cell.E_leak ≠ 0 := by
  let N : Delphi.PassiveRC.PassiveRCNetwork 2 :=
    { cell := ⟨1, 1, 0, one_pos, one_pos⟩
      G := ![![0, 1], ![0, 0]]
      hG := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp }
  let V : ℝ → Fin 2 → ℝ := fun t =>
    ![1 * Real.exp (-(1 * t)) + -2 * Real.exp (-(2 * t)), 1 * Real.exp (-(1 * t))]
  refine ⟨N, V, ?_, ?_, ?_⟩
  · intro t i
    fin_cases i
    · change HasDerivAt
        (fun s : ℝ => 1 * Real.exp (-(1 * s)) + -2 * Real.exp (-(2 * s))) _ t
      refine ((exp_scaled_hasDerivAt 1 1 t).fun_add
        (exp_scaled_hasDerivAt 2 (-2) t)).congr_deriv ?_
      have hGap : N.gapCurrent (V t) 0 =
          0 * (V t 0 - V t 0) + 1 * (V t 1 - V t 0) := by
        unfold Delphi.PassiveRC.PassiveRCNetwork.gapCurrent
        rw [Fin.sum_univ_two]
        rfl
      change _ = (-(1 * (V t 0 - 0)) + N.gapCurrent (V t) 0) / 1
      rw [hGap]
      change _ = (-(1 * ((1 * Real.exp (-(1 * t)) + -2 * Real.exp (-(2 * t))) - 0)) +
        (0 * (V t 0 - V t 0) + 1 * (1 * Real.exp (-(1 * t)) -
          (1 * Real.exp (-(1 * t)) + -2 * Real.exp (-(2 * t)))))) / 1
      ring
    · change HasDerivAt (fun s : ℝ => 1 * Real.exp (-(1 * s))) _ t
      refine (exp_scaled_hasDerivAt 1 1 t).congr_deriv ?_
      have hGap : N.gapCurrent (V t) 1 =
          0 * (V t 0 - V t 1) + 0 * (V t 1 - V t 1) := by
        unfold Delphi.PassiveRC.PassiveRCNetwork.gapCurrent
        rw [Fin.sum_univ_two]
        rfl
      change _ = (-(1 * (1 * Real.exp (-(1 * t)) - 0)) + N.gapCurrent (V t) 1) / 1
      rw [hGap]
      ring
  · unfold Delphi.PassiveRC.meanVoltage
    rw [Fin.sum_univ_two]
    change (1 * Real.exp (-(1 * 0)) + -2 * Real.exp (-(2 * 0)) + 1 * Real.exp (-(1 * 0))) /
      ((2 : ℕ) : ℝ) - 0 = 0
    simp only [mul_zero, neg_zero, Real.exp_zero]
    norm_num
  · have hLt : Real.exp (-(2 * 1)) < Real.exp (-(1 * 1)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    unfold Delphi.PassiveRC.meanVoltage
    rw [Fin.sum_univ_two]
    change (1 * Real.exp (-(1 * 1)) + -2 * Real.exp (-(2 * 1)) + 1 * Real.exp (-(1 * 1))) /
      ((2 : ℕ) : ℝ) - 0 ≠ 0
    rw [sub_zero]
    apply div_ne_zero
    · intro hZero
      linarith
    · norm_num

end Coelestis.Electromagnetism
