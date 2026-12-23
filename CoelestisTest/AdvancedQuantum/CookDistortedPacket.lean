import Coelestis.AdvancedQuantum.CookDistortedPacket
import Coelestis.AdvancedQuantum.CookBornMeasurability

open Coelestis.AdvancedQuantum
open scoped BoundedContinuousFunction

example (right : Bool) (k x : ℝ) : ‖cookPlaneWave right k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

example (right : Bool) : ∃ u : ℝ → ℝ →ᵇ ℂ, ∀ k, 1 ≤ k →
    (∀ x, u k x = cookPlaneWave right k x) ∧ ‖u k‖ ≤ 1 := by
  simpa [cookInteraction] using cook_distorted_family
    (V := fun _ => 0) (by simp) (a := 1) zero_lt_one (by simp) right

/-! ## QA-55: the non-zero Gaussian potential

`V(y) = exp(-y²)` has `π ∫ |V| = π^{3/2} < 6`, so with cutoff `a = 6` the weak-coupling
hypothesis holds. `cook_distorted_family` then supplies genuine distorted waves, and
`cook_distorted_packet_bound` applies to the energy profile `1` on `[36, 37]`. The measurability
hypothesis of the energy section is discharged with QA-54's Borel packet theorem. -/

open MeasureTheory
open scoped FourierTransform

private noncomputable def gaussV (y : ℝ) : ℝ := Real.exp (-y ^ 2)

private theorem gaussV_integrable : Integrable gaussV := by
  have h := integrable_exp_neg_mul_sq (b := 1) one_pos
  simp only [neg_mul, one_mul] at h
  exact h

private theorem gaussV_weak : Real.pi * (∫ y, |gaussV y|) < 6 := by
  have hInt : (∫ y, |gaussV y|) = Real.sqrt Real.pi := by
    simp_rw [gaussV, abs_of_pos (Real.exp_pos _)]
    simpa using integral_gaussian 1
  rw [hInt]
  have hpi := Real.pi_lt_d2
  have hsq : Real.sqrt Real.pi < 1.78 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  nlinarith [Real.sqrt_nonneg Real.pi, Real.pi_pos]

/-- Distorted waves exist for a non-zero potential, with the stated uniform bound. -/
example (right : Bool) : ∃ u : ℝ → ℝ →ᵇ ℂ, ∀ k, 6 ≤ k →
    (∀ x, u k x = cookPlaneWave right k x + cookInteraction gaussV k (u k) x) ∧
    ‖u k‖ ≤ 6 / (6 - Real.pi * (∫ y, |gaussV y|)) :=
  cook_distorted_family gaussV_integrable (by norm_num) gaussV_weak right

private noncomputable def profileQ : ℝ → ℂ := (Set.Icc (36 : ℝ) 37).indicator fun _ => 1

private theorem profileQ_memLp : MemLp profileQ 2 volume :=
  memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
    (Or.inr measure_Icc_lt_top.ne)

private theorem profileQ_cut : ∀ E < (6 : ℝ) ^ 2, profileQ E = 0 := by
  intro E hE
  exact Set.indicator_of_notMem (fun h => by norm_num at hE; linarith [h.1]) _

/-- The packet bound for the non-zero Gaussian potential and a non-zero energy profile. -/
example (right : Bool) (x : ℝ) : ∃ u : ℝ → ℝ →ᵇ ℂ,
    ∃ hg : MemLp (fun E => u (Real.sqrt E) x * profileQ E) 2 volume,
      ‖𝓕 (hg.toLp _)‖ ≤
        6 / (6 - Real.pi * (∫ y, |gaussV y|)) * ‖profileQ_memLp.toLp profileQ‖ := by
  obtain ⟨u, hu⟩ := cook_distorted_family gaussV_integrable (by norm_num : (0 : ℝ) < 6)
    gaussV_weak right
  obtain ⟨hg, _⟩ := cook_borel_packet_bound gaussV_integrable (by unfold gaussV; fun_prop)
    (by norm_num) gaussV_weak right u (fun k hk => (hu k hk).1) x profileQ profileQ_memLp
    profileQ_cut
  exact ⟨u, cook_distorted_packet_bound gaussV_integrable (by norm_num) gaussV_weak right u
    (fun k hk => (hu k hk).1) x profileQ profileQ_memLp profileQ_cut hg.aestronglyMeasurable⟩
