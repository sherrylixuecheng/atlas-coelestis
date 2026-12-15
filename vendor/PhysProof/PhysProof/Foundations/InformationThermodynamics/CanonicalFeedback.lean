/- @dashboard
id: canonical_feedback_work
label: Canonical feedback — finite work-information bound
domain: information_theory
phase: 10
difficulty: medium
blockedBy: bayes_mixture
desc: Finite canonical preparation and outcome-dependent permutations yield a normalized Gibbs reference joint. Its relative entropy equals mutual information plus mean dissipated work in thermal units. Nonnegativity derives the feedback-work inequality, with zero likelihoods allowed, and the cyclic binary log-two ceiling. Finite-model theorem; continuum dynamics, controller costs and experimental calibration remain outside its scope.
ref: Sagawa 2011, Hamiltonian Derivations of the Generalized Jarzynski Equalities under Feedback Control
url: https://arxiv.org/abs/1105.5888
-/

/-
# Finite canonical feedback and work

This is a finite adaptation of Sagawa, arXiv:1105.5888, sections II–III,
equations 3–20. Initial preparation is canonical, measurement is an ideal
nondisturbing classical channel, and each outcome selects a permutation of
equally weighted microscopic states. The permutation represents the
volume-preservation used in the source; no continuum Hamiltonian realization
is proved. Work **on** the system is final minus initial energy. The final
canonical law is a reference, not an assumption that feedback equilibrates.

The proof constructs a normalized reference joint and identifies its KL
divergence with mutual information plus mean dissipated work. No work bound
or fluctuation equality is assumed. Outcome-dependent free energies remain
inside the average. Zero measurement likelihoods are allowed for this KL
inequality; the source's stronger exponential equality needs a support
condition. Controller/memory costs, heat-bath dynamics, finite-time apparatus
calibration and experimental correspondence are separate physical premises.

In particular, this module does not repair the stored Toyabe efficiency-versus-
work mismatch in InformationEngineTest or authenticate its uncertainty.
-/

import PhysProof.Foundations.InformationTheory.BayesMixture
import PhysProof.Util.AssertPureKernel
import Mathlib.Logic.Equiv.Bool

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace PhysProof.CanonicalFeedback

open Finset InformationTheory
open scoped BigOperators

variable {X M : Type*} [Fintype X] [Nonempty X] [Fintype M]

/-- Partition function for equally weighted finite microscopic states. -/
def partition (β : ℝ) (E : X → ℝ) : ℝ := ∑ x, Real.exp (-β * E x)

theorem partition_pos (β : ℝ) (E : X → ℝ) : 0 < partition β E := by
  classical
  exact Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty

/-- Canonical preparation; finite real energies imply full support. -/
def gibbs (β : ℝ) (E : X → ℝ) : FinDist X where
  prob x := Real.exp (-β * E x) / partition β E
  nonneg x := (div_pos (Real.exp_pos _) (partition_pos β E)).le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (partition_pos β E).ne'

theorem gibbs_pos (β : ℝ) (E : X → ℝ) (x : X) : 0 < (gibbs β E).prob x :=
  div_pos (Real.exp_pos _) (partition_pos β E)

theorem log_gibbs (β : ℝ) (E : X → ℝ) (x : X) :
    Real.log ((gibbs β E).prob x) = -β * E x - Real.log (partition β E) := by
  rw [gibbs, Real.log_div (Real.exp_ne_zero _) (partition_pos β E).ne', Real.log_exp]

/-- Helmholtz free energy at inverse temperature β. Bounds require β > 0. -/
def freeEnergy (β : ℝ) (E : X → ℝ) : ℝ := -Real.log (partition β E) / β

/-- Joint law of outcome and initial state. -/
def joint (β : ℝ) (E₀ : X → ℝ) (K : X → FinDist M) : FinDist (M × X) :=
  Bayes.mixJoint (gibbs β E₀) K

/-- Reference joint: the actual outcome law times the final Gibbs law pulled
back by the outcome's permutation. This is not the actual state law. -/
def reference (β : ℝ) (d : FinDist (M × X)) (E : M → X → ℝ)
    (f : M → X ≃ X) : FinDist (M × X) where
  prob z := d.fst.prob z.1 * (gibbs β (E z.1)).prob (f z.1 z.2)
  nonneg z := mul_nonneg (d.fst.nonneg _) ((gibbs β (E z.1)).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Equiv.sum_comp, (gibbs β _).sum_one, mul_one]
    exact d.fst.sum_one

theorem reference_ac (β : ℝ) (d : FinDist (M × X)) (E : M → X → ℝ)
    (f : M → X ≃ X) (z : M × X) (h : (reference β d E f).prob z = 0) :
    d.prob z = 0 := by
  have hr : d.fst.prob z.1 = 0 :=
    (mul_eq_zero.mp h).resolve_right (gibbs_pos β (E z.1) (f z.1 z.2)).ne'
  exact le_antisymm (hr ▸ d.prob_le_fst z.1 z.2) (d.nonneg z)

/-- Work supplied by the drive on one state/outcome pair. -/
def work (E₀ : X → ℝ) (E : M → X → ℝ) (f : M → X ≃ X) (z : M × X) : ℝ :=
  E z.1 (f z.1 z.2) - E₀ z.2

def meanWork (d : FinDist (M × X)) (E₀ : X → ℝ) (E : M → X → ℝ)
    (f : M → X ≃ X) : ℝ := ∑ z, d.prob z * work E₀ E f z

/-- The outcome-dependent free-energy change is averaged, not selected. -/
def meanFreeEnergyChange (β : ℝ) (d : FinDist (M × X)) (E₀ : X → ℝ)
    (E : M → X → ℝ) : ℝ :=
  ∑ m, d.fst.prob m * (freeEnergy β (E m) - freeEnergy β E₀)

omit [Nonempty X] in
theorem sum_freeEnergyChange (β : ℝ) (d : FinDist (M × X)) (E₀ : X → ℝ)
    (E : M → X → ℝ) :
    (∑ z, d.prob z * (freeEnergy β (E z.1) - freeEnergy β E₀)) =
      meanFreeEnergyChange β d E₀ E := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul]
  rfl

omit [Fintype M] in
theorem log_gibbs_ratio (β : ℝ) (hβ : β ≠ 0) (E₀ : X → ℝ)
    (E : M → X → ℝ) (f : M → X ≃ X) (z : M × X) :
    Real.log ((gibbs β E₀).prob z.2) -
      Real.log ((gibbs β (E z.1)).prob (f z.1 z.2)) =
      β * (work E₀ E f z - (freeEnergy β (E z.1) - freeEnergy β E₀)) := by
  rw [log_gibbs, log_gibbs]
  unfold work freeEnergy
  field_simp
  ring

/-- Exact finite identity. Canonical preparation and bijective dynamics earn
the normalized reference; KL nonnegativity supplies the work inequality. -/
theorem kl_reference_identity (β : ℝ) (hβ : β ≠ 0) (E₀ : X → ℝ)
    (K : X → FinDist M) (E : M → X → ℝ) (f : M → X ≃ X) :
    klDivD (joint β E₀ K) (reference β (joint β E₀ K) E f) =
      mutualInfo (joint β E₀ K) +
        β * (meanWork (joint β E₀ K) E₀ E f -
          meanFreeEnergyChange β (joint β E₀ K) E₀ E) := by
  let d := joint β E₀ K
  have hs : d.snd = gibbs β E₀ := Bayes.snd_mixJoint _ _
  have hterm (z : M × X) :
      d.prob z * Real.log (d.prob z / (reference β d E f).prob z) =
        d.prob z * Real.log (d.prob z / (d.fst.prod d.snd).prob z) +
        β * (d.prob z * work E₀ E f z) -
        β * (d.prob z * (freeEnergy β (E z.1) - freeEnergy β E₀)) := by
    rcases (d.nonneg z).eq_or_lt with hz | hz
    · rw [← hz]
      ring
    have hr : 0 < d.fst.prob z.1 := lt_of_lt_of_le hz (d.prob_le_fst _ _)
    have hp := gibbs_pos β E₀ z.2
    have hq := gibbs_pos β (E z.1) (f z.1 z.2)
    change d.prob z * Real.log (d.prob z /
        (d.fst.prob z.1 * (gibbs β (E z.1)).prob (f z.1 z.2))) = _
    change _ = d.prob z * Real.log (d.prob z /
        (d.fst.prob z.1 * d.snd.prob z.2)) + _ - _
    rw [hs, Real.log_div hz.ne' (mul_pos hr hq).ne',
      Real.log_div hz.ne' (mul_pos hr hp).ne',
      Real.log_mul hr.ne' hq.ne', Real.log_mul hr.ne' hp.ne']
    have hlog := log_gibbs_ratio β hβ E₀ E f z
    nlinarith
  change klDivD d (reference β d E f) = mutualInfo d + _
  rw [mutualInfo_eq_klDivD_prod]
  unfold klDivD
  rw [Finset.sum_congr rfl (fun z _ => hterm z), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_freeEnergyChange]
  unfold meanWork
  ring

/-- Generalized second law for this finite model, allowing zero likelihoods. -/
theorem feedback_work_bound (β : ℝ) (hβ : 0 < β) (E₀ : X → ℝ)
    (K : X → FinDist M) (E : M → X → ℝ) (f : M → X ≃ X) :
    meanFreeEnergyChange β (joint β E₀ K) E₀ E -
      meanWork (joint β E₀ K) E₀ E f ≤ mutualInfo (joint β E₀ K) / β := by
  have h := klDivD_nonneg_of_absolutelyContinuous (joint β E₀ K)
    (reference β (joint β E₀ K) E f) (reference_ac β (joint β E₀ K) E f)
  rw [kl_reference_identity β hβ.ne'] at h
  apply (le_div_iff₀ hβ).2
  nlinarith

omit [Nonempty X] in
/-- In a cyclic Hamiltonian protocol the mean free-energy change is zero. -/
theorem meanFreeEnergyChange_cyclic (β : ℝ) (d : FinDist (M × X)) (E₀ : X → ℝ) :
    meanFreeEnergyChange β d E₀ (fun _ => E₀) = 0 := by
  simp [meanFreeEnergyChange]

/-- Binary feedback outcomes supply at most log(2) nats, hence at most
log(2)/β extracted work in a cyclic protocol. This is a bound, not saturation. -/
theorem cyclic_binary_work_bound (β : ℝ) (hβ : 0 < β) (E₀ : X → ℝ)
    (K : X → FinDist Bool) (f : Bool → X ≃ X) :
    -meanWork (joint β E₀ K) E₀ (fun _ => E₀) f ≤ Real.log 2 / β := by
  have h := feedback_work_bound β hβ E₀ K (fun _ => E₀) f
  rw [meanFreeEnergyChange_cyclic, zero_sub] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ hβ.le
  exact (mutualInfo_le_H_left _).trans (by simpa using H_le_log_card (joint β E₀ K).fst)

/-! ## Inhabited engine and controls -/

/-- Ground/excited energies at β = 1. -/
def binaryEnergy (x : Bool) : ℝ := if x then Real.log 3 else 0

theorem binary_gibbs_prob (x : Bool) :
    (gibbs 1 binaryEnergy).prob x = if x then 1 / 4 else 3 / 4 := by
  cases x <;>
    norm_num [gibbs, partition, binaryEnergy, Fintype.sum_bool, Real.exp_neg,
      Real.exp_log]

/-- Perfect classical measurement; its off-diagonal likelihoods are zero. -/
def revealChannel (x : Bool) : FinDist Bool := dirac x

/-- Each selected map is a permutation, although their measured branches
together send the observed state to the ground state. -/
def binaryFeedback (m : Bool) : Bool ≃ Bool :=
  if m then Equiv.boolNot else Equiv.refl Bool

theorem binary_meanWork :
    meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback = -Real.log 3 / 4 := by
  unfold meanWork joint
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bayes.mixJoint,
    revealChannel, dirac_prob, binary_gibbs_prob, work, binaryEnergy,
    binaryFeedback, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
    Equiv.boolNot_apply, Equiv.refl_apply, Bool.not_true]
  ring

/-- This control actually extracts positive work; the theorem's hypotheses
are not witnessed only by a zero-energy or uninformative example. -/
theorem binary_engine_positive :
    0 < -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback ∧
    0 < mutualInfo (joint 1 binaryEnergy revealChannel) := by
  have hw : 0 < -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
      (fun _ => binaryEnergy) binaryFeedback := by
    rw [binary_meanWork]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    linarith
  refine ⟨hw, lt_of_lt_of_le hw ?_⟩
  have h := feedback_work_bound 1 (by norm_num) binaryEnergy revealChannel
    (fun _ => binaryEnergy) binaryFeedback
  simpa [meanFreeEnergyChange_cyclic] using h

/-- Measurement information for the concrete engine is the prior's entropy. -/
theorem binary_information :
    mutualInfo (joint 1 binaryEnergy revealChannel) = H (gibbs 1 binaryEnergy) :=
  Bayes.mutualInfo_reveal _

/-- One uninformative outcome and identity dynamics supply no work or information. -/
theorem no_information_control (β : ℝ) (E₀ : X → ℝ) :
    mutualInfo (joint β E₀ (fun _ => dirac false)) = 0 ∧
    meanWork (joint β E₀ (fun _ => dirac false)) E₀
      (fun _ => E₀) (fun _ => Equiv.refl X) = 0 := by
  constructor
  · exact Bayes.mutualInfo_mixJoint_const _ _
  · simp [meanWork, work]

/-- A constant reset is not one of the permitted microscopic permutations. -/
theorem constant_reset_not_bijective :
    ¬ Function.Bijective (fun _ : Bool => false) := by
  intro h
  have := h.1 (a₁ := true) (a₂ := false) rfl
  contradiction

/-- Dropping reversibility silently credits an irreversible reset's energy
decrease entirely as work. That counterfeit extracts work at zero information. -/
theorem illegal_reset_counterexample :
    mutualInfo (joint 1 binaryEnergy (fun _ => dirac false)) = 0 ∧
    0 < -(∑ x, (gibbs 1 binaryEnergy).prob x *
      (binaryEnergy false - binaryEnergy x)) := by
  refine ⟨(no_information_control 1 binaryEnergy).1, ?_⟩
  simp only [Fintype.sum_bool, binary_gibbs_prob, binaryEnergy,
    Bool.false_eq_true, if_true, if_false]
  have := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  nlinarith

/-- Information-corrected exponential average under the forward joint. Zero
joint cells carry zero weight; no exponential equality is asserted here. -/
def exponentialAverage (β : ℝ) (E₀ : X → ℝ) (K : X → FinDist M)
    (E : M → X → ℝ) (f : M → X ≃ X) : ℝ :=
  let d := joint β E₀ K
  ∑ z, d.prob z * Real.exp (-β *
    (work E₀ E f z - (freeEnergy β (E z.1) - freeEnergy β E₀)) -
    Real.log (d.prob z / (d.fst.prob z.1 * d.snd.prob z.2)))

/-- Missing-support control: this valid engine obeys the mean inequality but
its exponential average is 3/4, not 1. The stronger equality cannot be inferred
without an additional support premise (Sagawa 2011, before equation 18). -/
theorem perfect_measurement_exponentialAverage :
    exponentialAverage 1 binaryEnergy revealChannel
      (fun _ => binaryEnergy) binaryFeedback = 3 / 4 := by
  have hf : (joint 1 binaryEnergy revealChannel).fst = gibbs 1 binaryEnergy :=
    Bayes.fst_reveal _
  have hs : (joint 1 binaryEnergy revealChannel).snd = gibbs 1 binaryEnergy :=
    Bayes.snd_mixJoint _ _
  unfold exponentialAverage
  dsimp only
  rw [hf, hs]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, joint, Bayes.mixJoint,
    revealChannel, dirac_prob, binary_gibbs_prob, work, binaryEnergy,
    binaryFeedback, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false,
    Equiv.boolNot_apply, Equiv.refl_apply, Bool.not_true, sub_self, sub_zero]
  norm_num [Real.exp_sub, Real.exp_neg, Real.exp_log]

theorem perfect_measurement_not_exponential_equality :
    exponentialAverage 1 binaryEnergy revealChannel
    (fun _ => binaryEnergy) binaryFeedback ≠ 1 := by
  rw [perfect_measurement_exponentialAverage]
  norm_num

example : -meanWork (joint 1 binaryEnergy revealChannel) binaryEnergy
    (fun _ => binaryEnergy) binaryFeedback ≤ Real.log 2 := by
  simpa using cyclic_binary_work_bound 1 (by norm_num) binaryEnergy
    revealChannel binaryFeedback

#check gibbs
#check reference
#check kl_reference_identity
#check feedback_work_bound
#check cyclic_binary_work_bound

assert_pure_kernel partition_pos
assert_pure_kernel reference_ac
assert_pure_kernel kl_reference_identity
assert_pure_kernel feedback_work_bound
assert_pure_kernel cyclic_binary_work_bound
assert_pure_kernel binary_gibbs_prob
assert_pure_kernel binary_meanWork
assert_pure_kernel binary_engine_positive
assert_pure_kernel binary_information
assert_pure_kernel no_information_control
assert_pure_kernel constant_reset_not_bijective
assert_pure_kernel illegal_reset_counterexample
assert_pure_kernel perfect_measurement_exponentialAverage
assert_pure_kernel perfect_measurement_not_exponential_equality

end PhysProof.CanonicalFeedback
