import Coelestis.CriticalPhenomena.FSSInfiniteVolumeUniqueness

/-!
# Tests for CP-18.16–CP-18.20 · Subsequence independence under uniqueness, and its failure

* Witness for the uniqueness hypothesis of CP-18.16–CP-18.17: in dimension `d = 0` the lattice
  is a single site, the specification in `Λ = {0}` does not depend on the boundary condition, and
  any two Gibbs probability measures agree. CP-18.17 then gives convergence of the full sequence
  for the one-point model, and CP-18.16 equality of any two subsequential limits.
* Witness for CP-18.18: the Ising model (`S = Bool`, `σ = ±1`, counting a priori measure, spin flip
  `r = not`) in `d = 3` at `β = 4`.
* Witnesses for CP-18.19–CP-18.20: the one-site Ising model in `d = 0` (flip-symmetric prior),
  where the flip-symmetric uniqueness hypothesis follows from the `d = 0` uniqueness above.
* Known answers: the global flip sends `1` to `-1`; in `d = 0` the specification in `{0}` applied to an observable `F` is the same
  number for every boundary condition.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace Coelestis.CriticalPhenomena.Test

private theorem uqUpdate_indep {N : ℕ} (η η' : fssIVConfig 0 N)
    (b : (z : ({0} : Finset (Fin 0 → ℤ))) → Fin N → Set.Icc (-1 : ℝ) 1) :
    Function.updateFinset η {0} b = Function.updateFinset η' {0} b := by
  funext z
  have hz : z ∈ ({0} : Finset (Fin 0 → ℤ)) := by
    rw [Finset.mem_singleton]
    exact Subsingleton.elim z 0
  simp only [Function.updateFinset, hz, dite_true]

/-- Known answer: in dimension `0` the specification in `{0}` ignores the boundary condition. -/
private theorem uqKernel_indep {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    (σ : S → Fin N → ℝ) (β : ℝ) (F : fssIVConfig 0 N → ℝ) (η η' : fssIVConfig 0 N) :
    fssIVBoxKernel μ₀ σ β {0} F η = fssIVBoxKernel μ₀ σ β {0} F η' := by
  unfold fssIVBoxKernel
  simp only [uqUpdate_indep η η']

/-- The uniqueness hypothesis of CP-18.16–CP-18.17 holds in dimension `0`. -/
private theorem uqUnique_zero {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    (σ : S → Fin N → ℝ) (β : ℝ) :
    ∀ ν₁ ν₂ : Measure (fssIVConfig 0 N), IsProbabilityMeasure ν₁ →
      IsProbabilityMeasure ν₂ →
      (∀ t : Fin 0 → ℤ, ν₁.map (fun ω z => ω (z + t)) = ν₁) →
      (∀ t : Fin 0 → ℤ, ν₂.map (fun ω z => ω (z + t)) = ν₂) →
      (∀ (Λ : Finset (Fin 0 → ℤ)) (F : fssIVConfig 0 N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₁ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₁) →
      (∀ (Λ : Finset (Fin 0 → ℤ)) (F : fssIVConfig 0 N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₂ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₂) →
      ν₁ = ν₂ := by
  intro ν₁ ν₂ h₁ h₂ _ _ hD₁ hD₂
  ext s hs
  have hF : Measurable (s.indicator (1 : fssIVConfig 0 N → ℝ)) :=
    measurable_const.indicator hs
  have hFC : ∀ ω, |s.indicator (1 : fssIVConfig 0 N → ℝ) ω| ≤ 1 := by
    intro ω
    by_cases h : ω ∈ s <;> simp [h]
  have e₁ := hD₁ {0} _ hF 1 hFC
  have e₂ := hD₂ {0} _ hF 1 hFC
  have η₀ : fssIVConfig 0 N := fun _ _ => ⟨0, by norm_num, by norm_num⟩
  have c₁ : ∫ ω, fssIVBoxKernel μ₀ σ β {0} (s.indicator 1) ω ∂ν₁ =
      fssIVBoxKernel μ₀ σ β {0} (s.indicator 1) η₀ := by
    simp only [uqKernel_indep μ₀ σ β _ _ η₀, integral_const, probReal_univ, one_smul]
  have c₂ : ∫ ω, fssIVBoxKernel μ₀ σ β {0} (s.indicator 1) ω ∂ν₂ =
      fssIVBoxKernel μ₀ σ β {0} (s.indicator 1) η₀ := by
    simp only [uqKernel_indep μ₀ σ β _ _ η₀, integral_const, probReal_univ, one_smul]
  rw [integral_indicator_one hs] at e₁ e₂
  have hr : ν₁.real s = ν₂.real s := by rw [e₁, e₂, c₁, c₂]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hr

/-- Witness for CP-18.17: the one-point model in dimension `0` (any `β ≥ 0`, here `β = 1`)
converges along the full sequence of sides. -/
example : ∃ μ : Measure (fssIVConfig 0 1), IsProbabilityMeasure μ ∧
    ∀ f : fssIVConfig 0 1 →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide n)
            (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) ω)
          ∂(fssUniGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ))
            (fssUniTorusCoupling (d := 0) (L := fssIVSide n) 1)))
        atTop (𝓝 (∫ ω, f ω ∂μ)) :=
  fssIVTorusGibbs_tendsto_of_gibbsUnique (Measure.dirac ()) measurable_const (fun _ => by simp)
    zero_le_one (uqUnique_zero _ _ _)

/-- Witness for CP-18.16: in dimension `0` two subsequential limits (here along the same
subsequence, taken from CP-18.17) coincide. -/
example : ∃ μ μ' : Measure (fssIVConfig 0 1), μ = μ' := by
  obtain ⟨μ, hμ, hconv⟩ := fssIVTorusGibbs_tendsto_of_gibbsUnique (d := 0) (Measure.dirac ())
    (σ := fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) measurable_const (fun _ => by simp)
    zero_le_one (uqUnique_zero _ _ _)
  have := hμ
  exact ⟨μ, μ, fssIVLimit_eq_of_gibbsUnique (Measure.dirac ()) measurable_const
    (fun _ => by simp) zero_le_one (uqUnique_zero _ _ _) (fun n => n) (fun n => n + 1)
    strictMono_id (fun _ _ h => Nat.succ_lt_succ h) μ μ hconv (fun f => (hconv f).comp
      (tendsto_add_atTop_nat 1))⟩

private theorem uqConstant_three : fssUniConstant 3 = 31 / 32 := by
  norm_num [fssUniConstant]

private noncomputable def uqIsingPrior : Measure Bool := Measure.dirac true + Measure.dirac false

private instance : IsFiniteMeasure uqIsingPrior := by
  unfold uqIsingPrior
  infer_instance

private instance : NeZero uqIsingPrior :=
  ⟨fun h => by
    have := congrArg (fun m : Measure Bool => m Set.univ) h
    simp [uqIsingPrior] at this⟩

private def uqIsingSpin (b : Bool) (_ : Fin 1) : ℝ := if b then 1 else -1

private theorem uqIsingSpin_unit : ∀ b, ∑ k, uqIsingSpin b k ^ 2 = 1 := fun b => by
  cases b <;> simp [uqIsingSpin]

private theorem uqIsingPrior_flip : uqIsingPrior.map not = uqIsingPrior := by
  unfold uqIsingPrior
  rw [Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_dirac' (measurable_of_countable _), Measure.map_dirac' (measurable_of_countable _),
    Bool.not_true, Bool.not_false]
  exact add_comm _ _

private theorem uqIsingSpin_flip : ∀ b, uqIsingSpin (not b) = -uqIsingSpin b := fun b => by
  funext k
  cases b <;> simp [uqIsingSpin]

/-- Witness for CP-18.18: the three-dimensional Ising model at `β = 4` has two different
translation-invariant Gibbs states. -/
example : ∃ ν₁ ν₂ : Measure (fssIVConfig 3 1), IsProbabilityMeasure ν₁ ∧
    IsProbabilityMeasure ν₂ ∧ ν₁ ≠ ν₂ := by
  obtain ⟨ν₁, ν₂, h₁, h₂, -, -, -, -, k, hz, hne⟩ := fssIVLimit_gibbsNonUnique (d := 3)
    (by norm_num) uqIsingPrior (measurable_of_countable uqIsingSpin) uqIsingSpin_unit (β := 4)
    (by norm_num) (by rw [uqConstant_three]; norm_num) (measurable_of_countable _)
    uqIsingPrior_flip uqIsingSpin_flip
  exact ⟨ν₁, ν₂, h₁, h₂, fun h => hne (h ▸ hz)⟩

/-- The flip-symmetric uniqueness hypothesis of CP-18.19–CP-18.20 holds in dimension `0`. -/
private theorem uqSymUnique_zero {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    (σ : S → Fin N → ℝ) (β : ℝ) :
    ∀ ν₁ ν₂ : Measure (fssIVConfig 0 N), IsProbabilityMeasure ν₁ →
      IsProbabilityMeasure ν₂ →
      (∀ t : Fin 0 → ℤ, ν₁.map (fun ω z => ω (z + t)) = ν₁) →
      (∀ t : Fin 0 → ℤ, ν₂.map (fun ω z => ω (z + t)) = ν₂) →
      ν₁.map (fun ω z k => fssIVClamp (-(ω z k : ℝ))) = ν₁ →
      ν₂.map (fun ω z k => fssIVClamp (-(ω z k : ℝ))) = ν₂ →
      (∀ (Λ : Finset (Fin 0 → ℤ)) (F : fssIVConfig 0 N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₁ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₁) →
      (∀ (Λ : Finset (Fin 0 → ℤ)) (F : fssIVConfig 0 N → ℝ), Measurable F →
        ∀ C : ℝ, (∀ ω, |F ω| ≤ C) → ∫ ω, F ω ∂ν₂ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂ν₂) →
      ν₁ = ν₂ :=
  fun ν₁ ν₂ h₁ h₂ t₁ t₂ _ _ D₁ D₂ => uqUnique_zero μ₀ σ β ν₁ ν₂ h₁ h₂ t₁ t₂ D₁ D₂

/-- Witness for CP-18.20: the one-site Ising model (flip-symmetric prior) in dimension `0`
converges along the full sequence of sides. -/
example : ∃ μ : Measure (fssIVConfig 0 1), IsProbabilityMeasure μ ∧
    ∀ f : fssIVConfig 0 1 →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide n) uqIsingSpin ω)
          ∂(fssUniGibbsMeasure uqIsingPrior uqIsingSpin
            (fssUniTorusCoupling (d := 0) (L := fssIVSide n) 1)))
        atTop (𝓝 (∫ ω, f ω ∂μ)) :=
  fssIVTorusGibbs_tendsto_of_symGibbsUnique uqIsingPrior (measurable_of_countable _)
    uqIsingSpin_unit zero_le_one (measurable_of_countable _) uqIsingPrior_flip uqIsingSpin_flip
    (uqSymUnique_zero _ _ _)

/-- Witness for CP-18.19: in dimension `0` the limits of the Ising torus states along `n` and
along `n + 1` coincide. -/
example : ∃ μ μ' : Measure (fssIVConfig 0 1), μ = μ' := by
  obtain ⟨μ, hμ, hconv⟩ := fssIVTorusGibbs_tendsto_of_symGibbsUnique (d := 0) uqIsingPrior
    (measurable_of_countable uqIsingSpin) uqIsingSpin_unit zero_le_one
    (measurable_of_countable _) uqIsingPrior_flip uqIsingSpin_flip (uqSymUnique_zero _ _ _)
  have := hμ
  exact ⟨μ, μ, fssIVLimit_eq_of_symGibbsUnique uqIsingPrior (measurable_of_countable _)
    uqIsingSpin_unit zero_le_one (measurable_of_countable _) uqIsingPrior_flip uqIsingSpin_flip
    (uqSymUnique_zero _ _ _) (fun n => n) (fun n => n + 1) strictMono_id
    (fun _ _ h => Nat.succ_lt_succ h) μ μ hconv (fun f => (hconv f).comp
      (tendsto_add_atTop_nat 1))⟩

/-- Known answer: the global flip sends the spin value `1` to `-1`. -/
example : (fssIVClamp (-(1 : ℝ)) : ℝ) = -1 := fssIV_clamp_val (by norm_num)

end Coelestis.CriticalPhenomena.Test
