import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-!
# CB-11 · Maximum hardness at fixed chemical and external potentials

Ayers and Parr, JACS 122 (2000), 2010–2018, DOI 10.1021/ja9924039,
sections IV–VI, equations (20), (21), (29), (31) and note 44.

On a finite grid, the coordinates are cell electron populations and the external term is
the potential paired with those populations. The grand potential uses the supplied chemical
potential functional. Central densities have chemical potential μ₀. A trial density must be
a ground density at μ₀ for some nearby potential, and be close to the target ground density.
The two densities at μ₀ ± τ and the target external potential are held fixed in the comparison.
The exact negative-softness functional is their centered grand-potential difference, divided
by τ². Its maximum follows from the midpoint grand-potential minimum. For its second-order
approximation, assume twice differentiability at both centers. Bounding each endpoint
Taylor remainder at each center by ε allows an excess of
at most 4ε/τ² over the value at the target. The quadratic truncation gives an exact maximum
when these remainders vanish. Hardness, the reciprocal of positive softness, has the same order as negative softness. The model assumes the existence of the
ground densities and local remainder bounds. It makes no claim about differentiability at
integer particle number, convergence of a continuum functional series, or reaction direction.

Local proof draft by GPT-6.2 Sol medium.
-/

namespace Coelestis.Bonding

open scoped BigOperators

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

/-- Equation (20), using cell populations so that the grid integral is a sum. -/
noncomputable def maximumHardnessGrandPotential
    (F μ : (ι → ℝ) → ℝ) (v ρ : ι → ℝ) : ℝ :=
  F ρ + (∑ i, v i * ρ i) - μ ρ * (∑ i, ρ i)

/-- A density attaining the grand-potential minimum in one chemical-potential sector. -/
def IsFixedChemicalPotentialGroundDensity
    (D : Set (ι → ℝ)) (F μ : (ι → ℝ) → ℝ) (v : ι → ℝ)
    (m : ℝ) (ρ : ι → ℝ) : Prop :=
  ρ ∈ D ∧ μ ρ = m ∧ ∀ y ∈ D, μ y = m →
    maximumHardnessGrandPotential F μ v ρ ≤ maximumHardnessGrandPotential F μ v y

/-- Equation (31) with the endpoints fixed as the central density varies. -/
noncomputable def exactNegativeSoftness (Ω : (ι → ℝ) → ℝ)
    (ρPlus ρMinus : ι → ℝ) (τ : ℝ) (ρ : ι → ℝ) : ℝ :=
  (Ω ρPlus + Ω ρMinus - 2 * Ω ρ) / τ ^ 2

/-- The linear and quadratic terms of the grand-potential Taylor increment. -/
noncomputable def grandPotentialTaylorIncrement (Ω : (ι → ℝ) → ℝ)
    (ρ y : ι → ℝ) : ℝ :=
  fderiv ℝ Ω ρ (y - ρ) +
    fderiv ℝ (fderiv ℝ Ω) ρ (y - ρ) (y - ρ) / 2

/-- The second-order right hand side of equation (29), normalized by τ². -/
noncomputable def quadraticNegativeSoftness (Ω : (ι → ℝ) → ℝ)
    (ρPlus ρMinus : ι → ℝ) (τ : ℝ) (ρ : ι → ℝ) : ℝ :=
  (grandPotentialTaylorIncrement Ω ρ ρPlus + grandPotentialTaylorIncrement Ω ρ ρMinus) / τ ^ 2

/-- The exact functional is maximal at a minimizing midpoint, for any common endpoints. -/
theorem exactNegativeSoftness_max
    {D : Set (ι → ℝ)} {F μ : (ι → ℝ) → ℝ}
    {v₀ ρ₀ ρ ρPlus ρMinus : ι → ℝ} {μ₀ τ δv δρ : ℝ}
    (hStep : 0 < τ)
    (hGround : IsFixedChemicalPotentialGroundDensity D F μ v₀ μ₀ ρ₀)
    (_hNearDensity : ‖ρ - ρ₀‖ ≤ δρ)
    (hRepresentable : ∃ v, ‖v - v₀‖ ≤ δv ∧
      IsFixedChemicalPotentialGroundDensity D F μ v μ₀ ρ) :
    exactNegativeSoftness (maximumHardnessGrandPotential F μ v₀) ρPlus ρMinus τ ρ ≤
      exactNegativeSoftness (maximumHardnessGrandPotential F μ v₀) ρPlus ρMinus τ ρ₀ := by
  obtain ⟨_, _, hTrial⟩ := hRepresentable
  have hMin := hGround.2.2 ρ hTrial.1 hTrial.2.1
  unfold exactNegativeSoftness
  exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hStep.le 2)

/-- The bound on the midpoint variational principle with second-order endpoint Taylor errors. -/
theorem quadraticNegativeSoftness_le
    {D : Set (ι → ℝ)} {F μ : (ι → ℝ) → ℝ}
    {v₀ ρ₀ ρ ρPlus ρMinus : ι → ℝ} {μ₀ τ δv δρ ε : ℝ}
    (hStep : 0 < τ)
    (hGround : IsFixedChemicalPotentialGroundDensity D F μ v₀ μ₀ ρ₀)
    (hPlus : IsFixedChemicalPotentialGroundDensity D F μ v₀ (μ₀ + τ) ρPlus)
    (hMinus : IsFixedChemicalPotentialGroundDensity D F μ v₀ (μ₀ - τ) ρMinus)
    (hNearDensity : ‖ρ - ρ₀‖ ≤ δρ)
    (hRepresentable : ∃ v, ‖v - v₀‖ ≤ δv ∧
      IsFixedChemicalPotentialGroundDensity D F μ v μ₀ ρ)
    (hTaylor : let Ω := maximumHardnessGrandPotential F μ v₀
      ∀ x, x = ρ₀ ∨ x = ρ →
        DifferentiableAt ℝ Ω x ∧ DifferentiableAt ℝ (fderiv ℝ Ω) x ∧
          ∀ y ∈ D, y = ρPlus ∨ y = ρMinus →
            |Ω y - Ω x - grandPotentialTaylorIncrement Ω x y| ≤ ε) :
    let Ω := maximumHardnessGrandPotential F μ v₀
    quadraticNegativeSoftness Ω ρPlus ρMinus τ ρ ≤
      quadraticNegativeSoftness Ω ρPlus ρMinus τ ρ₀ + 4 * ε / τ ^ 2 := by
  let Ω := maximumHardnessGrandPotential F μ v₀
  let T := grandPotentialTaylorIncrement Ω
  have hTrialTaylor := (hTaylor ρ (Or.inr rfl)).2.2
  have hTargetTaylor := (hTaylor ρ₀ (Or.inl rfl)).2.2
  have hTrialPlus := (abs_le.mp (hTrialTaylor ρPlus hPlus.1 (Or.inl rfl))).1
  have hTrialMinus := (abs_le.mp (hTrialTaylor ρMinus hMinus.1 (Or.inr rfl))).1
  have hTargetPlus := (abs_le.mp (hTargetTaylor ρPlus hPlus.1 (Or.inl rfl))).2
  have hTargetMinus := (abs_le.mp (hTargetTaylor ρMinus hMinus.1 (Or.inr rfl))).2
  have hLeast := exactNegativeSoftness_max (ρPlus := ρPlus) (ρMinus := ρMinus)
    hStep hGround hNearDensity hRepresentable
  have hDenom : 0 < τ ^ 2 := pow_pos hStep 2
  have hMidpoint : Ω ρPlus + Ω ρMinus - 2 * Ω ρ ≤
      Ω ρPlus + Ω ρMinus - 2 * Ω ρ₀ :=
    (div_le_div_iff_of_pos_right hDenom).mp hLeast
  change (T ρ ρPlus + T ρ ρMinus) / τ ^ 2 ≤
    (T ρ₀ ρPlus + T ρ₀ ρMinus) / τ ^ 2 + 4 * ε / τ ^ 2
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hDenom.le

/-- On the negative branch, negative softness and hardness have the same order. -/
theorem hardnessOfNegativeSoftness_le {candidate target : ℝ}
    (hMax : candidate ≤ target) (hNegative : target < 0) :
    1 / (-candidate) ≤ 1 / (-target) := by
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

end Coelestis.Bonding
