import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# NE-03 · Fokker–Planck equation: the Gibbs density is stationary for gradient drift (proof)

Proofs of the statements in `CoelestisStatements/Nonequilibrium/FokkerPlanck.lean`, under the
same names. Catalogue id NE-03.

**Proof sketch.** By the chain rule `(exp(−βU))' = −β U' exp(−βU)`, so
`U' ρ + β⁻¹ ρ' = U' ρ − U' ρ = 0`: the current of the Gibbs density vanishes identically, and
`L*` is the derivative of the zero function. For the converse, `g = ρ · exp(βU)` has
`g' = exp(βU) (ρ' + β U' ρ) = −β exp(βU) J[ρ] = 0`, so `g` is constant (mean-value theorem,
`is_const_of_deriv_eq_zero`) and `ρ = g · exp(−βU)`. If `L*ρ = 0` with `U, ρ ∈ C²`, the
function `U' ρ + β⁻¹ ρ' = −J` is differentiable with zero derivative, hence constant, hence
equal to its value `0` at `x₀`. Normalization: `∫ c exp(−βU) = c Z = 1` forces `Z ≠ 0` and
`c = 1/Z`. In `n` dimensions the same chain-rule identity holds for Fréchet derivatives, and the
divergence of the identically zero field is `0`.
-/

namespace Coelestis.Nonequilibrium

open Real MeasureTheory

/-- The unnormalized Boltzmann–Gibbs density `exp(−β U(x))` of a potential `U` at inverse
temperature `β`. -/
noncomputable def gibbsDensity (β : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-β * U x)

/-- The probability current of the one-dimensional Smoluchowski equation,
`J[ρ](x) = −(U'(x) ρ(x) + β⁻¹ ρ'(x))`: drift by the force `−U'` plus diffusion with coefficient
`β⁻¹`. -/
noncomputable def smoluchowskiCurrent (β : ℝ) (U ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv U x * ρ x + β⁻¹ * deriv ρ x)

/-- The one-dimensional Fokker–Planck (Smoluchowski) operator
`L*ρ = ∂ₓ (U' ρ + β⁻¹ ∂ₓ ρ) = −∂ₓ J[ρ]`; the equation of motion is `∂ₜ ρ = L*ρ`. -/
noncomputable def fokkerPlanckOp (β : ℝ) (U ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun y => deriv U y * ρ y + β⁻¹ * deriv ρ y) x

/-- The Boltzmann–Gibbs density on `ℝⁿ`, `exp(−β U(r))`. -/
noncomputable def gibbsDensityEuclid {n : ℕ} (β : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-β * U r)

/-- The probability current on `ℝⁿ`, `J[ρ](r) = −(ρ ∇U + β⁻¹ ∇ρ)`, written as a covector (the
Fréchet derivative stands for the gradient; component `i` is its value on the `i`-th basis
vector). -/
noncomputable def smoluchowskiCurrentEuclid {n : ℕ} (β : ℝ) (U ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  -(ρ r • fderiv ℝ U r + β⁻¹ • fderiv ℝ ρ r)

/-- The Fokker–Planck operator on `ℝⁿ`,
`L*ρ = ∇ · (ρ ∇U + β⁻¹ ∇ρ) = ∑ᵢ ∂ᵢ (ρ ∂ᵢU + β⁻¹ ∂ᵢρ)`, the sum running over the standard basis
vectors `eᵢ = EuclideanSpace.single i 1`. -/
noncomputable def fokkerPlanckOpEuclid {n : ℕ} (β : ℝ) (U ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun s => ρ s • fderiv ℝ U s + β⁻¹ • fderiv ℝ ρ s) r
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

private lemma hasDerivAt_gibbsDensity (β : ℝ) {U : ℝ → ℝ} {x : ℝ} (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (gibbsDensity β U) (gibbsDensity β U x * (-β * deriv U x)) x :=
  (hU.hasDerivAt.const_mul (-β)).exp

private lemma hasFDerivAt_gibbsDensityEuclid {n : ℕ} (β : ℝ) {U : EuclideanSpace ℝ (Fin n) → ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hU : DifferentiableAt ℝ U r) :
    HasFDerivAt (gibbsDensityEuclid β U) (gibbsDensityEuclid β U r • (-β) • fderiv ℝ U r) r :=
  (hU.hasFDerivAt.const_mul (-β)).exp

/-- The Gibbs density is strictly positive. -/
theorem gibbsDensity_pos (β : ℝ) (U : ℝ → ℝ) (x : ℝ) : 0 < gibbsDensity β U x := by
  exact Real.exp_pos _

/-- **Zero current.** For a differentiable potential and `β ≠ 0`, the Gibbs density
`exp(−β U)` carries zero probability current at every point: the drift `−U' ρ` and the diffusive
flux `−β⁻¹ ρ'` cancel exactly (detailed balance). -/
theorem smoluchowskiCurrent_gibbs_eq_zero {β : ℝ} (hβ : β ≠ 0) {U : ℝ → ℝ}
    (hU : Differentiable ℝ U) (x : ℝ) :
    smoluchowskiCurrent β U (gibbsDensity β U) x = 0 := by
  unfold smoluchowskiCurrent
  rw [(hasDerivAt_gibbsDensity β (hU x)).deriv]
  field_simp
  ring

/-- **Stationarity.** For a differentiable potential and `β ≠ 0`, the Gibbs density is a
stationary solution of the Fokker–Planck equation: `L* exp(−β U) = 0` at every point. -/
theorem fokkerPlanckOp_gibbs_eq_zero {β : ℝ} (hβ : β ≠ 0) {U : ℝ → ℝ}
    (hU : Differentiable ℝ U) (x : ℝ) :
    fokkerPlanckOp β U (gibbsDensity β U) x = 0 := by
  unfold fokkerPlanckOp
  have hzero : (fun y => deriv U y * gibbsDensity β U y + β⁻¹ * deriv (gibbsDensity β U) y) =
      fun _ => 0 := by
    funext y
    have := smoluchowskiCurrent_gibbs_eq_zero hβ hU y
    unfold smoluchowskiCurrent at this
    linarith
  rw [hzero]
  simp

/-- **Zero current forces the Gibbs form.** In one dimension, a differentiable density with zero
probability current everywhere is a constant multiple of `exp(−β U)`. -/
theorem eq_const_mul_gibbs_of_current_eq_zero {β : ℝ} (hβ : β ≠ 0) {U ρ : ℝ → ℝ}
    (hU : Differentiable ℝ U) (hρ : Differentiable ℝ ρ)
    (hJ : ∀ x, smoluchowskiCurrent β U ρ x = 0) :
    ∃ c : ℝ, ∀ x, ρ x = c * gibbsDensity β U x := by
  set g : ℝ → ℝ := fun x => ρ x * Real.exp (β * U x) with hg
  have hgd : ∀ x, HasDerivAt g (deriv ρ x * Real.exp (β * U x) +
      ρ x * (Real.exp (β * U x) * (β * deriv U x))) x := fun x =>
    (hρ x).hasDerivAt.mul ((hU x).hasDerivAt.const_mul β).exp
  have hgd0 : ∀ x, deriv g x = 0 := by
    intro x
    rw [(hgd x).deriv]
    have hJx := hJ x
    unfold smoluchowskiCurrent at hJx
    have hρ' : deriv ρ x = -β * (deriv U x * ρ x) := by
      field_simp at hJx
      linarith
    rw [hρ']
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hgd x).differentiableAt) hgd0
  refine ⟨g 0, fun x => ?_⟩
  rw [← hconst x 0, hg, gibbsDensity, mul_assoc, ← Real.exp_add]
  simp

/-- **Uniqueness of the stationary density with zero flux.** In one dimension, let `U` and `ρ` be
`C²`. If `ρ` is stationary (`L*ρ = 0` everywhere) and its current vanishes at one point `x₀`
(a reflecting wall; the current of a stationary density is constant, so this is the same as zero
flux at infinity), then `ρ` is a constant multiple of `exp(−β U)`. -/
theorem eq_const_mul_gibbs_of_stationary {β : ℝ} (hβ : β ≠ 0) {U ρ : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hρ : ContDiff ℝ 2 ρ)
    (hstat : ∀ x, fokkerPlanckOp β U ρ x = 0) (x₀ : ℝ)
    (hflux : smoluchowskiCurrent β U ρ x₀ = 0) :
    ∃ c : ℝ, ∀ x, ρ x = c * gibbsDensity β U x := by
  have hdU : Differentiable ℝ (deriv U) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hU).2.2.differentiable (by norm_num)
  have hdρ : Differentiable ℝ (deriv ρ) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hρ).2.2.differentiable (by norm_num)
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hf : Differentiable ℝ (fun y => deriv U y * ρ y + β⁻¹ * deriv ρ y) :=
    (hdU.mul hρd).add (hdρ.const_mul _)
  have hconst := is_const_of_deriv_eq_zero hf hstat
  refine eq_const_mul_gibbs_of_current_eq_zero hβ (hU.differentiable (by norm_num)) hρd ?_
  intro x
  unfold smoluchowskiCurrent at hflux ⊢
  rw [hconst x x₀]
  exact hflux

/-- **Normalized stationary density.** Under the hypotheses of
`eq_const_mul_gibbs_of_stationary`, a stationary density of unit mass is the normalized Gibbs
density `exp(−β U) / Z` with partition function `Z = ∫ exp(−β U)`. -/
theorem eq_gibbs_div_partition_of_stationary {β : ℝ} (hβ : β ≠ 0) {U ρ : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hρ : ContDiff ℝ 2 ρ)
    (hstat : ∀ x, fokkerPlanckOp β U ρ x = 0) (x₀ : ℝ)
    (hflux : smoluchowskiCurrent β U ρ x₀ = 0) (hnorm : ∫ x, ρ x = 1) (x : ℝ) :
    ρ x = gibbsDensity β U x / ∫ y, gibbsDensity β U y := by
  obtain ⟨c, hc⟩ := eq_const_mul_gibbs_of_stationary hβ hU hρ hstat x₀ hflux
  have hZ : c * ∫ y, gibbsDensity β U y = 1 := by
    rw [← integral_const_mul, ← hnorm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hc y).symm)
  have hZ0 : (∫ y, gibbsDensity β U y) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hZ
    exact zero_ne_one hZ
  rw [eq_div_iff hZ0, hc x, mul_comm c, mul_assoc, hZ, mul_one]

/-- **Zero current on `ℝⁿ`.** For a differentiable potential on `ℝⁿ` and `β ≠ 0`, the Gibbs
density has zero probability current `−(ρ ∇U + β⁻¹ ∇ρ)` at every point. -/
theorem smoluchowskiCurrentEuclid_gibbs_eq_zero {n : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U) (r : EuclideanSpace ℝ (Fin n)) :
    smoluchowskiCurrentEuclid β U (gibbsDensityEuclid β U) r = 0 := by
  have hd := hasFDerivAt_gibbsDensityEuclid β (hU r)
  unfold smoluchowskiCurrentEuclid
  rw [hd.fderiv]
  ext v
  simp [gibbsDensityEuclid, smul_smul]
  field_simp
  ring

/-- **Stationarity on `ℝⁿ`.** For a differentiable potential on `ℝⁿ` and `β ≠ 0`, the Gibbs
density is stationary for the `n`-dimensional Fokker–Planck operator:
`∇ · (ρ ∇U + β⁻¹ ∇ρ) = 0` at every point. -/
theorem fokkerPlanckOpEuclid_gibbs_eq_zero {n : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U) (r : EuclideanSpace ℝ (Fin n)) :
    fokkerPlanckOpEuclid β U (gibbsDensityEuclid β U) r = 0 := by
  unfold fokkerPlanckOpEuclid
  have hzero : (fun s => gibbsDensityEuclid β U s • fderiv ℝ U s +
      β⁻¹ • fderiv ℝ (gibbsDensityEuclid β U) s) = fun _ => 0 := by
    funext s
    have := smoluchowskiCurrentEuclid_gibbs_eq_zero hβ hU s
    unfold smoluchowskiCurrentEuclid at this
    exact neg_eq_zero.1 this
  rw [hzero]
  simp

end Coelestis.Nonequilibrium
