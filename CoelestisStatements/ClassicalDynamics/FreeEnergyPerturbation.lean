import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# MD-11 · Zwanzig free-energy perturbation identity, finite state space (statement)

A system has finitely many microstates `x` (a nonempty `Fintype`). A reference state 0 and a
target state 1 assign energies `U₀ x` and `U₁ x` to every microstate; `ΔU x = U₁ x − U₀ x` is
the perturbation. Both are canonical ensembles at the same inverse temperature `β`. The
partition function `Z β U = Σₓ exp(−β U x)`, the Boltzmann probabilities
`boltz β U x = exp(−β U x) / Z β U` and the Helmholtz free energy
`freeEnergy β U = −(1/β) log Z β U` are reused from FormalChem's BoltzmannGibbs (SM-01).
`boltzAvg β U A = Σₓ boltz β U x · A x` is the canonical average `⟨A⟩_U` of an observable.

Results (Zwanzig 1954, J. Chem. Phys. 22, 1420; finite-state form):

* `zwanzig_forward` (β ≠ 0): `exp(−β (F₁ − F₀)) = ⟨exp(−β ΔU)⟩₀`.
* `zwanzig_reverse` (β ≠ 0): `exp(β (F₁ − F₀)) = ⟨exp(β ΔU)⟩₁`.
* `freeEnergy_sub_eq_neg_log_avg` (β ≠ 0): `F₁ − F₀ = −(1/β) log ⟨exp(−β ΔU)⟩₀`.
* `gibbsBogoliubov_upper` (β > 0): `F₁ − F₀ ≤ ⟨ΔU⟩₀` (Jensen, Gibbs–Bogoliubov bound).
* `gibbsBogoliubov_lower` (β > 0): `⟨ΔU⟩₁ ≤ F₁ − F₀`.
* `boltzAvg_reweight` (any real β): `⟨A⟩₁ = ⟨A exp(−β ΔU)⟩₀ / ⟨exp(−β ΔU)⟩₀`.

Proof sketch (in `Coelestis/ClassicalDynamics/FreeEnergyPerturbation.lean`): `⟨exp(−β ΔU)⟩₀ = Σ exp(−β U₁)/Z₀ = Z₁/Z₀`, and `exp(−β (F₁ − F₀)) = Z₁/Z₀`.
The bounds follow from Jensen's inequality for the convex exponential and the monotonicity
of `exp`.

Not covered: continuous configuration spaces (integrability hypotheses needed; a separate entry),
the sampling (finite-sample) estimator and its bias or variance, different temperatures in the
two states, and quantum (operator) versions such as the Peierls–Bogoliubov inequality.
Catalogue id: MD-11.
-/

namespace Coelestis.ClassicalDynamics
open scoped BigOperators
open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Canonical average `⟨A⟩ = Σₓ p(x) A(x)` of an observable `A` in the Boltzmann distribution of
the energy `U` at inverse temperature `β`. -/
noncomputable def boltzAvg (β : ℝ) (U A : ι → ℝ) : ℝ :=
  ∑ x, boltz β U x * A x

/-- **Zwanzig's identity** (forward): `exp(−β (F₁ − F₀)) = ⟨exp(−β (U₁ − U₀))⟩₀`. -/
theorem zwanzig_forward (β : ℝ) (hβ : β ≠ 0) (U₀ U₁ : ι → ℝ) :
    Real.exp (-β * (freeEnergy β U₁ - freeEnergy β U₀)) =
      boltzAvg β U₀ (fun x => Real.exp (-β * (U₁ x - U₀ x))) := by
  sorry

/-- **Zwanzig's identity** (reverse): `exp(β (F₁ − F₀)) = ⟨exp(β (U₁ − U₀))⟩₁`. -/
theorem zwanzig_reverse (β : ℝ) (hβ : β ≠ 0) (U₀ U₁ : ι → ℝ) :
    Real.exp (β * (freeEnergy β U₁ - freeEnergy β U₀)) =
      boltzAvg β U₁ (fun x => Real.exp (β * (U₁ x - U₀ x))) := by
  sorry

/-- The free-energy difference from the reference ensemble alone:
`F₁ − F₀ = −(1/β) log ⟨exp(−β ΔU)⟩₀`. -/
theorem freeEnergy_sub_eq_neg_log_avg (β : ℝ) (hβ : β ≠ 0) (U₀ U₁ : ι → ℝ) :
    freeEnergy β U₁ - freeEnergy β U₀ =
      -(1 / β) * Real.log (boltzAvg β U₀ (fun x => Real.exp (-β * (U₁ x - U₀ x)))) := by
  sorry

/-- **Gibbs–Bogoliubov bound** (upper): `F₁ − F₀ ≤ ⟨U₁ − U₀⟩₀` for `β > 0`. -/
theorem gibbsBogoliubov_upper (β : ℝ) (hβ : 0 < β) (U₀ U₁ : ι → ℝ) :
    freeEnergy β U₁ - freeEnergy β U₀ ≤ boltzAvg β U₀ (fun x => U₁ x - U₀ x) := by
  sorry

/-- **Gibbs–Bogoliubov bound** (lower): `⟨U₁ − U₀⟩₁ ≤ F₁ − F₀` for `β > 0`. -/
theorem gibbsBogoliubov_lower (β : ℝ) (hβ : 0 < β) (U₀ U₁ : ι → ℝ) :
    boltzAvg β U₁ (fun x => U₁ x - U₀ x) ≤ freeEnergy β U₁ - freeEnergy β U₀ := by
  sorry

/-- **Reweighting** of canonical averages from the reference ensemble, any real `β`:
`⟨A⟩₁ = ⟨A exp(−β ΔU)⟩₀ / ⟨exp(−β ΔU)⟩₀`. -/
theorem boltzAvg_reweight (β : ℝ) (U₀ U₁ A : ι → ℝ) :
    boltzAvg β U₁ A =
      boltzAvg β U₀ (fun x => A x * Real.exp (-β * (U₁ x - U₀ x))) /
        boltzAvg β U₀ (fun x => Real.exp (-β * (U₁ x - U₀ x))) := by
  sorry

end Coelestis.ClassicalDynamics
