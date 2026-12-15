import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# MD-11 · Zwanzig free-energy perturbation identity, finite state space (proof)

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

Proof sketch: `⟨exp(−β ΔU)⟩₀ = Σ exp(−β U₁)/Z₀ = Z₁/Z₀`, and `exp(−β (F₁ − F₀)) = Z₁/Z₀`.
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

/-- The partition function is positive for every real `β` (FormalChem's `Z_pos` asks `0 < β`). -/
private theorem Z_pos_any (β : ℝ) (U : ι → ℝ) : 0 < Z β U :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- `exp(−β (F₁ − F₀)) = Z₁ / Z₀` for `β ≠ 0`. -/
private theorem exp_neg_beta_dF (β : ℝ) (hβ : β ≠ 0) (U₀ U₁ : ι → ℝ) :
    Real.exp (-β * (freeEnergy β U₁ - freeEnergy β U₀)) = Z β U₁ / Z β U₀ := by
  have h : -β * (freeEnergy β U₁ - freeEnergy β U₀) =
      Real.log (Z β U₁) - Real.log (Z β U₀) := by
    simp only [freeEnergy]; field_simp; ring
  rw [h, Real.exp_sub, Real.exp_log (Z_pos_any β U₁), Real.exp_log (Z_pos_any β U₀)]

omit [Nonempty ι] in
/-- `⟨A exp(−β ΔU)⟩₀ = (Σ exp(−β U₁) A) / Z₀`, any real `β`. -/
private theorem avg0_weighted (β : ℝ) (U₀ U₁ A : ι → ℝ) :
    boltzAvg β U₀ (fun x => A x * Real.exp (-β * (U₁ x - U₀ x))) =
      (∑ x, Real.exp (-(β * U₁ x)) * A x) / Z β U₀ := by
  simp only [boltzAvg, boltz, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : Real.exp (-(β * U₀ x)) * Real.exp (-β * (U₁ x - U₀ x)) = Real.exp (-(β * U₁ x)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(β * U₀ x)) / Z β U₀ * (A x * Real.exp (-β * (U₁ x - U₀ x)))
      = Real.exp (-(β * U₀ x)) * Real.exp (-β * (U₁ x - U₀ x)) * A x / Z β U₀ := by ring
    _ = _ := by rw [h]

omit [Nonempty ι] in
/-- `⟨exp(−β ΔU)⟩₀ = Z₁ / Z₀`, any real `β`. -/
private theorem avg0_exp (β : ℝ) (U₀ U₁ : ι → ℝ) :
    boltzAvg β U₀ (fun x => Real.exp (-β * (U₁ x - U₀ x))) = Z β U₁ / Z β U₀ := by
  have h := avg0_weighted β U₀ U₁ (fun _ => 1)
  simp only [one_mul, mul_one] at h
  rw [h]; rfl

/-- **Zwanzig's identity** (forward): `exp(−β (F₁ − F₀)) = ⟨exp(−β (U₁ − U₀))⟩₀`. -/
theorem zwanzig_forward (β : ℝ) (hβ : β ≠ 0) (U₀ U₁ : ι → ℝ) :
    Real.exp (-β * (freeEnergy β U₁ - freeEnergy β U₀)) =
      boltzAvg β U₀ (fun x => Real.exp (-β * (U₁ x - U₀ x))) := by
  rw [exp_neg_beta_dF β hβ, avg0_exp]

/-- **Zwanzig's identity** (reverse): `exp(β (F₁ − F₀)) = ⟨exp(β (U₁ − U₀))⟩₁`. -/
theorem zwanzig_reverse (β : ℝ) (hβ : β ≠ 0) (U₀ U₁ : ι → ℝ) :
    Real.exp (β * (freeEnergy β U₁ - freeEnergy β U₀)) =
      boltzAvg β U₁ (fun x => Real.exp (β * (U₁ x - U₀ x))) := by
  have h := zwanzig_forward β hβ U₁ U₀
  have e1 : -β * (freeEnergy β U₀ - freeEnergy β U₁) =
      β * (freeEnergy β U₁ - freeEnergy β U₀) := by ring
  have e2 : (fun x => Real.exp (-β * (U₀ x - U₁ x))) = fun x => Real.exp (β * (U₁ x - U₀ x)) := by
    funext x; congr 1; ring
  rwa [e1, e2] at h

/-- The free-energy difference from the reference ensemble alone:
`F₁ − F₀ = −(1/β) log ⟨exp(−β ΔU)⟩₀`. -/
theorem freeEnergy_sub_eq_neg_log_avg (β : ℝ) (hβ : β ≠ 0) (U₀ U₁ : ι → ℝ) :
    freeEnergy β U₁ - freeEnergy β U₀ =
      -(1 / β) * Real.log (boltzAvg β U₀ (fun x => Real.exp (-β * (U₁ x - U₀ x)))) := by
  rw [← zwanzig_forward β hβ, Real.log_exp]
  field_simp

/-- Jensen for the convex exponential under the Boltzmann weights: `exp ⟨f⟩ ≤ ⟨exp f⟩`. -/
private theorem exp_avg_le (β : ℝ) (U f : ι → ℝ) :
    Real.exp (boltzAvg β U f) ≤ boltzAvg β U (fun x => Real.exp (f x)) := by
  have hw0 : ∀ x ∈ (Finset.univ : Finset ι), 0 ≤ boltz β U x := fun x _ =>
    div_nonneg (Real.exp_pos _).le (Z_pos_any β U).le
  have hw1 : ∑ x ∈ (Finset.univ : Finset ι), boltz β U x = 1 := by
    simp only [boltz, ← Finset.sum_div]
    exact div_self (Z_pos_any β U).ne'
  have := convexOn_exp.map_sum_le hw0 hw1 (fun x _ => Set.mem_univ (f x))
  simpa [boltzAvg, smul_eq_mul] using this

/-- **Gibbs–Bogoliubov bound** (upper): `F₁ − F₀ ≤ ⟨U₁ − U₀⟩₀` for `β > 0`. -/
theorem gibbsBogoliubov_upper (β : ℝ) (hβ : 0 < β) (U₀ U₁ : ι → ℝ) :
    freeEnergy β U₁ - freeEnergy β U₀ ≤ boltzAvg β U₀ (fun x => U₁ x - U₀ x) := by
  have hJ := exp_avg_le β U₀ (fun x => -β * (U₁ x - U₀ x))
  rw [← zwanzig_forward β hβ.ne'] at hJ
  have hlin : boltzAvg β U₀ (fun x => -β * (U₁ x - U₀ x)) =
      -β * boltzAvg β U₀ (fun x => U₁ x - U₀ x) := by
    simp only [boltzAvg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hlin, Real.exp_le_exp] at hJ
  nlinarith

/-- **Gibbs–Bogoliubov bound** (lower): `⟨U₁ − U₀⟩₁ ≤ F₁ − F₀` for `β > 0`. -/
theorem gibbsBogoliubov_lower (β : ℝ) (hβ : 0 < β) (U₀ U₁ : ι → ℝ) :
    boltzAvg β U₁ (fun x => U₁ x - U₀ x) ≤ freeEnergy β U₁ - freeEnergy β U₀ := by
  have h := gibbsBogoliubov_upper β hβ U₁ U₀
  have e : boltzAvg β U₁ (fun x => U₀ x - U₁ x) = -boltzAvg β U₁ (fun x => U₁ x - U₀ x) := by
    simp only [boltzAvg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  linarith

/-- **Reweighting** of canonical averages from the reference ensemble, any real `β`:
`⟨A⟩₁ = ⟨A exp(−β ΔU)⟩₀ / ⟨exp(−β ΔU)⟩₀`. -/
theorem boltzAvg_reweight (β : ℝ) (U₀ U₁ A : ι → ℝ) :
    boltzAvg β U₁ A =
      boltzAvg β U₀ (fun x => A x * Real.exp (-β * (U₁ x - U₀ x))) /
        boltzAvg β U₀ (fun x => Real.exp (-β * (U₁ x - U₀ x))) := by
  rw [avg0_weighted, avg0_exp]
  have h0 := (Z_pos_any β U₀).ne'
  have h1 := (Z_pos_any β U₁).ne'
  simp only [boltzAvg, boltz, div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp

end Coelestis.ClassicalDynamics
