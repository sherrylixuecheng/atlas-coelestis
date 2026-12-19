import QM.Finite.GibbsVariational
import Mathlib.Tactic.Ring

/-!
# DF-26 · Finite grand-canonical Gibbs variational principle

For a finite nonempty Fock-space truncation let `H` and `N` be
Hermitian energy and particle-number operators. The same trace-one
density-operator domain includes all particle-number sectors. At fixed
chemical potential `μ` the proof applies the quantum Gibbs variational
principle to `H − μN` and expands the expectation by trace linearity.
There is no thermodynamic-limit or density-potential claim here.
-/
namespace Coelestis.DFT

open QM.Finite Matrix

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- The grand potential of any finite density matrix, with no prescribed mean particle number. -/
noncomputable def grandTrial (H N : Matrix d d ℂ) (μ β : ℝ) (ρ : MState d) : ℝ :=
  (trace (ρ.M.mat * H)).re - μ * (trace (ρ.M.mat * N)).re - β⁻¹ * Sᵥₙ ρ

/-- The Gibbs state of the chemical-potential-shifted Hamiltonian uniquely
minimizes the grand potential over the full density-operator domain. -/
theorem grand_variational (H N : Matrix d d ℂ) (μ : ℝ)
    (hH : H.IsHermitian) (hN : N.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    let K := H - (μ : ℂ) • N
    let hK : K.IsHermitian := hH.sub (hN.smul (by simp [IsSelfAdjoint]))
    ∀ ρ : MState d, freeEnergy K β ≤ grandTrial H N μ β ρ ∧
      (grandTrial H N μ β ρ = freeEnergy K β ↔ ρ = gibbsState hK β) := by
  dsimp only
  intro ρ
  have hK : (H - (μ : ℂ) • N).IsHermitian := hH.sub (hN.smul (by simp [IsSelfAdjoint]))
  have hTrial : grandTrial H N μ β ρ =
      (trace (ρ.M.mat * (H - (μ : ℂ) • N))).re - β⁻¹ * Sᵥₙ ρ := by
    simp [grandTrial, mul_sub, trace_sub, trace_smul, Complex.mul_re]
  rw [hTrial]
  exact ⟨freeEnergy_le hK hβ ρ, freeEnergy_eq_iff hK hβ ρ⟩

/-- Two sharp-number states with different sector labels change their relative
weight with chemical potential, even if they have the same energy. -/
theorem grand_relative_weight (Ei Ej μ β : ℝ) (Ni Nj : ℕ) :
    Real.exp (-β * (Ei - μ * Ni)) / Real.exp (-β * (Ej - μ * Nj)) =
      Real.exp (-β * (Ei - Ej) + β * μ * ((Ni : ℝ) - Nj)) := by
  rw [← Real.exp_sub]
  congr 1
  ring

end Coelestis.DFT
