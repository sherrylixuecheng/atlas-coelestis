import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PT-17 · Becker–Döring steady-state flux on a finite cluster chain

**Theory.** In the Becker–Döring model clusters of size `n` grow by attaching one monomer
(rate coefficient `β n`) and shrink by losing one (`α (n+1)` from size `n+1`). The net flux from
size `n` to `n+1` is `J n = β n c n − α (n+1) c (n+1)`. With an equilibrium (detailed-balance)
distribution `f`, `β n f n = α (n+1) f (n+1)`, the flux becomes
`J n = β n f n (c n / f n − c (n+1) / f (n+1))`. In a steady state the flux is the same constant
`J` for every `n = 1, …, N−1`; with the Szilard boundary conditions `c 1 = f 1` (monomers at
their equilibrium value) and `c N = 0` (clusters removed at size `N`) the ratios telescope and

`J = 1 / ∑_{n=1}^{N−1} 1/(β n f n)`.

Conversely the profile `c n = f n · (∑_{k=n}^{N−1} 1/(β k f k)) / (∑_{k=1}^{N−1} 1/(β k f k))`
satisfies both boundary conditions and carries exactly this flux.

**Setting.** Finite chain of sizes `1, …, N` with `N ≥ 2`; real sequences indexed by `ℕ`.
Explicit hypotheses: positive attachment coefficients `β n` for `1 ≤ n < N`, positive
equilibrium densities `f n` for `1 ≤ n ≤ N`, detailed balance `β n f n = α (n+1) f (n+1)` on
`1 ≤ n < N`, constant flux on `1 ≤ n < N`, and the two boundary conditions.

**Version.** Exact algebra of the discrete steady state (no continuum limit).

**Proof sketch.** Divide the flux identity by `β n f n`, sum over `n ∈ [1, N)` and telescope
(`Finset.sum_Ico_sub`); the boundary conditions give `J · S = 1` with `S > 0`.

**Not covered.** The continuum (Zeldovich–Frenkel) approximation of the sum by a Gaussian
integral and the resulting Zeldovich factor (see `PhaseTransformations.BeckerDoring`), the
time-dependent Becker–Döring equations, transient nucleation, monomer depletion, and the
choice of `f` from a cluster free energy.

Catalogue id: PT-17 (extension of PT-06). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations

open Finset

/-- Net Becker–Döring flux from cluster size `n` to `n + 1`:
`β n c n − α (n+1) c (n+1)`. -/
def beckerDoringFlux (β α c : ℕ → ℝ) (n : ℕ) : ℝ :=
  β n * c n - α (n + 1) * c (n + 1)

/-- Total resistance `∑_{k=m}^{N−1} 1/(β k f k)` of the chain from size `m` to the sink `N`. -/
noncomputable def beckerDoringResistance (β f : ℕ → ℝ) (m N : ℕ) : ℝ :=
  ∑ k ∈ Ico m N, 1 / (β k * f k)

/-- Szilard steady-state profile
`c n = f n · (∑_{k=n}^{N−1} 1/(β k f k)) / (∑_{k=1}^{N−1} 1/(β k f k))`. -/
noncomputable def beckerDoringSteadyProfile (β f : ℕ → ℝ) (N n : ℕ) : ℝ :=
  f n * beckerDoringResistance β f n N / beckerDoringResistance β f 1 N

private theorem resistance_pos {β f : ℕ → ℝ} {N : ℕ} (hN : 1 < N)
    (hβ : ∀ n ∈ Ico 1 N, 0 < β n) (hf : ∀ n ∈ Icc 1 N, 0 < f n) :
    0 < beckerDoringResistance β f 1 N := by
  unfold beckerDoringResistance
  apply Finset.sum_pos
  · intro n hn
    have hn' : n ∈ Icc 1 N := by
      rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; omega
    exact one_div_pos.mpr (mul_pos (hβ n hn) (hf n hn'))
  · exact ⟨1, by rw [Finset.mem_Ico]; omega⟩

/-- **Becker–Döring steady flux.** Under detailed balance of `f`, constant flux `J` along the
chain `1, …, N` and the boundary conditions `c 1 = f 1`, `c N = 0`, the flux is
`J = 1 / ∑_{n=1}^{N−1} 1/(β n f n)`. -/
theorem beckerDoring_steady_flux {β α f c : ℕ → ℝ} {N : ℕ} {J : ℝ} (hN : 1 < N)
    (hβ : ∀ n ∈ Ico 1 N, 0 < β n) (hf : ∀ n ∈ Icc 1 N, 0 < f n)
    (hDetailed : ∀ n ∈ Ico 1 N, β n * f n = α (n + 1) * f (n + 1))
    (hSteady : ∀ n ∈ Ico 1 N, beckerDoringFlux β α c n = J)
    (hMonomer : c 1 = f 1) (hSink : c N = 0) :
    J = 1 / ∑ n ∈ Ico 1 N, 1 / (β n * f n) := by
  have hS := resistance_pos hN hβ hf
  unfold beckerDoringResistance at hS
  -- each term: J / (β f) = c n / f n − c (n+1) / f (n+1)
  have hterm : ∀ n ∈ Ico 1 N,
      J * (1 / (β n * f n)) = -(c (n + 1) / f (n + 1) - c n / f n) := by
    intro n hn
    have hn1 : n ∈ Icc 1 N := by rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; omega
    have hn2 : n + 1 ∈ Icc 1 N := by rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; omega
    have hb := hβ n hn
    have hfn := hf n hn1
    have hfn1 := hf (n + 1) hn2
    have hD := hDetailed n hn
    have hJ := hSteady n hn
    unfold beckerDoringFlux at hJ
    have hα : α (n + 1) = β n * f n / f (n + 1) := by
      field_simp; linarith
    rw [← hJ, hα]
    field_simp
    ring
  have hsum : J * ∑ n ∈ Ico 1 N, 1 / (β n * f n) = 1 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib,
      Finset.sum_Ico_sub (fun n => c n / f n) (le_of_lt hN), hMonomer, hSink,
      div_self (hf 1 (by rw [Finset.mem_Icc]; omega)).ne']
    ring
  field_simp
  linarith

/-- **Existence of the Szilard steady state.** The profile `beckerDoringSteadyProfile` meets
both boundary conditions and carries the constant flux `1 / ∑_{n=1}^{N−1} 1/(β n f n)` under
detailed balance. -/
theorem beckerDoring_steadyProfile {β α f : ℕ → ℝ} {N : ℕ} (hN : 1 < N)
    (hβ : ∀ n ∈ Ico 1 N, 0 < β n) (hf : ∀ n ∈ Icc 1 N, 0 < f n)
    (hDetailed : ∀ n ∈ Ico 1 N, β n * f n = α (n + 1) * f (n + 1)) :
    beckerDoringSteadyProfile β f N 1 = f 1 ∧ beckerDoringSteadyProfile β f N N = 0 ∧
      ∀ n ∈ Ico 1 N, beckerDoringFlux β α (beckerDoringSteadyProfile β f N) n =
        1 / ∑ k ∈ Ico 1 N, 1 / (β k * f k) := by
  have hS := resistance_pos hN hβ hf
  refine ⟨?_, ?_, ?_⟩
  · unfold beckerDoringSteadyProfile
    field_simp
  · simp [beckerDoringSteadyProfile, beckerDoringResistance]
  · intro n hn
    have hn1 : n ∈ Icc 1 N := by rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; omega
    have hn2 : n + 1 ∈ Icc 1 N := by rw [Finset.mem_Ico] at hn; rw [Finset.mem_Icc]; omega
    have hb := hβ n hn
    have hfn := hf n hn1
    have hfn1 := hf (n + 1) hn2
    have hD := hDetailed n hn
    have hlt : n < N := (Finset.mem_Ico.mp hn).2
    have hsplit : beckerDoringResistance β f n N =
        1 / (β n * f n) + beckerDoringResistance β f (n + 1) N := by
      unfold beckerDoringResistance
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hα : α (n + 1) = β n * f n / f (n + 1) := by
      field_simp; linarith
    unfold beckerDoringFlux beckerDoringSteadyProfile
    rw [hsplit, hα]
    change _ = 1 / beckerDoringResistance β f 1 N
    field_simp
    ring

end Coelestis.PhaseTransformations
