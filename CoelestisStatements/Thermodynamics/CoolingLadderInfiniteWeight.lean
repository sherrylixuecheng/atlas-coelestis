import CoelestisStatements.Thermodynamics.CoolingLadderSwapWitness

/-!
# TH-35 · Integer-ladder weight states with infinite support

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4
(assumption (iv): the weight state is arbitrary; Supplementary Result 1).

Round 11 (`CoolingLadderWeight`) proved the counting floor for the integer-ladder weight
`U = Σ_{d ∈ D} V_d ⊗ Δ_d` with exact energy conservation, for finitely supported weight states;
round 12 (`CoolingLadderSwapWitness`) scaled it to unnormalised finitely supported states
(`mo_ladder_floor_unnormalised`, `t · L ≤ final`). This module removes the finite support.

**Weight state.** `ρ : ℤ → ℤ → ℂ`, with every finite principal submatrix positive semidefinite
(`hPSD`), diagonal summing to one (`hTr : HasSum (fun k => ρ k k) 1`), and summable on the
diagonals `k ↦ ρ_{k, k+d−d'}` for `d, d' ∈ D` (`hDiag`; in `ℂ` summable means absolutely summable).

**Output.** The reduced system–bath output is defined through the round-11 kernel
`Tr_W(U (M ⊗ ρ) U†) = Σ_{d,d' ∈ D} c_{dd'} V_d M V_{d'}†` with `c_{dd'} = Σ_k ρ_{k, k+(d−d')}`
(`moLadderOutputInf`, `moLadderCoeffInf`). Two facts justify this definition:
* `mo_ladder_output_inf_extend` (consistency): for a finitely supported state extended by zero to
  `ℤ` (`moLadderExtend`), it equals the round-11 partial trace.
* `mo_ladder_output_inf_tendsto`: it is the limit of the outputs of the truncations `ρ_L` of `ρ`
  to rungs `[−L, L]`, because `c_{dd'}(ρ_L) → c_{dd'}(ρ)` (finitely many `d, d'`).

**Results.** `mo_ladder_floor_infinite`: the round-11 floor `L ≤ final excited population` for
every such state, from `t_L · L ≤ final_L` (`mo_ladder_floor_unnormalised`) with `t_L = Tr ρ_L → 1`, by
`le_of_tendsto_of_tendsto`. `mo_ladder_final_temperature_infinite`: the final-temperature bound.

Not covered: deriving `hDiag` from `hPSD` and `hTr` (it follows from `|ρ_{kk'}| ≤ (ρ_kk + ρ_k'k')/2`,
not formalised here); the real-line weight. The truncation argument is our own.

Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset Filter Topology
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

section LadderInfinite

/-- Kernel coefficient of an infinitely supported weight state, `c_{dd'} = Σ_k ρ_{k, k+(d−d')}`. -/
noncomputable def moLadderCoeffInf (ρ : ℤ → ℤ → ℂ) (d d' : ℤ) : ℂ :=
  ∑' k, ρ k (k + (d - d'))

/-- Reduced output for an infinitely supported weight state, via the round-11 kernel:
`Σ_{d,d' ∈ D} c_{dd'} V_d M V_{d'}†`. -/
noncomputable def moLadderOutputInf {Y : Type*} [Fintype Y] (D : Finset ℤ)
    (V : ℤ → Matrix Y Y ℂ) (ρ : ℤ → ℤ → ℂ) (M : Matrix Y Y ℂ) : Matrix Y Y ℂ :=
  ∑ d ∈ D, ∑ d' ∈ D, moLadderCoeffInf ρ d d' • (V d * M * (V d')ᴴ)

/-- Principal submatrix of `ρ` on a finite set of rungs. -/
def moLadderTrunc (ρ : ℤ → ℤ → ℂ) (s : Finset ℤ) : Matrix s s ℂ :=
  Matrix.of fun k k' => ρ k k'

/-- Rungs `[−L, L]`. -/
def moRungs (L : ℕ) : Finset ℤ := Finset.Icc (-(L : ℤ)) L

/-- Window of reachable rungs from `[−L, L]`. -/
def moLadderWindow (D : Finset ℤ) (L : ℕ) : Finset ℤ :=
  (moRungs L ×ˢ D).image fun p => p.1 + p.2

/-- A finitely supported weight state on positions `pos`, extended by zero to `ℤ`. -/
noncomputable def moLadderExtend {K : Type*} [Fintype K] (pos : K → ℤ) (ρW : Matrix K K ℂ) :
    ℤ → ℤ → ℂ :=
  fun n n' => ∑ k, ∑ k', if pos k = n ∧ pos k' = n' then ρW k k' else 0

/-- The trace of a positive semidefinite matrix is real. -/
theorem mo_trace_re_of_psd {K : Type*} [Fintype K] {A : Matrix K K ℂ} (hA : A.PosSemidef) :
    Matrix.trace A = (((Matrix.trace A).re : ℝ) : ℂ) := by
  sorry

/-- Finite kernel coefficient of the truncation as a sum along a diagonal. -/
theorem mo_ladder_trunc_coeff (ρ : ℤ → ℤ → ℂ) (s : Finset ℤ) (d d' : ℤ) :
    (∑ k : s, ∑ k' : s, if (k : ℤ) + d = (k' : ℤ) + d' then moLadderTrunc ρ s k k' else 0) =
      ∑ k ∈ s.filter (fun k => k + (d - d') ∈ s), ρ k (k + (d - d')) := by
  sorry

theorem mo_rungs_tendsto : Tendsto moRungs atTop atTop := by
  sorry

theorem mo_rungs_filter_tendsto (e : ℤ) :
    Tendsto (fun L : ℕ => (moRungs L).filter (fun k => k + e ∈ moRungs L)) atTop atTop := by
  sorry

/-- Convergence of the truncated kernel coefficients: `c_{dd'}(ρ_L) → c_{dd'}(ρ)`. -/
theorem mo_ladder_trunc_coeff_tendsto (ρ : ℤ → ℤ → ℂ) (d d' : ℤ)
    (hsum : Summable fun k => ρ k (k + (d - d'))) :
    Tendsto (fun L : ℕ => ∑ k : moRungs L, ∑ k' : moRungs L,
        if (k : ℤ) + d = (k' : ℤ) + d' then moLadderTrunc ρ (moRungs L) k k' else 0)
      atTop (𝓝 (moLadderCoeffInf ρ d d')) := by
  sorry

/-- The trace of the truncation tends to `1`. -/
theorem mo_ladder_trunc_trace_tendsto (ρ : ℤ → ℤ → ℂ) (hTr : HasSum (fun k => ρ k k) 1) :
    Tendsto (fun L : ℕ => (Matrix.trace (moLadderTrunc ρ (moRungs L))).re) atTop (𝓝 1) := by
  sorry

theorem mo_ladder_output_inf_tendsto {Y : Type*} [Fintype Y] (D : Finset ℤ)
    (V : ℤ → Matrix Y Y ℂ) (ρ : ℤ → ℤ → ℂ) (M : Matrix Y Y ℂ)
    (hDiag : ∀ d ∈ D, ∀ d' ∈ D, Summable fun k => ρ k (k + (d - d'))) :
    Tendsto (fun L : ℕ => ∑ d ∈ D, ∑ d' ∈ D, (∑ k : moRungs L, ∑ k' : moRungs L,
        if (k : ℤ) + d = (k' : ℤ) + d' then moLadderTrunc ρ (moRungs L) k k' else 0) •
          (V d * M * (V d')ᴴ)) atTop (𝓝 (moLadderOutputInf D V ρ M)) := by
  sorry

theorem mo_quantum_excited_continuous {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] (G : Finset σ) : Continuous (moQuantumExcited (ι := ι) G) := by
  sorry

/-- **Consistency with round 11.** For a finitely supported weight state extended by zero to `ℤ`,
the kernel coefficient is the round-11 coefficient. -/
theorem mo_ladder_coeff_extend {K : Type*} [Fintype K] (pos : K → ℤ)
    (hinj : Function.Injective pos) (ρW : Matrix K K ℂ) (d d' : ℤ) :
    moLadderCoeffInf (moLadderExtend pos ρW) d d' =
      ∑ k, ∑ k', if pos k + d = pos k' + d' then ρW k k' else 0 := by
  sorry

/-- **Consistency with round 11.** For a finitely supported weight state extended by zero, the
infinite-support output equals the round-11 partial trace. -/
theorem mo_ladder_output_inf_extend {Y K : Type*} [Fintype Y] [Fintype K] [DecidableEq K]
    (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ) (S : Finset ℤ) (pos : K → ℤ)
    (hinj : Function.Injective pos) (hS : ∀ k, ∀ d ∈ D, pos k + d ∈ S) (ρW : Matrix K K ℂ)
    (M : Matrix Y Y ℂ) :
    moLadderOutputInf D V (moLadderExtend pos ρW) M =
      moPartialTrace (moLadderRestrict (moLadderOp D V) S pos * (M ⊗ₖ ρW) *
        (moLadderRestrict (moLadderOp D V) S pos)ᴴ) := by
  sorry

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- **Counting floor for infinitely supported weight states on the integer ladder.** For a
weight state `ρ` on `ℤ` with every finite principal submatrix positive semidefinite, diagonal
summing to `1` and summable diagonals `k ↦ ρ_{k,k+d−d'}` (`d, d' ∈ D`), the final excited
population of the infinite-support output is at least the round-11 floor. -/
theorem mo_ladder_floor_infinite [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℤ) (V : ℤ → Matrix (σ × ι) (σ × ι) ℂ)
    (εW : ℝ) (ρ : ℤ → ℤ → ℂ)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -(d * εW))
    (hDw : ∀ d ∈ D, -(d * εW) ≤ w)
    (hPSD : ∀ s : Finset ℤ, (moLadderTrunc ρ s).PosSemidef)
    (hTr : HasSum (fun k => ρ k k) 1)
    (hDiag : ∀ d ∈ D, ∀ d' ∈ D, Summable fun k => ρ k (k + (d - d')))
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moLadderOutputInf D V ρ (ρS ⊗ₖ moBathGibbs β E)) := by
  sorry

/-- Final-temperature bound for infinitely supported weight states on the integer ladder. -/
theorem mo_ladder_final_temperature_infinite [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℤ) (V : ℤ → Matrix (σ × ι) (σ × ι) ℂ)
    (εW : ℝ) (ρ : ℤ → ℤ → ℂ)
    {β Δ J w X lamMin T' : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -(d * εW))
    (hDw : ∀ d ∈ D, -(d * εW) ≤ w)
    (hPSD : ∀ s : Finset ℤ, (moLadderTrunc ρ s).PosSemidef)
    (hTr : HasSum (fun k => ρ k k) 1)
    (hDiag : ∀ d ∈ D, ∀ d' ∈ D, Summable fun k => ρ k (k + (d - d')))
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G (moLadderOutputInf D V ρ (ρS ⊗ₖ moBathGibbs β E)) =
      moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' := by
  sorry

end LadderInfinite

end Coelestis.Thermodynamics
