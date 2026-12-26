import Coelestis.Thermodynamics.CarnotCyclicEngine

/-! TH-10 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

open Matrix MState QM.Finite Coelestis.Nonequilibrium

/-- The trivial process does nothing. -/
private theorem uConj_one {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    (1 : 𝐔[d]) ◃ ρ = ρ := by
  ext1
  simp [MState.uConj]

/-- Non-vacuity: the idle cycle `U = 1` keeps the entropy of any working system. -/
example {dS dR : Type*} [Fintype dS] [DecidableEq dS] [Fintype dR] [DecidableEq dR]
    (ρ : MState dS) (σ : MState dR) :
    Sᵥₙ ((1 : 𝐔[dS × dR]) ◃ (ρ ⊗ᴹ σ)).traceRight ≤ Sᵥₙ ρ := by
  simp [uConj_one]

/-- Known answer: a reversible engine between `T_C = 1` and `T_H = 2` saturates the bound. -/
example : 1 - (2 : ℝ) / 4 ≤ 1 - 1 / 2 :=
  (carnot_bound_iff_clausius 4 2 1 2).mpr (by norm_num)

end Coelestis.Thermodynamics
