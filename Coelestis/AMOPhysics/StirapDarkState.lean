import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# AM-38 · The instantaneous STIRAP dark eigenspace

A lossless three-level Λ system in the rotating-wave approximation at two-photon resonance,
with real pump and Stokes Rabi frequencies. The one-photon detuning may be nonzero. The
dark eigenvector is the normalized vector `(ΩS, 0, -ΩP)`; solving the three rows shows that
it spans the zero eigenspace. Positive Stokes-only and pump-only endpoints identify that
eigenspace with the initial and target levels, respectively. The characteristic polynomial
separates the zero root from the two bright roots whenever the pulses do not both vanish.
This is the instantaneous part of AM-19. Schrödinger evolution and its adiabatic limit
are outside this module.
-/

namespace Coelestis.AMOPhysics

open Matrix

/-- The Λ Hamiltonian in the ordered basis initial, excited, target, with `ħ = 1` and
excited-level energy `Δ` in the rotating frame. -/
noncomputable def stirapHamiltonian (Δ pump stokes : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (pump : ℂ) / 2, 0; (pump : ℂ) / 2, Δ, (stokes : ℂ) / 2; 0, (stokes : ℂ) / 2, 0]

/-- The real, normalized dark-state amplitudes, embedded in complex state space. -/
noncomputable def stirapDark (pump stokes : ℝ) : Fin 3 → ℂ :=
  ![((stokes / √(pump ^ 2 + stokes ^ 2) : ℝ) : ℂ), 0,
    ((-pump / √(pump ^ 2 + stokes ^ 2) : ℝ) : ℂ)]

/-- Nonzero total coupling gives a normalized dark vector with vanishing excited amplitude. -/
theorem stirap_dark_state (Δ pump stokes : ℝ) (hCoupling : 0 < pump ^ 2 + stokes ^ 2) :
    stirapHamiltonian Δ pump stokes *ᵥ stirapDark pump stokes = 0 ∧
    stirapDark pump stokes 1 = 0 ∧ ∑ i, Complex.normSq (stirapDark pump stokes i) = 1 := by
  refine ⟨?_, rfl, ?_⟩
  · ext i
    fin_cases i <;>
      simp [stirapHamiltonian, stirapDark, mulVec, dotProduct, Fin.sum_univ_three, Complex.ofReal_div]
    ring
  · simp [Fin.sum_univ_three, stirapDark, Complex.normSq_ofReal]
    rw [← add_div, Real.mul_self_sqrt hCoupling.le, ← sq, ← sq, add_comm]
    exact div_self hCoupling.ne'

/-- The isolated zero eigenspace consists of the complex multiples of the dark state. -/
theorem stirap_dark_kernel (Δ pump stokes : ℝ) (hCoupling : 0 < pump ^ 2 + stokes ^ 2)
    (v : Fin 3 → ℂ) :
    stirapHamiltonian Δ pump stokes *ᵥ v = 0 ↔ ∃ c : ℂ, v = c • stirapDark pump stokes := by
  have hn : (√(pump ^ 2 + stokes ^ 2) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hCoupling).ne'
  have hnC : (↑(√(pump ^ 2 + stokes ^ 2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  constructor
  · intro hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp [stirapHamiltonian, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    by_cases hs : stokes = 0
    · have hp : pump ≠ 0 := by intro hp; simp [hp, hs] at hCoupling
      have hpC : (pump : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
      have he : v 1 = 0 := h0.resolve_left hp
      have hi : v 0 = 0 := by
        simp [hs, he] at h1
        exact h1.resolve_left hp
      refine ⟨-(v 2 * (↑(√(pump ^ 2 + stokes ^ 2)) : ℂ) / (pump : ℂ)), ?_⟩
      ext i
      fin_cases i <;> simp [stirapDark, hs, he, hi]
      field_simp [hpC, hnC]
    · have hsC : (stokes : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      have he : v 1 = 0 := h2.resolve_left hs
      refine ⟨v 0 * (↑(√(pump ^ 2 + stokes ^ 2)) : ℂ) / (stokes : ℂ), ?_⟩
      ext i
      fin_cases i <;> simp [stirapDark, he] <;>
        field_simp [hsC, hnC]
      rw [he, mul_zero, add_zero] at h1
      linear_combination 2 * h1
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, (stirap_dark_state Δ pump stokes hCoupling).1, smul_zero]

/-- Stokes-only and pump-only endpoints identify the dark ray with the initial and target rays. -/
theorem stirap_dark_endpoints (pump stokes : ℝ) (hPump : 0 < pump) (hStokes : 0 < stokes) :
    stirapDark 0 stokes = ![1, 0, 0] ∧ stirapDark pump 0 = ![0, 0, -1] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [stirapDark, Real.sqrt_sq hPump.le, Real.sqrt_sq hStokes.le,
      hPump.ne', hStokes.ne']

/-- The characteristic factorization has a simple zero root when the total coupling is nonzero. -/
theorem stirap_characteristic (Δ pump stokes : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - stirapHamiltonian Δ pump stokes).det =
      z * (z ^ 2 - (Δ : ℂ) * z - ((pump : ℂ) ^ 2 + (stokes : ℂ) ^ 2) / 4) := by
  simp [Matrix.det_fin_three, stirapHamiltonian]
  ring

end Coelestis.AMOPhysics
