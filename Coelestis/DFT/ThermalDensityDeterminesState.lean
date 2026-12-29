import QM.Finite.GibbsVariational

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.Ring

/-!
# DF-14 · The grand-canonical density determines the finite Gibbs state

On a finite-dimensional space let `H0` and the observables `N i` be Hermitian. For real
coefficients `v` set `K v = H0 + Σ v_i N_i`; for a lattice Fock space the `N i` are site
occupations and `v` is the site potential minus the chemical potential. At fixed `β > 0`, if the
Gibbs states of `K v` and `K v'` have the same expectation values of all `N i`, the two Gibbs
states are equal. This is the first step of Mermin's argument, with the particle number free.

Proof sketch: the difference of the two free-energy functionals depends on the state only through
the expectation values, so each Gibbs state attains the other minimum, and the Gibbs state is the
unique minimizer. Not covered here: recovery of `v` from the state (it needs the matrix
logarithm and linear independence of `1, N i`), existence of `v` for a given density, and the
continuum. Catalogue id: DF-14. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open QM.Finite Matrix

variable {d κ : Type*} [Fintype d] [DecidableEq d] [Fintype κ]

/-- Reference operator plus a linear combination of observables. -/
noncomputable def coupledHamiltonian (H0 : Matrix d d ℂ) (N : κ → Matrix d d ℂ) (v : κ → ℝ) :
    Matrix d d ℂ :=
  H0 + ∑ i, (v i : ℂ) • N i

/-- The coupled operator is Hermitian. -/
theorem coupledHamiltonian_isHermitian {H0 : Matrix d d ℂ} {N : κ → Matrix d d ℂ}
    (hH : H0.IsHermitian) (hN : ∀ i, (N i).IsHermitian) (v : κ → ℝ) :
    (coupledHamiltonian H0 N v).IsHermitian := by
  apply hH.add
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using ((hN i).smul (show IsSelfAdjoint (v i : ℂ) by
    unfold IsSelfAdjoint
    simp)).eq

/-- Equal expectation values of all coupled observables force equal Gibbs states. -/
theorem gibbsState_eq_of_expectations [Nonempty d] {H0 : Matrix d d ℂ}
    {N : κ → Matrix d d ℂ} (hH : H0.IsHermitian) (hN : ∀ i, (N i).IsHermitian) {β : ℝ}
    (hβ : 0 < β) (v v' : κ → ℝ)
    (hDensity : ∀ i,
      (trace ((gibbsState (coupledHamiltonian_isHermitian hH hN v) β).M.mat * N i)).re =
        (trace ((gibbsState (coupledHamiltonian_isHermitian hH hN v') β).M.mat * N i)).re) :
    gibbsState (coupledHamiltonian_isHermitian hH hN v') β =
      gibbsState (coupledHamiltonian_isHermitian hH hN v) β := by
  let X := gibbsState (coupledHamiltonian_isHermitian hH hN v) β
  let Y := gibbsState (coupledHamiltonian_isHermitian hH hN v') β
  let K := coupledHamiltonian H0 N v
  let K' := coupledHamiltonian H0 N v'
  let value (ρ : MState d) (A : Matrix d d ℂ) :=
    (trace (ρ.M.mat * A)).re - β⁻¹ * Sᵥₙ ρ
  have hEnergy (ρ : MState d) (u : κ → ℝ) :
      (trace (ρ.M.mat * coupledHamiltonian H0 N u)).re =
        (trace (ρ.M.mat * H0)).re + ∑ i, u i * (trace (ρ.M.mat * N i)).re := by
    simp [coupledHamiltonian, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, trace_add,
      trace_sum, trace_smul, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]
  have hShift : value X K - value X K' = value Y K - value Y K' := by
    dsimp [value, K, K']
    rw [hEnergy, hEnergy, hEnergy, hEnergy]
    change ∀ i, (trace (X.M.mat * N i)).re = (trace (Y.M.mat * N i)).re at hDensity
    simp only [hDensity]
    ring
  have hX : value X K = freeEnergy K β :=
    freeEnergy_gibbsState (coupledHamiltonian_isHermitian hH hN v) hβ
  have hY : value Y K' = freeEnergy K' β :=
    freeEnergy_gibbsState (coupledHamiltonian_isHermitian hH hN v') hβ
  have hBoundX : freeEnergy K' β ≤ value X K' :=
    freeEnergy_le (coupledHamiltonian_isHermitian hH hN v') hβ X
  have hBoundY : freeEnergy K β ≤ value Y K :=
    freeEnergy_le (coupledHamiltonian_isHermitian hH hN v) hβ Y
  apply (freeEnergy_eq_iff (coupledHamiltonian_isHermitian hH hN v) hβ Y).mp
  change value Y K = freeEnergy K β
  linarith only [hX, hY, hBoundX, hBoundY, hShift]

end Coelestis.DFT
