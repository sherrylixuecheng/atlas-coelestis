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
continuum. Catalogue id: DF-14. Draft author: Claude Opus 5.6. Unbuilt.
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
  unfold coupledHamiltonian Matrix.IsHermitian
  rw [conjTranspose_add, conjTranspose_sum, hH.eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [conjTranspose_smul, (hN i).eq, Complex.star_def, Complex.conj_ofReal]

private theorem trace_coupled (H0 : Matrix d d ℂ) (N : κ → Matrix d d ℂ) (v : κ → ℝ)
    (A : Matrix d d ℂ) :
    (trace (A * coupledHamiltonian H0 N v)).re =
      (trace (A * H0)).re + ∑ i, v i * (trace (A * N i)).re := by
  unfold coupledHamiltonian
  rw [mul_add, trace_add, Complex.add_re, Finset.mul_sum, trace_sum, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Equal expectation values of all coupled observables force equal Gibbs states. -/
theorem gibbsState_eq_of_expectations [Nonempty d] {H0 : Matrix d d ℂ}
    {N : κ → Matrix d d ℂ} (hH : H0.IsHermitian) (hN : ∀ i, (N i).IsHermitian) {β : ℝ}
    (hβ : 0 < β) (v v' : κ → ℝ)
    (hDensity : ∀ i,
      (trace ((gibbsState (coupledHamiltonian_isHermitian hH hN v) β).M.mat * N i)).re =
        (trace ((gibbsState (coupledHamiltonian_isHermitian hH hN v') β).M.mat * N i)).re) :
    gibbsState (coupledHamiltonian_isHermitian hH hN v') β =
      gibbsState (coupledHamiltonian_isHermitian hH hN v) β := by
  set hK := coupledHamiltonian_isHermitian hH hN v
  set hK' := coupledHamiltonian_isHermitian hH hN v'
  have hOwn := (freeEnergy_eq_iff hK hβ (gibbsState hK β)).mpr rfl
  have hOwn' := (freeEnergy_eq_iff hK' hβ (gibbsState hK' β)).mpr rfl
  have hCross := freeEnergy_le hK hβ (gibbsState hK' β)
  have hCross' := freeEnergy_le hK' hβ (gibbsState hK β)
  rw [trace_coupled] at hOwn hOwn' hCross hCross'
  have hSum : ∑ i, v i * (trace ((gibbsState hK' β).M.mat * N i)).re =
      ∑ i, v i * (trace ((gibbsState hK β).M.mat * N i)).re :=
    Finset.sum_congr rfl fun i _ => by rw [hDensity i]
  have hSum' : ∑ i, v' i * (trace ((gibbsState hK' β).M.mat * N i)).re =
      ∑ i, v' i * (trace ((gibbsState hK β).M.mat * N i)).re :=
    Finset.sum_congr rfl fun i _ => by rw [hDensity i]
  apply (freeEnergy_eq_iff hK hβ (gibbsState hK' β)).mp
  rw [trace_coupled]
  linarith

end Coelestis.DFT
