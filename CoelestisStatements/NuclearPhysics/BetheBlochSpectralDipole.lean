import CoelestisStatements.NuclearPhysics.BetheBlochBorn
import CoelestisStatements.Spectroscopy.TRKManyElectron
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# NP-20 · Spectrally normalized Bethe stopping in the Born dipole model

The longitudinal Born amplitude for a channel from the ground state is the linear dipole
amplitude. For `N` electrons its per-electron squared form factor is
`|i √(2mQ) ⟨n|∑ Xₖ|g⟩ / ħ|² / N`, with `Q = |q|²/(2m)`.
The same total dipole gives the TRK strengths. The finite-basis local Hamiltonian and the
canonical commutator on the ground vector and its position images give their sum `N`,
so dividing by `N` is consistent with the electron count in the mass prefactor.
The soft model uses a scalar Cartesian dipole response, as for a direction-independent
target response.

For the leading transverse dipole term put `t = Q_min/Q` and `b = β²`. The
small-recoil Coulomb-gauge dipole-current kernel becomes `b² (1-t) / (1-b*t)²`.
We integrate it both with a finite lower endpoint and over the standard extended interval
`[0,1]`. The latter gives `log (1/(1-b)) - b`, used in the mass-stopping identity.

The theorem uses a finite excited spectrum, the heavy-projectile kinematic lower limits,
dipole truncation, the scalar transverse dipole-current model with its upper recoil limit
extended to infinity, and the free-electron spin-zero hard kernel. The Hamiltonian hypotheses
are statewise rather than a finite matrix operator identity. The finite-(q) response,
the microscopic derivation of the transverse current reduction, the matching error for the
extended transverse integral, continuous ionization spectra and corrections to the
uncorrected Born model are outside this statement. The underlying dipole reduction is
described by Fano (1963) and reviewed in Ahlen (1979), Sec. III.C, Eqs. III.12–16
(<https://escholarship.org/uc/item/88j8m6qz>).

Catalogue id: NP-20, extending NP-20.8 using SP-06.13.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix Coelestis.Spectroscopy
open scoped BigOperators Interval

/-- Squared modulus of the linearized inelastic density amplitude, per target electron. -/
noncomputable def betheDipoleFormSq (mass ħ : ℝ) (electrons : ℕ) (dipole : ℂ) (Q : ℝ) : ℝ :=
  Complex.normSq (((Real.sqrt (2 * mass * Q) / ħ : ℝ) : ℂ) * Complex.I * dipole) / electrons

/-- The same dipole matrix element determines the Born form factor and the TRK strength. -/
theorem bethe_dipole_form_sq_eq_oscillator_strength {ι : Type*}
    (mass ħ : ℝ) (electrons : ℕ) (e : ι → ℝ) (D : Matrix ι ι ℂ) (g n : ι) (Q : ℝ)
    (hMass : 0 ≤ mass) (hPlanck : ħ ≠ 0) (hElectrons : electrons ≠ 0)
    (hQ : 0 ≤ Q) (hGap : e n ≠ e g) :
    betheDipoleFormSq mass ħ electrons (D n g) Q =
      (oscillatorStrength mass ħ e D g n / electrons) * Q / (e n - e g) := by
  sorry

/-- Per-electron strengths from the total dipole sum to one on the excited-channel subtype. -/
theorem bethe_spectral_weights_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (mass ħ : ℝ) (hMass : mass ≠ 0) (hPlanck : ħ ≠ 0)
    (e : ι → ℝ) (X P : κ → Matrix ι ι ℂ) (U W : Matrix ι ι ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hP : ∀ k, (P k).IsHermitian)
    (hU : ∀ k, U * X k = X k * U) (hW : ∀ k, W * X k = X k * W)
    (hHam : diagonal (fun n => (e n : ℂ)) =
      ∑ k, ((1 / (2 * mass) : ℝ) : ℂ) • (P k * P k) + U + W) (g : ι)
    (hCCR : ∀ k j i, ⁅X k, P j⁆ i g =
      (if k = j then Complex.I * ħ else 0) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ k j l i, (⁅X k, P j⁆ * X l) i g =
      (if k = j then Complex.I * ħ else 0) * X l i g) :
    ∑ n : {n : ι // n ≠ g},
        oscillatorStrength mass ħ e (∑ k, X k) g n / (Fintype.card κ : ℝ) = 1 := by
  sorry

/-- The transverse dipole-current kernel in `t = Q_min/Q`, with `b = β²`. -/
noncomputable def betheTransverseDipoleKernel (b t : ℝ) : ℝ :=
  b ^ 2 * (1 - t) / (1 - b * t) ^ 2

/-- The transverse dipole integral retains the finite-cutoff dependence through `s = Q_min/Q_max`.
The extended recoil interval corresponds to `s = 0`. -/
theorem bethe_transverse_dipole_integral_eq (b s : ℝ)
    (hB : 0 ≤ b) (hBlt : b < 1) (hS : 0 ≤ s) (hSle : s ≤ 1) :
    (∫ t in s..1, betheTransverseDipoleKernel b t) =
      Real.log (1 / (1 - b)) - 1 + Real.log (1 - b * s) + (1 - b) / (1 - b * s) := by
  sorry

/-- With the extended transverse interval, the same spectral data determine the dipole
response, its normalization and the mean excitation energy in the uncorrected stopping law. -/
theorem bethe_bloch_mass_stopping_of_spectral_dipole {ι κ V : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : ι → ℝ) (X P : κ → Matrix ι ι ℂ) (U W : Matrix ι ι ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hP : ∀ k, (P k).IsHermitian)
    (hU : ∀ k, U * X k = X k * U) (hW : ∀ k, W * X k = X k * W)
    (g : ι) (hGround : ∀ n, n ≠ g → e g < e n)
    (v : V) (K z A beta mass ħ transferMax cutoff : ℝ)
    (hv : v ≠ 0) (hMass : 0 < mass) (hPlanck : 0 < ħ)
    (hBeta : 0 < beta ∧ beta < 1)
    (hHam : diagonal (fun n => (e n : ℂ)) =
      ∑ k, ((1 / (2 * mass) : ℝ) : ℂ) • (P k * P k) + U + W)
    (hCCR : ∀ k j i, ⁅X k, P j⁆ i g =
      (if k = j then Complex.I * ħ else 0) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ k j l i, (⁅X k, P j⁆ * X l) i g =
      (if k = j then Complex.I * ħ else 0) * X l i g)
    (hCutoff : 0 < cutoff) (hRange : cutoff ≤ transferMax)
    (hSoftRange : ∀ n, n ≠ g → (e n - e g) ^ 2 / (2 * mass * ‖v‖ ^ 2) ≤ cutoff) :
    let D : Matrix ι ι ℂ := ∑ k, X k
    let energy := fun n : {n : ι // n ≠ g} => e n - e g
    let weight := fun n : {n : ι // n ≠ g} =>
      oscillatorStrength mass ħ e D g n / (Fintype.card κ : ℝ)
    let qMin := fun n => energy n ^ 2 / (2 * mass * ‖v‖ ^ 2)
    let prefactor := betheMassPrefactor K z (Fintype.card κ : ℝ) A beta
    (betheBornSoftLoss prefactor cutoff energy qMin
          (fun n => betheDipoleFormSq mass ħ (Fintype.card κ) (D n g)) +
        prefactor / 2 * (∫ t in (0 : ℝ)..1, betheTransverseDipoleKernel (beta ^ 2) t) +
        ∫ T in (0 : ℝ)..cutoff,
          T * (betheHardTransfer prefactor beta transferMax T - prefactor / 2 / T ^ 2)) +
      (∫ T in cutoff..transferMax, T * betheHardTransfer prefactor beta transferMax T) =
      prefactor * (Real.log (2 * mass * ‖v‖ ^ 2 * (1 / (1 - beta ^ 2)) * transferMax /
        betheMeanExcitation weight energy ^ 2) / 2 - beta ^ 2) := by
  sorry

end Coelestis.NuclearPhysics
