import CoelestisStatements.NuclearPhysics.BetheBlochSpectralDipole

/-!
# NP-20 · Transverse endpoint error in the finite-spectrum Born dipole model

Retain a finite recoil cutoff `Q_T` for the transverse dipole kernel, with
`Q_min,n ≤ Q_T ≤ cutoff` for each excited channel. The longitudinal stopping and
hard-transfer terms still match at `cutoff`. In the transverse coordinate `t = Q_min/Q`,
the channel starts at `s = Q_min/Q_T`. Extending the integration to zero adds the
oscillator-strength weighted integral on `[0,s]`. The oscillator strengths come from the
same dipole matrix as the longitudinal response. If all endpoints are at most `ρ`, normalization
and nonnegativity bound the added stopping by `(prefactor/2) b² ρ/(1-bρ)`, where `b = β²`.

This estimates only the endpoint extension in the scalar Coulomb-gauge dipole-current
model of `BetheBlochSpectralDipole`. It assumes that the given kernel applies on the finite
soft interval. The estimate does not quantify errors in the dipole reduction, hard-kernel
matching, or treatment of the ionization continuum. The separate transverse and hard
matching cutoffs correspond to the two boundaries in Ahlen, Sec. III.C, after Eq. III.14
(<https://escholarship.org/uc/item/88j8m6qz>).

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix Coelestis.Spectroscopy
open scoped BigOperators Interval

/-- The finite transverse integral and its nonnegative discarded tail sum to the extended
integral. Every endpoint at most `ρ` has tail bounded by `b² ρ/(1-bρ)`. -/
theorem bethe_transverse_dipole_tail (b s ρ : ℝ)
    (hB : 0 ≤ b) (hBlt : b < 1)
    (hS : 0 ≤ s) (hSrho : s ≤ ρ) (hRho : ρ ≤ 1) :
    let kernel := betheTransverseDipoleKernel b
    (∫ t in (0 : ℝ)..s, kernel t) + (∫ t in s..1, kernel t) =
        (∫ t in (0 : ℝ)..1, kernel t) ∧
      0 ≤ (∫ t in (0 : ℝ)..s, kernel t) ∧
      (∫ t in (0 : ℝ)..s, kernel t) ≤ b ^ 2 * ρ / (1 - b * ρ) := by
  sorry

/-- In the finite-spectrum model the conventional Bethe–Bloch expression exceeds the stopping
with a finite transverse recoil cutoff by exactly the weighted endpoint tails. -/
theorem bethe_bloch_mass_stopping_of_finite_transverse_dipole {ι κ V : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : ι → ℝ) (X P : κ → Matrix ι ι ℂ) (U W : Matrix ι ι ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hP : ∀ k, (P k).IsHermitian)
    (hU : ∀ k, U * X k = X k * U) (hW : ∀ k, W * X k = X k * W)
    (g : ι) (hGround : ∀ n, n ≠ g → e g < e n)
    (v : V) (K z A beta mass ħ transferMax cutoff transverseCutoff ρ : ℝ)
    (hv : v ≠ 0) (hMass : 0 < mass) (hPlanck : 0 < ħ)
    (hBeta : 0 < beta ∧ beta < 1) (hK : 0 ≤ K) (hA : 0 < A)
    (hHam : diagonal (fun n => (e n : ℂ)) =
      ∑ k, ((1 / (2 * mass) : ℝ) : ℂ) • (P k * P k) + U + W)
    (hCCR : ∀ k j i, ⁅X k, P j⁆ i g =
      (if k = j then Complex.I * ħ else 0) * (1 : Matrix ι ι ℂ) i g)
    (hCCRx : ∀ k j l i, (⁅X k, P j⁆ * X l) i g =
      (if k = j then Complex.I * ħ else 0) * X l i g)
    (hTransverse : 0 < transverseCutoff) (hMatch : transverseCutoff ≤ cutoff)
    (hRange : cutoff ≤ transferMax) (hRho : ρ ≤ 1)
    (hEndpoint : ∀ n, n ≠ g →
      (e n - e g) ^ 2 / (2 * mass * ‖v‖ ^ 2) / transverseCutoff ≤ ρ) :
    let D : Matrix ι ι ℂ := ∑ k, X k
    let energy := fun n : {n : ι // n ≠ g} => e n - e g
    let weight := fun n : {n : ι // n ≠ g} =>
      oscillatorStrength mass ħ e D g n / (Fintype.card κ : ℝ)
    let qMin := fun n => energy n ^ 2 / (2 * mass * ‖v‖ ^ 2)
    let endpoint := fun n => qMin n / transverseCutoff
    let prefactor := betheMassPrefactor K z (Fintype.card κ : ℝ) A beta
    let kernel := betheTransverseDipoleKernel (beta ^ 2)
    let finiteStopping :=
      (betheBornSoftLoss prefactor cutoff energy qMin
          (fun n => betheDipoleFormSq mass ħ (Fintype.card κ) (D n g)) +
        prefactor / 2 * ∑ n, weight n * (∫ t in endpoint n..1, kernel t) +
        ∫ T in (0 : ℝ)..cutoff,
          T * (betheHardTransfer prefactor beta transferMax T - prefactor / 2 / T ^ 2)) +
      (∫ T in cutoff..transferMax, T * betheHardTransfer prefactor beta transferMax T)
    let error := prefactor / 2 * ∑ n, weight n * (∫ t in (0 : ℝ)..endpoint n, kernel t)
    finiteStopping + error =
        prefactor * (Real.log (2 * mass * ‖v‖ ^ 2 * (1 / (1 - beta ^ 2)) * transferMax /
          betheMeanExcitation weight energy ^ 2) / 2 - beta ^ 2) ∧
      0 ≤ error ∧ error ≤ prefactor / 2 * ((beta ^ 2) ^ 2 * ρ / (1 - beta ^ 2 * ρ)) := by
  sorry

end Coelestis.NuclearPhysics
