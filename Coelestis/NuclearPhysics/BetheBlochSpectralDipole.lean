import Coelestis.NuclearPhysics.BetheBlochBorn
import Coelestis.Spectroscopy.TRKManyElectron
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

Catalogue id: NP-20, extending NP-20.8 using SP-06.13. Written by GPT-6.2 Sol medium.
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
  rw [betheDipoleFormSq, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_I, mul_one, Complex.normSq_ofReal, ← pow_two, div_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2 * mass * Q)]
  unfold oscillatorStrength
  have hElectronsReal : (electrons : ℝ) ≠ 0 := by exact_mod_cast hElectrons
  field_simp [hPlanck, hElectronsReal, sub_ne_zero.mpr hGap] <;> ring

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
  rw [← Finset.sum_div, ← Finset.sum_subtype (Finset.univ.erase g) (fun n => by simp)
    (fun n => oscillatorStrength mass ħ e (∑ k, X k) g n)]
  rw [trk_sum_rule_many_electron mass ħ hMass hPlanck e X P U W hX hP hU hW hHam g hCCR hCCRx]
  exact div_self (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card κ ≠ 0))

/-- The transverse dipole-current kernel in `t = Q_min/Q`, with `b = β²`. -/
noncomputable def betheTransverseDipoleKernel (b t : ℝ) : ℝ :=
  b ^ 2 * (1 - t) / (1 - b * t) ^ 2

/-- The transverse dipole integral retains the finite-cutoff dependence through `s = Q_min/Q_max`.
The extended recoil interval corresponds to `s = 0`. -/
theorem bethe_transverse_dipole_integral_eq (b s : ℝ)
    (hB : 0 ≤ b) (hBlt : b < 1) (hS : 0 ≤ s) (hSle : s ≤ 1) :
    (∫ t in s..1, betheTransverseDipoleKernel b t) =
      Real.log (1 / (1 - b)) - 1 + Real.log (1 - b * s) + (1 - b) / (1 - b * s) := by
  have hDenom (t : ℝ) (ht : t ∈ Set.uIcc s 1) : 0 < 1 - b * t := by
    rw [Set.uIcc_of_le hSle] at ht
    exact sub_pos.mpr ((mul_le_of_le_one_right hB ht.2).trans_lt hBlt)
  have hInt : IntervalIntegrable (betheTransverseDipoleKernel b) MeasureTheory.volume s 1 := by
    have hNum : Continuous (fun t : ℝ => b ^ 2 * (1 - t)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have hDen : Continuous (fun t : ℝ => (1 - b * t) ^ 2) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).pow 2
    exact (hNum.continuousOn.div hDen.continuousOn
      (fun t ht => pow_ne_zero 2 (hDenom t ht).ne')).intervalIntegrable
  let primitive := fun t : ℝ => -Real.log (1 - b * t) + (b - 1) * (1 - b * t)⁻¹
  have hDeriv (t : ℝ) (ht : t ∈ Set.uIcc s 1) :
      HasDerivAt primitive (betheTransverseDipoleKernel b t) t := by
    have hLin : HasDerivAt (fun x : ℝ => 1 - b * x) (-b) t := by
      have hMul : HasDerivAt (fun x : ℝ => b * x) b t := hasDerivAt_const_mul b
      simpa only [sub_eq_add_neg, Pi.neg_apply] using hMul.neg.const_add 1
    have hNe := (hDenom t ht).ne'
    convert (hLin.log hNe).neg.add ((hLin.inv hNe).const_mul (b - 1)) using 1
    unfold betheTransverseDipoleKernel
    field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
  have hAtOne : (b - 1) / (1 - b) = -1 := by
    field_simp [(sub_pos.mpr hBlt).ne'] <;> ring
  simp only [primitive, mul_one, ← div_eq_mul_inv]
  rw [hAtOne, Real.log_div one_ne_zero (sub_pos.mpr hBlt).ne', Real.log_one]
  ring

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
  intro D energy weight qMin prefactor
  have hWeightSum : ∑ n, weight n = 1 :=
    bethe_spectral_weights_sum mass ħ hMass.ne' hPlanck.ne' e X P U W hX hP hU hW
      hHam g hCCR hCCRx
  have hEnergy (n : {n : ι // n ≠ g}) : 0 < energy n := sub_pos.mpr (hGround n n.2)
  have hMin (n : {n : ι // n ≠ g}) := bethe_min_recoil_isLeast v mass (energy n) hv hMass
  have hDipole (n : {n : ι // n ≠ g}) (Q : ℝ) (hQ : Q ∈ Set.uIcc (qMin n) cutoff) :
      betheDipoleFormSq mass ħ (Fintype.card κ) (D n g) Q = weight n * Q / energy n := by
    have hOrdered : qMin n ≤ cutoff := hSoftRange n n.2
    rw [Set.uIcc_of_le hOrdered] at hQ
    have hMinNonneg : 0 ≤ qMin n := by
      dsimp only [qMin]
      positivity
    exact bethe_dipole_form_sq_eq_oscillator_strength mass ħ (Fintype.card κ) e D g n Q
      hMass.le hPlanck.ne' Fintype.card_ne_zero (hMinNonneg.trans hQ.1)
      (ne_of_gt (hGround n n.2))
  have hBetaSq : beta ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hBeta.2) (by linarith [hBeta.1] : 0 < 1 + beta)]
  have hTransverse : (∫ t in (0 : ℝ)..1, betheTransverseDipoleKernel (beta ^ 2) t) =
      Real.log (1 / (1 - beta ^ 2)) - beta ^ 2 := by
    have h := bethe_transverse_dipole_integral_eq (beta ^ 2) 0 (sq_nonneg _) hBetaSq le_rfl zero_le_one
    simp only [mul_zero, sub_zero, Real.log_one, add_zero, div_one] at h
    linarith
  rw [hTransverse]
  exact bethe_bloch_mass_stopping_of_born_dipole weight energy qMin
    (fun n => betheDipoleFormSq mass ħ (Fintype.card κ) (D n g)) v
    K z (Fintype.card κ : ℝ) A beta mass (1 / (1 - beta ^ 2)) transferMax cutoff
    hWeightSum hEnergy hv hMass (one_div_pos.mpr (sub_pos.mpr hBetaSq)) hCutoff hRange hMin hDipole

end Coelestis.NuclearPhysics
