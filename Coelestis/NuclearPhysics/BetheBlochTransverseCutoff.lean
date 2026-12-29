import Coelestis.NuclearPhysics.BetheBlochSpectralDipole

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
  intro kernel
  have hContinuous : ContinuousOn kernel (Set.Icc (0 : ℝ) 1) := by
    have hNum : Continuous (fun t : ℝ => b ^ 2 * (1 - t)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have hDen : Continuous (fun t : ℝ => (1 - b * t) ^ 2) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).pow 2
    exact hNum.continuousOn.div hDen.continuousOn (fun t ht =>
      pow_ne_zero 2 (sub_pos.mpr ((mul_le_of_le_one_right hB ht.2).trans_lt hBlt)).ne')
  have hSle := hSrho.trans hRho
  have hFirst : IntervalIntegrable kernel MeasureTheory.volume 0 s :=
    ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le hS]
      exact hContinuous.mono fun t ht => ⟨ht.1, ht.2.trans hSle⟩
  have hSecond : IntervalIntegrable kernel MeasureTheory.volume s 1 :=
    ContinuousOn.intervalIntegrable <| by
      rw [Set.uIcc_of_le hSle]
      exact hContinuous.mono fun t ht => ⟨hS.trans ht.1, ht.2⟩
  refine ⟨intervalIntegral.integral_add_adjacent_intervals hFirst hSecond, ?_, ?_⟩
  · apply intervalIntegral.integral_nonneg hS
    intro t ht
    have hOne : 1 - t ≥ 0 := sub_nonneg.mpr (ht.2.trans hSle)
    unfold kernel betheTransverseDipoleKernel
    positivity
  have hDenomRho : 0 < 1 - b * ρ :=
    sub_pos.mpr ((mul_le_of_le_one_right hB hRho).trans_lt hBlt)
  have hBound : (∫ t in (0 : ℝ)..s, kernel t) ≤
      ∫ _ in (0 : ℝ)..s, b ^ 2 / (1 - b * ρ) := by
    refine intervalIntegral.integral_mono_on hS hFirst
      (continuous_const.intervalIntegrable 0 s) (fun t ht => ?_)
    have hDenomLe : 1 - b * ρ ≤ 1 - b * t :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (ht.2.trans hSrho) hB) _
    have hDenom : 0 < 1 - b * t := hDenomRho.trans_le hDenomLe
    have hNumerator : 1 - t ≤ 1 - b * t :=
      sub_le_sub_left (mul_le_of_le_one_left ht.1 hBlt.le) _
    calc
      kernel t ≤ b ^ 2 * (1 - b * t) / (1 - b * t) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNumerator (sq_nonneg _))
          (sq_nonneg _)
      _ = b ^ 2 / (1 - b * t) := by
        field_simp [hDenom.ne'] <;> ring
      _ ≤ b ^ 2 / (1 - b * ρ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hDenomRho hDenomLe
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hBound
  calc
    _ ≤ s * (b ^ 2 / (1 - b * ρ)) := hBound
    _ ≤ ρ * (b ^ 2 / (1 - b * ρ)) :=
      mul_le_mul_of_nonneg_right hSrho (div_nonneg (sq_nonneg _) hDenomRho.le)
    _ = _ := by ring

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
  intro D energy weight qMin endpoint prefactor kernel finiteStopping error
  have hWeightSum : ∑ n, weight n = 1 :=
    bethe_spectral_weights_sum mass ħ hMass.ne' hPlanck.ne' e X P U W hX hP hU hW
      hHam g hCCR hCCRx
  have hWeightNonneg (n : {n : ι // n ≠ g}) : 0 ≤ weight n := by
    have hGap : 0 < e n - e g := sub_pos.mpr (hGround n n.2)
    unfold weight oscillatorStrength
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by positivity) hGap.le) (Complex.normSq_nonneg _))
      (Nat.cast_nonneg _)
  have hPrefactor : 0 ≤ prefactor / 2 := by
    unfold prefactor betheMassPrefactor
    positivity
  have hBetaSq : beta ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hBeta.2) (by linarith [hBeta.1] : 0 < 1 + beta)]
  have hTail (n : {n : ι // n ≠ g}) :=
    bethe_transverse_dipole_tail (beta ^ 2) (endpoint n) ρ
      (sq_nonneg _) hBetaSq (by unfold endpoint qMin; positivity) (hEndpoint n n.2) hRho
  have hSoftRange (n : ι) (hn : n ≠ g) :
      (e n - e g) ^ 2 / (2 * mass * ‖v‖ ^ 2) ≤ cutoff := by
    have hChannel := (hEndpoint n hn).trans hRho
    have hQ := (div_le_iff₀ hTransverse).mp hChannel
    rw [one_mul] at hQ
    exact hQ.trans hMatch
  have hExtended := bethe_bloch_mass_stopping_of_spectral_dipole e X P U W
    hX hP hU hW g hGround v K z A beta mass ħ transferMax cutoff hv hMass hPlanck hBeta
    hHam hCCR hCCRx (hTransverse.trans_le hMatch) hRange hSoftRange
  have hCombine :
      (∑ n, weight n * (∫ t in endpoint n..1, kernel t)) +
        (∑ n, weight n * (∫ t in (0 : ℝ)..endpoint n, kernel t)) =
        (∫ t in (0 : ℝ)..1, kernel t) := by
    calc
      _ = ∑ n, weight n * (∫ t in (0 : ℝ)..1, kernel t) := by
        rw [add_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n _
        rw [← mul_add, (hTail n).1]
      _ = _ := by rw [← Finset.sum_mul, hWeightSum, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have hScaled := congrArg (fun x => prefactor / 2 * x) hCombine
    simp only [mul_add] at hScaled
    dsimp only at hExtended
    dsimp only [finiteStopping, error]
    linear_combination hExtended + hScaled
  · exact mul_nonneg hPrefactor
      (Finset.sum_nonneg fun n _ => mul_nonneg (hWeightNonneg n) (hTail n).2.1)
  · apply mul_le_mul_of_nonneg_left _ hPrefactor
    calc
      _ ≤ ∑ n, weight n * ((beta ^ 2) ^ 2 * ρ / (1 - beta ^ 2 * ρ)) :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hTail n).2.2 (hWeightNonneg n)
      _ = _ := by rw [← Finset.sum_mul, hWeightSum, one_mul]

end Coelestis.NuclearPhysics
