import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Coelestis.Microstructure.MullinsSekerkaGrowingRadiusAmplitude
import Coelestis.Microstructure.MullinsSekerkaSpectralSemigroup

/-!
# MK-12 · Nonautonomous spectral evolution along a spherical radius

For the one-sided quasistatic linearization of Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607,
the instantaneous shape rate depends on the current reference radius.
On a compact interval with a continuous supernucleation radius,
positive capillarity gives a common upper bound on all rates.
Exponentiating each time integral therefore gives bounded two-time
operators on the whole sphere Hilbert sum. The operators compose
across adjacent intervals and reproduce every shape-sector exponent.

When the radius also satisfies the radial Stefan law, the integrated
exponent is exactly the logarithmic amplification difference already
obtained for a growing sphere. Degrees zero and one are fixed in the
ambient extension. The setting is an explicitly supplied spherical
trajectory and its linearized shape dynamics. The orthogonal sectors
come from Apache-2.0 `gleason-theorem-lean`, pinned to upstream
commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set SphericalHarmonics
open scoped Topology

namespace Coelestis.Microstructure

/-- The logarithmic amplification obtained by integrating the
instantaneous rate along the prescribed reference radius. -/
noncomputable def mullinsSekerkaIntegratedSpectralRate
    (Δ Γ M : ℝ) (R : ℝ → ℝ) (degree : ℕ) (s t : ℝ) : ℝ :=
  ∫ v in s..t, mullinsSekerkaSpectralRate Δ Γ (R v) M degree

/-- A uniform bound for all degrees when the radius exceeds 2Γ/Δ. -/
noncomputable def mullinsSekerkaGrowingSpectralBound (Δ Γ M : ℝ) : ℝ :=
  M * Δ ^ 2 / (4 * Γ * (2 * Γ / Δ))

open private diagonalOperator diagonal_norm_le from Coelestis.Microstructure.MullinsSekerkaSpectralSemigroup

private theorem runningRate_continuousOn {K : Set ℝ} (Δ Γ M : ℝ) (R : ℝ → ℝ)
    (hR : ContinuousOn R K) (hPos : ∀ v ∈ K, 0 < R v) (i : ℕ) :
    ContinuousOn (fun v => mullinsSekerkaSpectralRate Δ Γ (R v) M i) K := by
  by_cases hi : 2 ≤ i
  · let m := i - 1
    have h : ContinuousOn (fun v => M * (m : ℝ) / (R v) ^ 3 *
        (Δ * R v - Γ * mullinsSekerkaModeFactor m)) K :=
      (continuousOn_const.div (hR.pow 3) fun v hv => pow_ne_zero 3 (hPos v hv).ne').mul
        ((continuousOn_const.mul hR).sub continuousOn_const)
    apply h.congr
    intro v hv
    change (if 2 ≤ i then mullinsSekerkaModeGrowth m Δ Γ (R v) M else 0) = _
    rw [ite_eq_left hi]
    exact mullinsSekerkaModeGrowth_factor m Δ Γ (R v) M (hPos v hv)
  · simpa only [mullinsSekerkaSpectralRate, ite_eq_right hi] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) K)

private theorem supernucleation_rate_upper (Δ Γ M R : ℝ)
    (hΔ : 0 < Δ) (hΓ : 0 < Γ) (hM : 0 ≤ M) (hDrive : 0 < Δ * R - 2 * Γ) (i : ℕ) :
    mullinsSekerkaSpectralRate Δ Γ R M i ≤ mullinsSekerkaGrowingSpectralBound Δ Γ M := by
  have hLower : 2 * Γ / Δ ≤ R := (div_le_iff₀ hΔ).mpr (by nlinarith only [hDrive])
  have hR : 0 < R := (div_pos (by positivity) hΔ).trans_le hLower
  unfold mullinsSekerkaSpectralRate
  split
  · calc
      _ ≤ mullinsSekerkaSpectralBound Δ Γ R M :=
        mullinsSekerka_spectral_growth_upper_bound _ Δ Γ R M hΓ hR hM
      _ = (M * Δ ^ 2) / (4 * Γ * R) := by
        unfold mullinsSekerkaSpectralBound
        field_simp [hR.ne', hΓ.ne']
      _ ≤ _ := by
        unfold mullinsSekerkaGrowingSpectralBound
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hLower (by positivity))
  · unfold mullinsSekerkaGrowingSpectralBound
    positivity

set_option maxHeartbeats 1200000 in

/-- A continuous supernucleation radius gives bounded two-time
evolution on each compact interval, with exact sector multipliers. -/
theorem mullinsSekerka_growing_spectral_evolution
    (Δ Γ M a b : ℝ) (R : ℝ → ℝ) (hΔ : 0 < Δ) (hΓ : 0 < Γ) (hM : 0 ≤ M)
    (hR : ContinuousOn R (Icc a b)) (hDrive : ∀ v ∈ Icc a b, 0 < Δ * R v - 2 * Γ) :
    let J := sectorL2_isHilbertSum.linearIsometryEquiv
    let rateIntegral := mullinsSekerkaIntegratedSpectralRate Δ Γ M R
    ∃ U : (s t : Icc a b) → s ≤ t → L2S2 →L[ℝ] L2S2,
      (∀ s, U s s le_rfl = ContinuousLinearMap.id ℝ L2S2) ∧
      (∀ r s t (hrs : r ≤ s) (hst : s ≤ t), U r t (hrs.trans hst) = (U s t hst).comp (U r s hrs)) ∧
      (∀ s t (hst : s ≤ t), ‖U s t hst‖ ≤
        Real.exp (((t : ℝ) - s) * mullinsSekerkaGrowingSpectralBound Δ Γ M)) ∧
      (∀ s t (hst : s ≤ t) x degree, J (U s t hst x) degree =
        Real.exp (rateIntegral degree s t) • J x degree) ∧
      (∀ s t (hst : s ≤ t) (degree : ℕ) (u : sectorL2 degree),
        U s t hst (u : L2S2) = Real.exp (rateIntegral degree s t) • (u : L2S2)) := by
  let J := sectorL2_isHilbertSum.linearIsometryEquiv
  let I := mullinsSekerkaIntegratedSpectralRate Δ Γ M R
  let B := mullinsSekerkaGrowingSpectralBound Δ Γ M
  let rate := fun i v => mullinsSekerkaSpectralRate Δ Γ (R v) M i
  let aₛ := fun (s t : Icc a b) i => Real.exp (I i s t)
  let C := fun (s t : Icc a b) => Real.exp (((t : ℝ) - s) * B)
  have hPos (v : ℝ) (hv : v ∈ Icc a b) : 0 < R v := by
    have h := hDrive v hv
    by_contra! hNot
    have hMul := mul_nonpos_of_nonneg_of_nonpos hΔ.le hNot
    linarith
  have hInt (i : ℕ) (s t : Icc a b) (hst : s ≤ t) :
      IntervalIntegrable (rate i) volume (s : ℝ) (t : ℝ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (show (s : ℝ) ≤ t from hst)
    apply (runningRate_continuousOn Δ Γ M R hR hPos i).mono
    intro v hv
    exact ⟨s.2.1.trans hv.1, hv.2.trans t.2.2⟩
  have hC (s t : Icc a b) : 0 ≤ C s t := (Real.exp_pos _).le
  have hA (s t : Icc a b) (hst : s ≤ t) (i : ℕ) : |aₛ s t i| ≤ C s t := by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    change (∫ v in (s : ℝ)..(t : ℝ), rate i v) ≤ ((t : ℝ) - s) * B
    calc
      _ ≤ ∫ _ in (s : ℝ)..(t : ℝ), B := by
        apply intervalIntegral.integral_mono_on (show (s : ℝ) ≤ t from hst)
          (hInt i s t hst) intervalIntegrable_const
        intro v hv
        exact supernucleation_rate_upper Δ Γ M (R v) hΔ hΓ hM
          (hDrive v ⟨s.2.1.trans hv.1, hv.2.trans t.2.2⟩) i
      _ = _ := by simp
  let diag (s t : Icc a b) (hst : s ≤ t) :=
    diagonalOperator (aₛ s t) (C s t) (hC s t) (hA s t hst)
  let U (s t : Icc a b) (hst : s ≤ t) : L2S2 →L[ℝ] L2S2 :=
    J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((diag s t hst).comp J.toContinuousLinearEquiv.toContinuousLinearMap)
  have hDef (s t : Icc a b) (hst : s ≤ t) (x : L2S2) :
      U s t hst x = J.symm (diag s t hst (J x)) := rfl
  have hCoord (s t : Icc a b) (hst : s ≤ t) (x : L2S2) (i : ℕ) :
      J (U s t hst x) i = aₛ s t i • J x i := by
    rw [hDef s t hst x, J.apply_symm_apply]
    rfl
  refine ⟨U, ?_, ?_, ?_, hCoord, ?_⟩
  · intro s
    apply ContinuousLinearMap.ext
    intro x
    apply J.injective
    apply lp.ext
    funext i
    change J (U s s le_rfl x) i = J x i
    rw [hCoord s s le_rfl x i]
    simp [aₛ, I, mullinsSekerkaIntegratedSpectralRate]
  · intro r s t hrs hst
    have hAdd (i : ℕ) : I i r t = I i r s + I i s t :=
      (intervalIntegral.integral_add_adjacent_intervals (hInt i r s hrs) (hInt i s t hst)).symm
    apply ContinuousLinearMap.ext
    intro x
    apply J.injective
    apply lp.ext
    funext i
    change J (U r t (hrs.trans hst) x) i = J (U s t hst (U r s hrs x)) i
    rw [hCoord r t (hrs.trans hst) x i, hCoord s t hst (U r s hrs x) i,
      hCoord r s hrs x i, smul_smul]
    simp only [aₛ, hAdd, Real.exp_add, mul_comm]
  · intro s t hst
    apply ContinuousLinearMap.opNorm_le_bound (U s t hst) (hC s t)
    intro x
    rw [hDef s t hst x, J.symm.norm_map, ← J.norm_map x]
    exact diagonal_norm_le (aₛ s t) (C s t) (hC s t) (hA s t hst) (J x)
  · intro s t hst i u
    have hInput : J (u : L2S2) = lp.single 2 i u := by
      apply J.symm.injective
      rw [J.symm_apply_apply]
      exact (sectorL2_isHilbertSum.linearIsometryEquiv_symm_apply_single u).symm
    apply J.injective
    rw [J.map_smul]
    apply lp.ext
    funext j
    rw [hCoord s t hst (u : L2S2) j, hInput]
    by_cases heq : j = i
    · subst j
      simp only [aₛ, I, lp.coeFn_smul, Pi.smul_apply]
    · simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_ne _ _ _ heq, smul_zero]

/-- On a radial Stefan trajectory the integrated rate in each shape
degree equals the logarithmic primitive of the scalar growing-radius law. -/
theorem mullinsSekerka_growing_integrated_rate_eq_radius_primitive
    (m : ℕ) (Δ Γ M a b : ℝ) (hm : 0 < m) (R : ℝ → ℝ)
    (hR : ∀ v ∈ Ioo a b, 0 < R v) (hDrive : ∀ v ∈ Ioo a b, 0 < Δ * R v - 2 * Γ)
    (hRadial : ∀ v ∈ Ioo a b, HasDerivAt R (M * mullinsSekerkaBaseGradient Δ Γ (R v)) v)
    (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
    mullinsSekerkaIntegratedSpectralRate Δ Γ M R (m + 1) s t =
      mullinsSekerkaRadiusModePrimitive m Δ Γ (R t) -
        mullinsSekerkaRadiusModePrimitive m Δ Γ (R s) := by
  let c := mullinsSekerkaModeFactor m
  let P := fun v : ℝ => mullinsSekerkaRadiusModePrimitive m Δ Γ (R v)
  let σ := fun v : ℝ => mullinsSekerkaModeGrowth m Δ Γ (R v) M
  have hInside : Icc s t ⊆ Ioo a b := by
    intro v hv
    exact ⟨hs.1.trans_le hv.1, hv.2.trans_lt ht.2⟩
  have hPrimitive (v : ℝ) (hv : v ∈ Icc s t) : HasDerivAt P (σ v) v := by
    have hRv := (hR v (hInside hv)).ne'
    have hDv := (hDrive v (hInside hv)).ne'
    have hRadius := hRadial v (hInside hv)
    have hDr := (hRadius.const_mul Δ).sub_const (2 * Γ)
    have hLog₁ := (hRadius.log hRv).const_mul (c / 2)
    have hLog₂ := (hDr.log hDv).const_mul (1 - c / 2)
    apply (show HasDerivAt P _ v from (hLog₁.fun_add hLog₂).const_mul (m : ℝ)).congr_deriv
    change (m : ℝ) * ((c / 2) * (M * mullinsSekerkaBaseGradient Δ Γ (R v) / R v) +
        (1 - c / 2) * ((Δ * (M * mullinsSekerkaBaseGradient Δ Γ (R v))) /
          (Δ * R v - 2 * Γ))) = σ v
    rw [show σ v = _ from mullinsSekerkaModeGrowth_factor m Δ Γ (R v) M (hR v (hInside hv))]
    unfold mullinsSekerkaBaseGradient
    dsimp only [c]
    field_simp [hRv, hDv]
    ring
  have hRcont : ContinuousOn R (Icc s t) :=
    fun v hv => (hRadial v (hInside hv)).continuousAt.continuousWithinAt
  have hσ : ContinuousOn σ (Icc s t) := by
    have hRate :=
      runningRate_continuousOn Δ Γ M R hRcont (fun v hv => hR v (hInside hv)) (m + 1)
    simpa only [mullinsSekerkaSpectralRate, ite_eq_left (show 2 ≤ m + 1 by omega),
      Nat.add_sub_cancel_right, σ] using hRate
  have hDeriv : ∀ v ∈ uIcc s t, HasDerivAt P (σ v) v := by
    simpa only [uIcc_of_le hst] using hPrimitive
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (hσ.intervalIntegrable_of_Icc hst)
  simpa only [mullinsSekerkaIntegratedSpectralRate, mullinsSekerkaSpectralRate,
    ite_eq_left (show 2 ≤ m + 1 by omega), Nat.add_sub_cancel_right, P, σ] using hIntegral


/-- At every interior end time the constructed multiplier solves the
instantaneous scalar evolution in its own spherical degree. -/
theorem mullinsSekerka_growing_spectral_multiplier_hasDerivAt
    (Δ Γ M a b : ℝ) (R : ℝ → ℝ) (hR : ContinuousOn R (Icc a b)) (hPos : ∀ v ∈ Icc a b, 0 < R v)
    (degree : ℕ) (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
    HasDerivAt (fun v => Real.exp (mullinsSekerkaIntegratedSpectralRate Δ Γ M R degree s v))
      (Real.exp (mullinsSekerkaIntegratedSpectralRate Δ Γ M R degree s t) *
        mullinsSekerkaSpectralRate Δ Γ (R t) M degree) t := by
  let f := fun v : ℝ => mullinsSekerkaSpectralRate Δ Γ (R v) M degree
  have hc : ContinuousOn f (Icc a b) := runningRate_continuousOn Δ Γ M R hR hPos degree
  have hOpen : ContinuousOn f (Ioo a b) := hc.mono Ioo_subset_Icc_self
  have hAt : ContinuousAt f t := hOpen.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hMeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hOpen t ht
  have hInterval : IntervalIntegrable f volume s t := by
    apply ContinuousOn.intervalIntegrable_of_Icc hst
    apply hc.mono
    intro v hv
    exact ⟨hs.1.trans hv.1, hv.2.trans ht.2.le⟩
  exact (intervalIntegral.integral_hasDerivAt_right hInterval hMeas hAt).exp

end Coelestis.Microstructure
