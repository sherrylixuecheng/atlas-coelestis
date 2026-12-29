import Coelestis.ContinuumMechanics.RayleighBenardThreeDimensionalTorus

/-!
# FL-20 · Below-onset energy of the constructed active evolution

Rayleigh's continuous neutral-curve lower bound controls a common Lyapunov
energy in normalized longitudinal and temperature amplitudes, including
negative and zero Rayleigh parameters. The estimates apply to the actual
periodic active dynamics and sum by the Hilbert Fourier expansion.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

set_option maxHeartbeats 950000 in
/-- The neutral-curve lower bound gives one coercive weighted energy for
all active kinetic-temperature coefficients, uniformly in horizontal
wavenumber and positive vertical mode. -/
theorem rayleigh_benard_active_lyapunov (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    ∃ γ > 0, ∃ μ > 0, ∀ (k : ℝ) (n : ℕ), 0 < k → 1 ≤ n →
      let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      let s := k / Real.sqrt q
      ∀ a b : ℝ, -(Pr * q) * a ^ 2 + (Pr * Ra + γ) * s * a * b - γ * q * b ^ 2 ≤
        -(μ * q) * (a ^ 2 + γ * b ^ 2) := by
  let R := 27 * Real.pi ^ 4 / 4
  let γ := if Ra = 0 then Pr * R else Pr * |Ra|
  let K := |Pr * Ra + γ| / Real.sqrt R
  have hR : 0 < R := by dsimp [R]; positivity
  have hD : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hγ : 0 < γ := by
    by_cases h : Ra = 0
    · simpa [γ, h] using mul_pos hPr hR
    · simpa [γ, h] using mul_pos hPr (abs_pos.mpr h)
  have hDisc : K ^ 2 < 4 * Pr * γ := by
    have hk : K ^ 2 = (Pr * Ra + γ) ^ 2 / R := by dsimp [K]; rw [div_pow, sq_abs, Real.sq_sqrt hR.le]
    rw [hk, div_lt_iff₀ hR]
    rcases lt_trichotomy Ra 0 with h | h | h
    · have hzero : Pr * Ra + γ = 0 := by
        rw [show γ = Pr * (-Ra) from by simp [γ, h.ne, abs_of_neg h]]
        ring
      rw [hzero, zero_pow (by decide : 2 ≠ 0)]
      positivity
    · have hg : γ = Pr * R := by simp [γ, h]
      rw [h, hg]
      simp only [mul_zero, zero_add]
      have hp : 0 < Pr ^ 2 * R ^ 2 := by positivity
      nlinarith
    · have hg : γ = Pr * Ra := by simp [γ, h.ne', abs_of_pos h]
      rw [hg]
      have hRaR : Ra < R := hRa
      have hp : 0 < 4 * Pr ^ 2 * Ra := by positivity
      have hh := mul_lt_mul_of_pos_left hRaR hp
      nlinarith only [hh]
  obtain ⟨μ, hμ, hLyap⟩ := quadratic_negDef Pr K γ γ hPr hγ hγ hDisc
  refine ⟨γ, hγ, μ, hμ, ?_⟩
  intro k n hk hn q s a b
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : 0 ≤ s := div_nonneg hk.le (Real.sqrt_nonneg _)
  have hNeutral : R ≤ q ^ 3 / k ^ 2 := rayleigh_benard_free_free_neutral_lower_bound hk hn
  have hsQ : s / q ≤ (Real.sqrt R)⁻¹ := by
    have hqD : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
    have hqSq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
    have hsq : (s / q) ^ 2 ≤ ((Real.sqrt R)⁻¹) ^ 2 := by
      dsimp only [s]
      rw [div_pow, div_pow, hqSq, div_div, ← pow_succ', inv_pow, Real.sq_sqrt hR.le,
        div_le_iff₀ (pow_pos hq 3)]
      calc
        k ^ 2 ≤ q ^ 3 / R := (le_div_iff₀ hR).mpr
          (by linear_combination (le_div_iff₀ (sq_pos_of_pos hk)).mp hNeutral)
        _ = R⁻¹ * q ^ 3 := by rw [div_eq_mul_inv, mul_comm]
    exact le_of_sq_le_sq hsq (inv_nonneg.mpr hD.le)
  have hsBound : |Pr * Ra + γ| * s ≤ K * q := by
    change |Pr * Ra + γ| * s ≤ (|Pr * Ra + γ| / Real.sqrt R) * q
    have hsq := mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mp hsQ) (abs_nonneg (Pr * Ra + γ))
    simpa only [div_eq_mul_inv, mul_assoc] using hsq
  have hCross : (Pr * Ra + γ) * s * a * b ≤ (K * q) * |a| * |b| := by
    calc
      _ ≤ |(Pr * Ra + γ) * s * a * b| := le_abs_self _
      _ = (|Pr * Ra + γ| * s) * (|a| * |b|) := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs]; ring
      _ ≤ (K * q) * (|a| * |b|) :=
        mul_le_mul_of_nonneg_right hsBound (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by ring
  have h := mul_le_mul_of_nonneg_left (hLyap |a| |b|) hq.le
  rw [sq_abs, sq_abs] at h
  nlinarith only [hCross, h]

set_option maxHeartbeats 950000 in
/-- The kinetic-temperature square norm of the actual active modal
trajectory decays below the continuous free-free onset threshold. -/
theorem rayleigh_benard_active_modal_decay (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    ∃ γ > 0, ∃ μ > 0, ∀ (k : ℝ) (n : ℕ), 0 < k → 1 ≤ n →
      let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      let s := k / Real.sqrt q
      ∀ A T : ℝ → ℂ,
        (∀ t, HasDerivAt A (((-(Pr * q) : ℝ) : ℂ) * A t + ((Pr * Ra * s : ℝ) : ℂ) * T t) t ∧
          HasDerivAt T ((s : ℂ) * A t - (q : ℂ) * T t) t) →
        ∀ t ≥ 0, ‖A t‖ ^ 2 + γ * ‖T t‖ ^ 2 ≤
          (‖A 0‖ ^ 2 + γ * ‖T 0‖ ^ 2) * Real.exp (-(2 * μ * q) * t) := by
  obtain ⟨γ, hγ, μ, hμ, hLyap⟩ := rayleigh_benard_active_lyapunov Pr Ra hPr hRa
  refine ⟨γ, hγ, μ, hμ, ?_⟩
  intro k n hk hn q s A T hODE
  let E := fun t => ‖A t‖ ^ 2 + γ * ‖T t‖ ^ 2
  let D := fun t => 2 * (-(Pr * q) * ‖A t‖ ^ 2 +
    (Pr * Ra + γ) * s * ((A t).re * (T t).re + (A t).im * (T t).im) - γ * q * ‖T t‖ ^ 2)
  have hD (t : ℝ) : HasDerivAt E (D t) t := by
    have hAr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hODE t).1
    have hAi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hODE t).1
    have hTr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hODE t).2
    have hTi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hODE t).2
    have h := ((hAr.pow 2).add (hAi.pow 2)).add
      (((hTr.pow 2).add (hTi.pow 2)).const_mul γ)
    have he : E = (fun t => (A t).re ^ 2 + (A t).im ^ 2 +
        γ * ((T t).re ^ 2 + (T t).im ^ 2)) := by
      funext t
      simp only [E, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [he]
    refine h.congr_deriv ?_
    simp only [D, Complex.sq_norm, Complex.normSq_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, Function.comp_apply]
    ring
  have hc : Continuous E := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hle (t : ℝ) : D t ≤ -(2 * μ * q) * E t := by
    have hr := hLyap k n hk hn (A t).re (T t).re
    have hi := hLyap k n hk hn (A t).im (T t).im
    change -(Pr * q) * (A t).re ^ 2 + (Pr * Ra + γ) * s * (A t).re * (T t).re -
      γ * q * (T t).re ^ 2 ≤ -(μ * q) * ((A t).re ^ 2 + γ * (T t).re ^ 2) at hr
    change -(Pr * q) * (A t).im ^ 2 + (Pr * Ra + γ) * s * (A t).im * (T t).im -
      γ * q * (T t).im ^ 2 ≤ -(μ * q) * ((A t).im ^ 2 + γ * (T t).im ^ 2) at hi
    simp only [D, E, Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hr, hi]
  exact decay_of_deriv_le E D (2 * μ * q) hc (fun t _ => hD t) (fun t _ => hle t)

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal lp

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

set_option maxHeartbeats 650000 in
/-- The uniform active-mode bound sums to the Hilbert energy bound.
The square-summable initial data and modal estimate give actual summed
energy at every nonnegative time. -/
theorem rayleigh_benard_spatial_active_torus_total_energy (γ c : ℝ) (hγ : 0 ≤ γ)
    (a₀ θ₀ : SpatialLayer) (A T : (Fin 3 → ℤ) → ℝ → ℂ)
    (hMode : ∀ (j : Fin 3 → ℤ) (t : ℝ), 0 ≤ t →
      ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2 ≤
        (‖mFourierBasis.repr a₀ j‖ ^ 2 + γ * ‖mFourierBasis.repr θ₀ j‖ ^ 2) * Real.exp (-c * t)) :
    ∀ t ≥ 0, Summable (fun j => ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2) ∧
      (∑' j, (‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2)) ≤
        (‖a₀‖ ^ 2 + γ * ‖θ₀‖ ^ 2) * Real.exp (-c * t) := by
  intro t ht
  let b := mFourierBasis (d := Fin 3)
  have hSum (f : SpatialLayer) : HasSum (fun j : Fin 3 → ℤ => ‖b.repr f j‖ ^ 2) (‖f‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr f)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using h
  have hInit := (((hSum a₀).add ((hSum θ₀).mul_left γ)).mul_right (Real.exp (-c * t)))
  have hActual : Summable (fun j => ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2) :=
    hInit.summable.of_nonneg_of_le (fun _ => by positivity) (fun j => hMode j t ht)
  exact ⟨hActual, hasSum_le (fun j => hMode j t ht) hActual.hasSum hInit⟩


set_option maxHeartbeats 1000000 in
/-- The below-onset energy bound applies to the actual longitudinal
and temperature amplitudes constructed on the three-dimensional
periodic torus. At axes where the active sector vanishes both
amplitudes are identically zero. -/
theorem rayleigh_benard_spatial_active_torus_decay (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    ∃ γ : ℝ, γ > 0 ∧ ∃ c : ℝ, c > 0 ∧
      ∀ (a₀ θ₀ : SpatialLayer),
        (∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
          mFourierBasis.repr a₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0) →
        ∃ (A T : (Fin 3 → ℤ) → ℝ → ℂ) (θ : ℝ≥0 → SpatialLayer),
          Continuous θ ∧ θ 0 = θ₀ ∧
          (∀ (t : ℝ≥0) (j : Fin 3 → ℤ), mFourierBasis.repr (θ t) j = T j t) ∧
          (∀ j, A j 0 = mFourierBasis.repr a₀ j ∧ T j 0 = mFourierBasis.repr θ₀ j) ∧
          (∀ j, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 → ∀ t, A j t = 0 ∧ T j t = 0) ∧
          (∀ j, (j 0 ≠ 0 ∨ j 1 ≠ 0) → j 2 ≠ 0 → ∀ t,
            let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
            let k := Real.sqrt (x ^ 2 + y ^ 2)
            let q := k ^ 2 + z ^ 2
            let s := k / Real.sqrt q
            HasDerivAt (A j) (((-(Pr * q) : ℝ) : ℂ) * A j t +
              ((Pr * Ra * s : ℝ) : ℂ) * T j t) t ∧
            HasDerivAt (T j) ((s : ℂ) * A j t - (q : ℂ) * T j t) t) ∧
          (∀ (j : Fin 3 → ℤ) (t : ℝ), 0 ≤ t →
            ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2 ≤
              (‖mFourierBasis.repr a₀ j‖ ^ 2 + γ * ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
                Real.exp (-c * t)) ∧
          ∀ t ≥ 0, Summable (fun j => ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2) ∧
            (∑' j, (‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2)) ≤
              (‖a₀‖ ^ 2 + γ * ‖θ₀‖ ^ 2) * Real.exp (-c * t) := by
  obtain ⟨γ, hγ, μ, hμ, hDecay⟩ := rayleigh_benard_active_modal_decay Pr Ra hPr hRa
  let c := 2 * μ * Real.pi ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨γ, hγ, c, hc, ?_⟩
  intro a₀ θ₀ hActive
  obtain ⟨A, T, _, _, _, θ, _, hIn, hAxis, hODE, _, _, _, _, hθ, _, hθ₀, hR⟩ :=
    rayleigh_benard_spatial_torus_ivp step₁ step₂ Pr Ra hs₁ hs₂ hPr a₀ 0 θ₀ hActive
      (fun _ _ _ => by simp)
  have hModes (j : Fin 3 → ℤ) (t : ℝ) (ht : 0 ≤ t) :
      ‖A j t‖ ^ 2 + γ * ‖T j t‖ ^ 2 ≤
        (‖mFourierBasis.repr a₀ j‖ ^ 2 + γ * ‖mFourierBasis.repr θ₀ j‖ ^ 2) * Real.exp (-c * t) := by
    by_cases hj : (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0
    · obtain ⟨ha, hθ⟩ := hAxis j hj t
      obtain ⟨ha₀, hθ₀⟩ := hActive j hj
      simp [ha, hθ, ha₀, hθ₀]
    · let x := (rayleighSpatialWavenumbers step₁ step₂ j).1
      let y := (rayleighSpatialWavenumbers step₁ step₂ j).2.1
      let z := (rayleighSpatialWavenumbers step₁ step₂ j).2.2
      let k := Real.sqrt (x ^ 2 + y ^ 2)
      have hhor : j 0 ≠ 0 ∨ j 1 ≠ 0 := not_and_or.mp (fun h => hj (Or.inl h))
      have hv : j 2 ≠ 0 := fun h => hj (Or.inr h)
      have hk : 0 < k := by
        apply Real.sqrt_pos.mpr
        rcases hhor with h | h
        · exact add_pos_of_pos_of_nonneg
            (sq_pos_of_ne_zero (mul_ne_zero hs₁.ne' (Int.cast_ne_zero.mpr h))) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
            (sq_pos_of_ne_zero (mul_ne_zero hs₂.ne' (Int.cast_ne_zero.mpr h)))
      let n := (j 2).natAbs
      have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => hv (Int.natAbs_eq_zero.mp h))
      have hz : ((n : ℝ) * Real.pi) ^ 2 = z ^ 2 := by
        have h : (n : ℝ) = |(j 2 : ℝ)| := by
          change ((j 2).natAbs : ℝ) = |(j 2 : ℝ)|
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        simp only [h, mul_pow, sq_abs, z, rayleighSpatialWavenumbers]
        ring
      have hModal : ∀ τ, let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
          let s := k / Real.sqrt q
          HasDerivAt (A j) (((-(Pr * q) : ℝ) : ℂ) * A j τ +
            ((Pr * Ra * s : ℝ) : ℂ) * T j τ) τ ∧
          HasDerivAt (T j) ((s : ℂ) * A j τ - (q : ℂ) * T j τ) τ := by
        intro τ
        simpa only [hz] using hODE j hhor hv τ
      have hπ : Real.pi ≤ (n : ℝ) * Real.pi := by
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
        simpa using mul_le_mul_of_nonneg_right hnR Real.pi_pos.le
      have hq : Real.pi ^ 2 ≤ k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 :=
        (pow_le_pow_left₀ Real.pi_pos.le hπ 2).trans (le_add_of_nonneg_left (sq_nonneg _))
      have hExp : Real.exp (-(2 * μ * (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2)) * t) ≤
          Real.exp (-c * t) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ ht
        exact neg_le_neg (mul_le_mul_of_nonneg_left hq (by positivity))
      have hM := hDecay k n hk hn (A j) (T j) hModal t ht
      rw [(hIn j).1, (hIn j).2] at hM
      exact hM.trans (mul_le_mul_of_nonneg_left hExp (by positivity))


  exact ⟨A, T, θ, hθ, hθ₀, fun t j => (hR t j).2.2.2.1, hIn, hAxis, hODE, hModes,
    rayleigh_benard_spatial_active_torus_total_energy γ c hγ.le a₀ θ₀ A T hModes⟩

end Coelestis.ContinuumMechanics
