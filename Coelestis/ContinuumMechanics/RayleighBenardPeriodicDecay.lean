import Coelestis.ContinuumMechanics.RayleighBenardFieldDecay

/-!
# Vertical L² decay below the discrete Rayleigh–Bénard threshold (FL-69)

For one horizontal period with positive wavenumber spacing `step`, fix an allowed
horizontal wavenumber `k = j * step`, `j > 0`. The uniform Lyapunov estimate for
vertical sine coefficients requires the fixed-`k` neutral margin. The discrete
threshold gives this margin for every permitted `k`. The periodic result takes
a strict subcritical bound certified against all positive lattice wavenumbers,
which may lie above the continuum neutral minimum. Parseval
transfers the estimate to the complete vertical profiles.

Assume the horizontally separated linear Boussinesq equations with positive
Prandtl number, stress-free and isothermal plates, and the regularity needed to
project the equations. The result is for a fixed nonzero horizontal mode and
does not assert a rate uniform over horizontal modes.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ContinuumMechanics

-- The underlying energy estimate already takes the fixed-wavenumber margin.
open private uniform_lyapunov_weight from Coelestis.ContinuumMechanics.RayleighBenardFieldDecay

/-- At fixed positive horizontal wavenumber, the fundamental neutral value
suffices for exponential decay of the full vertical fields. -/
theorem rayleigh_field_l2_decay_below_fundamental (k Pr Ra : ℝ)
    (hk : 0 < k) (hPr : 0 < Pr) (hRa : Ra < (k ^ 2 + Real.pi ^ 2) ^ 3 / k ^ 2)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hw : ∀ t, ContDiff ℝ 2 (w t))
    (hLw : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t)))
    (hθ : ∀ t, ContDiff ℝ 2 (θ t))
    (hw₀ : ∀ t, w t 0 = 0) (hw₁ : ∀ t, w t 1 = 0)
    (hLw₀ : ∀ t, rayleighBenardVertical k (w t) 0 = 0)
    (hLw₁ : ∀ t, rayleighBenardVertical k (w t) 1 = 0)
    (hθ₀ : ∀ t, θ t 0 = 0) (hθ₁ : ∀ t, θ t 1 = 0)
    (hLwJoint : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2))
    (hθJoint : Continuous (fun p : ℝ × ℝ => θ p.1 p.2))
    (hwDotCont : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hθDotCont : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hwDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t)
    (hθDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t)
    (hMomentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
      Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z)
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z) :
    ∃ K > 0, ∃ c > 0, ∀ t ≥ 0,
      ∫ z in (0 : ℝ)..1, (w t z ^ 2 + θ t z ^ 2) ≤
        K * (∫ z in (0 : ℝ)..1, (w 0 z ^ 2 + θ 0 z ^ 2)) * Real.exp (-c * t) := by
  have hMargin : Ra * k ^ 2 < (k ^ 2 + Real.pi ^ 2) ^ 3 :=
    (lt_div_iff₀ (sq_pos_of_pos hk)).mp hRa
  obtain ⟨γlo, hγlo, γhi, hγhi, μ, hμ, hLyap⟩ := uniform_lyapunov_weight k Pr Ra hk hPr hMargin
  set K := max 1 γhi / min 1 γlo with hK
  have hmin : 0 < min 1 γlo := lt_min one_pos hγlo
  have hMode (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
      rayleighSineCoefficient n (w t) ^ 2 + rayleighSineCoefficient n (θ t) ^ 2 ≤
        K * (rayleighSineCoefficient n (w 0) ^ 2 + rayleighSineCoefficient n (θ 0) ^ 2) *
          Real.exp (-(2 * μ) * t) := by
    set a : ℝ := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 with ha
    have ha0 : 0 < a := by positivity
    have ha₁ : a ≥ k ^ 2 + Real.pi ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : Real.pi ^ 2 ≤ ((n : ℝ) * Real.pi) ^ 2 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        rw [mul_pow]
        calc Real.pi ^ 2 = 1 * Real.pi ^ 2 := (one_mul _).symm
          _ ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 := mul_le_mul_of_nonneg_right hn1 (sq_nonneg _)
      linarith
    obtain ⟨γ, hγl, hγh, hQ⟩ := hLyap a ha₁
    have hγ0 : 0 < γ := lt_of_lt_of_le hγlo hγl
    set X : ℝ → ℝ := fun t => rayleighSineCoefficient n (rayleighBenardVertical k (w t)) with hX
    set Θ : ℝ → ℝ := fun t => rayleighSineCoefficient n (θ t) with hΘ
    have hW : ∀ t, rayleighSineCoefficient n (w t) = -(X t / a) := by
      intro t
      have h := sine_project_vertical n k (w t) (hw t) (hw₀ t) (hw₁ t)
      simp only [hX]
      rw [h]
      field_simp
      rw [ha]
      ring
    have hXD : ∀ t > 0, HasDerivAt X (-(Pr * a) * X t - Pr * Ra * k ^ 2 * Θ t) t := by
      intro t ht
      have hd := hasDerivAt_sineCoefficient n (fun s z => rayleighBenardVertical k (w s) z) wDot
        t ht (fun s => continuous_vertical k (w s) (hw s)) hwDotCont hwDot
      convert hd using 1
      rw [sineCoefficient_congr n (wDot t)
        (fun z => Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z +
          (-(Pr * Ra * k ^ 2)) * θ t z) (fun z hz => by rw [hMomentum t ht z hz]; ring),
        sineCoefficient_linear n _ _ _ _ (continuous_vertical k _ (hLw t)) (hθ t).continuous,
        sine_project_vertical n k _ (hLw t) (hLw₀ t) (hLw₁ t)]
      simp only [hX, hΘ, ha]
      ring
    have hΘD : ∀ t > 0, HasDerivAt Θ (-a * Θ t - X t / a) t := by
      intro t ht
      have hd := hasDerivAt_sineCoefficient n θ θDot t ht (fun s => (hθ s).continuous)
        hθDotCont hθDot
      convert hd using 1
      rw [sineCoefficient_congr n (θDot t)
        (fun z => 1 * rayleighBenardVertical k (θ t) z + 1 * w t z)
        (fun z hz => by rw [hHeat t ht z hz]; ring),
        sineCoefficient_linear n _ _ _ _ (continuous_vertical k _ (hθ t)) (hw t).continuous,
        sine_project_vertical n k _ (hθ t) (hθ₀ t) (hθ₁ t), hW t]
      simp only [hΘ, ha]
      ring
    -- Lyapunov function in `W = −X/a`
    set V : ℝ → ℝ := fun t => (X t / a) ^ 2 + γ * Θ t ^ 2 with hV
    have hXc : Continuous X := continuous_sineCoefficient n _ hLwJoint
    have hΘc : Continuous Θ := continuous_sineCoefficient n θ hθJoint
    have hVc : Continuous V := by
      simp only [hV]; exact ((hXc.div_const a).pow 2).add (continuous_const.mul (hΘc.pow 2))
    set V' : ℝ → ℝ := fun t => 2 * (X t / a) * ((-(Pr * a) * X t - Pr * Ra * k ^ 2 * Θ t) / a) +
      γ * (2 * Θ t * (-a * Θ t - X t / a)) with hV'
    have hVD : ∀ t > 0, HasDerivAt V (V' t) t := by
      intro t ht
      have h1 := ((hXD t ht).div_const a).pow 2
      have h2 := ((hΘD t ht).pow 2).const_mul γ
      convert h1.add h2 using 1
      simp only [hV']
      push_cast
      ring
    have hVle : ∀ t > 0, V' t ≤ -(2 * μ) * V t := by
      intro t _
      have hq := hQ (-(X t / a)) (Θ t)
      have hid : V' t = 2 * (-(Pr * a) * (-(X t / a)) ^ 2 +
          (Pr * Ra * k ^ 2 / a + γ) * (-(X t / a)) * Θ t - γ * a * Θ t ^ 2) := by
        simp only [hV']
        field_simp
        ring
      rw [hid]
      simp only [hV]
      have : (-(X t / a)) ^ 2 = (X t / a) ^ 2 := neg_sq _
      rw [this] at hq
      nlinarith [hq]
    have hdecay := decay_of_deriv_le V V' (2 * μ) hVc hVD hVle t ht
    have hsq : ∀ s, rayleighSineCoefficient n (w s) ^ 2 = (X s / a) ^ 2 := by
      intro s; rw [hW s]; ring
    rw [hsq t, hsq 0]
    simp only [hV] at hdecay
    set A := (X t / a) ^ 2
    set A0 := (X 0 / a) ^ 2
    have hA : 0 ≤ A := sq_nonneg _
    have hA0 : 0 ≤ A0 := sq_nonneg _
    have hT : 0 ≤ Θ t ^ 2 := sq_nonneg _
    have hT0 : 0 ≤ Θ 0 ^ 2 := sq_nonneg _
    have he : 0 < Real.exp (-(2 * μ) * t) := Real.exp_pos _
    have hlo : min 1 γlo * (A + Θ t ^ 2) ≤ A + γ * Θ t ^ 2 := by
      have h1 : min 1 γlo ≤ 1 := min_le_left _ _
      have h2 : min 1 γlo ≤ γ := (min_le_right _ _).trans hγl
      nlinarith
    have hhi : A0 + γ * Θ 0 ^ 2 ≤ max 1 γhi * (A0 + Θ 0 ^ 2) := by
      have h1 : 1 ≤ max 1 γhi := le_max_left _ _
      have h2 : γ ≤ max 1 γhi := hγh.trans (le_max_right _ _)
      nlinarith
    have hchain : min 1 γlo * (A + Θ t ^ 2) ≤
        max 1 γhi * (A0 + Θ 0 ^ 2) * Real.exp (-(2 * μ) * t) :=
      hlo.trans (hdecay.trans (mul_le_mul_of_nonneg_right hhi he.le))
    rw [hK, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmin]
    linarith
  refine ⟨K, by positivity, 2 * μ, by positivity, fun t ht => ?_⟩
  have hsum : ∀ s, HasSum (fun n : ℕ => 2 * (rayleighSineCoefficient n (w s) ^ 2 +
      rayleighSineCoefficient n (θ s) ^ 2)) (∫ z in (0 : ℝ)..1, (w s z ^ 2 + θ s z ^ 2)) := by
    intro s
    have h := (rayleigh_sine_parseval (w s) (hw s).continuous (hw₀ s)).add
      (rayleigh_sine_parseval (θ s) (hθ s).continuous (hθ₀ s))
    have hI : (∫ z in (0 : ℝ)..1, (w s z ^ 2 + θ s z ^ 2)) =
        (∫ z in (0 : ℝ)..1, w s z ^ 2) + ∫ z in (0 : ℝ)..1, θ s z ^ 2 :=
      intervalIntegral.integral_add (f := fun z => w s z ^ 2) (g := fun z => θ s z ^ 2)
        (((hw s).continuous.pow 2).intervalIntegrable _ _)
        (((hθ s).continuous.pow 2).intervalIntegrable _ _)
    rw [hI]
    convert h using 1
    funext n; ring
  have hR := (hsum 0).mul_left (K * Real.exp (-(2 * μ) * t))
  have hle := hasSum_le (fun n => ?_) (hsum t) hR
  · calc _ ≤ _ := hle
      _ = _ := by ring
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [rayleighSineCoefficient]
    · have := hMode n hn t ht
      have he : 0 < Real.exp (-(2 * μ) * t) := Real.exp_pos _
      nlinarith

/-- Subcriticality for the discrete horizontal lattice implies exponential
vertical L² decay for each positive permitted wavenumber. -/
theorem rayleigh_periodic_field_l2_decay (step Pr Ra threshold : ℝ) (hStep : 0 < step)
    (hPr : 0 < Pr) (hRa : Ra < threshold)
    (hThreshold : ∀ j : ℕ, 0 < j →
      threshold ≤ (((j : ℝ) * step) ^ 2 + Real.pi ^ 2) ^ 3 / ((j : ℝ) * step) ^ 2)
    (j : ℕ) (hj : 0 < j) (k : ℝ) (hk : k = (j : ℝ) * step)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hw : ∀ t, ContDiff ℝ 2 (w t))
    (hLw : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t)))
    (hθ : ∀ t, ContDiff ℝ 2 (θ t))
    (hw₀ : ∀ t, w t 0 = 0) (hw₁ : ∀ t, w t 1 = 0)
    (hLw₀ : ∀ t, rayleighBenardVertical k (w t) 0 = 0)
    (hLw₁ : ∀ t, rayleighBenardVertical k (w t) 1 = 0)
    (hθ₀ : ∀ t, θ t 0 = 0) (hθ₁ : ∀ t, θ t 1 = 0)
    (hLwJoint : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2))
    (hθJoint : Continuous (fun p : ℝ × ℝ => θ p.1 p.2))
    (hwDotCont : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hθDotCont : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ))
    (hwDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t)
    (hθDot : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t)
    (hMomentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
      Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z)
    (hHeat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z) :
    ∃ K > 0, ∃ c > 0, ∀ t ≥ 0,
      ∫ z in (0 : ℝ)..1, (w t z ^ 2 + θ t z ^ 2) ≤
        K * (∫ z in (0 : ℝ)..1, (w 0 z ^ 2 + θ 0 z ^ 2)) * Real.exp (-c * t) := by
  subst k
  exact rayleigh_field_l2_decay_below_fundamental _ Pr Ra
    (mul_pos (by exact_mod_cast hj) hStep) hPr (hRa.trans_le (hThreshold j hj))
    w θ wDot θDot hw hLw hθ hw₀ hw₁ hLw₀ hLw₁ hθ₀ hθ₁ hLwJoint hθJoint hwDotCont hθDotCont
    hwDot hθDot hMomentum hHeat

end Coelestis.ContinuumMechanics
