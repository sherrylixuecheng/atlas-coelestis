import Coelestis.ParticlePhysics.FroissartEllipseReconstruction
import Coelestis.ParticlePhysics.FroissartLeadingCoefficient

/-!
# Reduced Froissart leading coefficients from analytic ellipse data (PP-61)

A Joukowski ellipse with radius at least `exp (κ / √s)` and an analytic
boundary modulus cap yield the partial-wave tail directly by reconstruction
and Legendre projection. If the radius-dependent geometric prefactor is
bounded by `s^N`, the modeled leading coefficient is `(N/κ)^2`. A plain
boundary cap `s^N` gives the coefficient `((N+1/2)/κ)^2` with this projection
estimate because the geometric denominator contributes a factor of order
`√s`. Energy-independent constants can be absorbed into arbitrary positive
slack in the leading coefficient.

The observable is the dimensionless weighted wave sum divided by
`s * (log s)^2`. Neither the physical cross-section normalization nor the
optimal analytic coefficient is asserted. The partial-wave unitarity cap is
assumed.
-/

set_option autoImplicit false
open Filter Metric Set
open scoped Topology

namespace Coelestis.ParticlePhysics

/-- The modeled leading coefficient from analytic data with a cap on the
full geometric prefactor. -/
theorem froissart_analytic_eventual_log_normalized_upper
    (f : ℝ → ℂ → ℂ) (R M : ℝ → ℝ) {N κ ε : ℝ}
    (hN : 0 ≤ N) (hκ : 0 < κ) (hε : 0 < ε)
    (hEllipse : ∀ᶠ s in atTop,
      Real.exp (κ / Real.sqrt s) ≤ R s ∧ 0 ≤ M s ∧
      AnalyticOnNhd ℂ (f s) (froissartJoukowski '' (closedBall (0 : ℂ) (R s) \ ball 0 1)) ∧
      (∀ z ∈ sphere (0 : ℂ) (R s), ‖f s (froissartJoukowski z)‖ ≤ M s) ∧
      2 * M s / (1 - (R s)⁻¹) ≤ Real.exp (N * Real.log s) ∧
      (∀ l, froissartLegendreProjection (fun x => (f s (x : ℂ)).re) l ∈ Icc 0 1)) :
    ∀ᶠ s in atTop,
      froissartReducedSum s (froissartLegendreProjection (fun x => (f s (x : ℂ)).re)) /
        Real.log s ^ 2 ≤ (N / κ + ε) ^ 2 := by
  let a (s : ℝ) (l : ℕ) := froissartLegendreProjection (fun x => (f s (x : ℂ)).re) l
  obtain ⟨S, hS⟩ := eventually_atTop.mp hEllipse
  let b (s : ℝ) (l : ℕ) := if S ≤ s then a s l else 0
  have hWaves (s : ℝ) (hs : Real.exp 1 ≤ s) (l : ℕ) :
      0 ≤ b s l ∧ b s l ≤ 1 ∧
        b s l ≤ Real.exp (N * Real.log s - (l : ℝ) / (Real.sqrt s / κ)) := by
    by_cases hsS : S ≤ s
    · obtain ⟨hRadius, hM, hAn, hCap, hPrefactor, hUnit⟩ := hS s hsS
      simp only [b, ite_eq_left hsS]
      refine ⟨(hUnit l).1, (hUnit l).2, ?_⟩
      have hs₀ : 0 < s := (Real.exp_pos 1).trans_le hs
      have hSqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs₀
      have hRate : 0 < κ / Real.sqrt s := div_pos hκ hSqrt
      have hR : 1 < R s := (Real.one_lt_exp_iff.mpr hRate).trans_le hRadius
      have hLog : 0 ≤ Real.log s := by
        have h := Real.log_le_log (Real.exp_pos 1) hs
        rw [Real.log_exp] at h
        linarith
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp only [Nat.cast_zero, zero_div, sub_zero]
        exact (hUnit 0).2.trans (Real.one_le_exp_iff.mpr (mul_nonneg hN hLog))
      · have hInv : (R s)⁻¹ ≤ Real.exp (-(κ / Real.sqrt s)) := by
          rw [Real.exp_neg]
          exact (inv_le_inv₀ (lt_trans zero_lt_one hR) (Real.exp_pos _)).mpr hRadius
        have hTail : Real.exp (-(κ / Real.sqrt s)) ^ l =
            Real.exp (-((l : ℝ) / (Real.sqrt s / κ))) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          rw [div_div_eq_mul_div]
          ring
        have hRP : 0 < R s := zero_lt_one.trans hR
        calc
          a s l ≤ |a s l| := le_abs_self _
          _ ≤ 2 * M s * (R s)⁻¹ ^ l / (1 - (R s)⁻¹) :=
            froissart_projection_of_analytic_ellipse (f s) (R s) (M s) hR hM hAn hCap l hl
          _ = (2 * M s / (1 - (R s)⁻¹)) * (R s)⁻¹ ^ l := by
            simp only [div_eq_mul_inv]
            ring
          _ ≤ Real.exp (N * Real.log s) * Real.exp (-(κ / Real.sqrt s)) ^ l :=
            mul_le_mul hPrefactor (pow_le_pow_left₀ (by positivity) hInv l)
              (by positivity) (Real.exp_pos _).le
          _ = _ := by rw [hTail, ← Real.exp_add]; rfl
    · simp only [b, ite_eq_right hsS, le_refl, zero_le_one, true_and]
      exact (Real.exp_pos _).le
  filter_upwards [eventually_ge_atTop S, froissart_eventual_log_normalized_upper b hN hκ hε hWaves]
    with s hsS hBound
  simpa only [b, ite_eq_left hsS] using hBound

/-- A polynomial boundary cap gives the reduced leading coefficient with
the half-power cost of the geometric prefactor made explicit. -/
theorem froissart_analytic_polynomial_eventual_log_normalized_upper
    (f : ℝ → ℂ → ℂ) (R : ℝ → ℝ) {N κ ε : ℝ}
    (hN : 0 ≤ N) (hκ : 0 < κ) (hε : 0 < ε)
    (hEllipse : ∀ᶠ s in atTop,
      Real.exp (κ / Real.sqrt s) ≤ R s ∧
      AnalyticOnNhd ℂ (f s) (froissartJoukowski '' (closedBall (0 : ℂ) (R s) \ ball 0 1)) ∧
      (∀ z ∈ sphere (0 : ℂ) (R s), ‖f s (froissartJoukowski z)‖ ≤ Real.exp (N * Real.log s)) ∧
      (∀ l, froissartLegendreProjection (fun x => (f s (x : ℂ)).re) l ∈ Icc 0 1)) :
    ∀ᶠ s in atTop,
      froissartReducedSum s (froissartLegendreProjection (fun x => (f s (x : ℂ)).re)) /
        Real.log s ^ 2 ≤ ((N + 1 / 2) / κ + ε) ^ 2 := by
  let δ := κ * ε / 2
  let C := 2 * (1 + 1 / κ)
  let M := fun s => Real.exp (N * Real.log s)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hN' : 0 ≤ N + 1 / 2 + δ := by positivity
  have hEps' : 0 < ε / 2 := by positivity
  have hData : ∀ᶠ s in atTop,
      Real.exp (κ / Real.sqrt s) ≤ R s ∧ 0 ≤ M s ∧
      AnalyticOnNhd ℂ (f s) (froissartJoukowski '' (closedBall (0 : ℂ) (R s) \ ball 0 1)) ∧
      (∀ z ∈ sphere (0 : ℂ) (R s), ‖f s (froissartJoukowski z)‖ ≤ M s) ∧
      2 * M s / (1 - (R s)⁻¹) ≤ Real.exp ((N + 1 / 2 + δ) * Real.log s) ∧
      (∀ l, froissartLegendreProjection (fun x => (f s (x : ℂ)).re) l ∈ Icc 0 1) := by
    filter_upwards [hEllipse, eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (Real.exp (Real.log C / δ))] with s hEllipseS hs hsLarge
    obtain ⟨hRadius, hAn, hCap, hUnit⟩ := hEllipseS
    refine ⟨hRadius, (Real.exp_pos _).le, hAn, hCap, ?_, hUnit⟩
    let r := Real.sqrt s
    let d := r / κ
    have hs₀ : 0 < s := zero_lt_one.trans_le hs
    have hr : 0 < r := Real.sqrt_pos.mpr hs₀
    have hr₁ : 1 ≤ r := by
      dsimp [r]
      simpa using Real.sqrt_le_sqrt hs
    have hd : 0 < d := div_pos hr hκ
    have hRadEq : κ / Real.sqrt s = 1 / d := by
      dsimp [d, r]
      rw [div_div_eq_mul_div, one_mul]
    rw [hRadEq] at hRadius
    have hR : 0 < R s := (Real.exp_pos _).trans_le hRadius
    have hInv : (R s)⁻¹ ≤ Real.exp (-(1 / d)) := by
      rw [Real.exp_neg]
      exact (inv_le_inv₀ hR (Real.exp_pos _)).mpr hRadius
    have hDen : 0 < 1 - (R s)⁻¹ := sub_pos.mpr
      (hInv.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr hd))))
    have hGeo : (1 + d) * Real.exp (-(1 / d)) ≤ d := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      calc
        _ = d * (1 / d + 1) := by field_simp [hd.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hd.le
    have hInvDen : (1 - (R s)⁻¹)⁻¹ ≤ 1 + d := by
      rw [← one_div]
      apply (div_le_iff₀ hDen).mpr
      have h := (mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 1 + d)).trans hGeo
      linarith
    have hScale : 2 * (1 + d) ≤ C * r := by
      calc
        _ ≤ 2 * (r + d) := by linarith
        _ = _ := by dsimp [C, d]; ring
    have hLog : Real.log C / δ ≤ Real.log s := by
      rw [← Real.log_exp (Real.log C / δ)]
      exact Real.log_le_log (Real.exp_pos _) hsLarge
    have hCExp : C ≤ Real.exp (δ * Real.log s) := by
      rw [← Real.exp_log hC]
      apply Real.exp_le_exp.mpr
      simpa only [mul_comm] using (div_le_iff₀ hδ).mp hLog
    have hSqrtExp : r = Real.exp ((1 / 2 : ℝ) * Real.log s) := by
      dsimp [r]
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs₀, mul_comm]
    calc
      _ = M s * (2 * (1 - (R s)⁻¹)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ M s * (2 * (1 + d)) := by gcongr
      _ ≤ M s * (C * r) := mul_le_mul_of_nonneg_left hScale (Real.exp_pos _).le
      _ ≤ M s * (Real.exp (δ * Real.log s) * r) := by gcongr
      _ = _ := by rw [hSqrtExp]; simp only [M, ← Real.exp_add]; congr 1; ring
  have hBound := froissart_analytic_eventual_log_normalized_upper f R M hN' hκ hEps' hData
  have hCoeff : (N + 1 / 2 + δ) / κ + ε / 2 = (N + 1 / 2) / κ + ε := by
    dsimp [δ]
    field_simp [hκ.ne']
    ring
  simpa only [hCoeff] using hBound

end Coelestis.ParticlePhysics
