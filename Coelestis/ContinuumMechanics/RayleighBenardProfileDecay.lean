import Coelestis.ContinuumMechanics.RayleighBenard
import Coelestis.ContinuumMechanics.RayleighBenardSineProjection
import PDE.Analysis.Fourier.SineSeries.IntervalL2

/-!
# FL-20 · Exponential stability of free-free vertical profiles

At one horizontal wavenumber, the free-slip and isothermal plate problem
in its sine-projected linear formulation has a coupled system for the
vertical velocity and temperature coefficients. For nonnegative Rayleigh
number below the global neutral minimum and positive Prandtl number, a
single quadratic weight and decay exponent work for all vertical modes.
Sine Parseval sums the estimate in the full vertical L² norm. This is an
a priori bound for solutions of the projected initial-value problem.
Horizontal synthesis, existence, and nonlinear stability are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace Coelestis.ContinuumMechanics

open PDE.Analysis.Fourier.SineSeries

/-- The free-free horizontally separated linear equations tested against each sine mode.
The plate conditions enter through the sine projection. -/
def RayleighBenardProjectedEvolution (k Pr Ra : ℝ) (w θ : ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ,
    let a := k ^ 2 + ((n.succ : ℝ) * Real.pi) ^ 2
    let W := fun t => rayleighSineCoefficient n.succ (w t)
    let T := fun t => rayleighSineCoefficient n.succ (θ t)
    Continuous W ∧ Continuous T ∧ ∀ t > 0,
      HasDerivAt W (-(Pr * a) * W t + (Pr * Ra * k ^ 2 / a) * T t) t ∧
      HasDerivAt T (-a * T t + W t) t

/-- Parseval's identity for the unnormalized sine coefficients on the plate interval. -/
theorem rayleigh_vertical_sine_parseval (u : ℝ → ℝ)
    (hu : MemLp u 2 (volume.restrict (Ioc 0 1))) :
    HasSum (fun n : ℕ => 2 * rayleighSineCoefficient n.succ u ^ 2)
      (∫ z in (0 : ℝ)..1, u z ^ 2) := by
  have hParseval := (hasSum_nat_add_iff' 1).mpr
    (AddCircle.hasSum_sq_fourierCoeff (oddIntervalL2 u hu)).nat_add_neg
  have hZero : AddCircle.fourierCoeff (oddIntervalL2 u hu) 0 = 0 := by
    rw [fourierCoeff_oddIntervalL2]
    simp
  simp [hZero] at hParseval
  have hInt :
      (∫ x : AddCircle (2 : ℝ), ‖oddIntervalL2 u hu x‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∫ z in (0 : ℝ)..1, u z ^ 2 := by
    have hRep : (∫ x : AddCircle (2 : ℝ), ‖oddIntervalL2 u hu x‖ ^ 2 ∂AddCircle.haarAddCircle) =
        ∫ x : AddCircle (2 : ℝ), ‖oddIntervalFunction u x‖ ^ 2 ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards [(memLp_oddIntervalFunction hu).coeFn_toLp] with x hx
      rw [oddIntervalL2, hx]
    have hLift : (fun x : AddCircle (2 : ℝ) => ‖oddIntervalFunction u x‖ ^ 2) =
        AddCircle.liftIoc 2 (-1) (fun x => oddZeroExtension u x ^ 2) := by
      funext x
      rw [oddIntervalFunction, ← AddCircle.liftIoc_comp_apply (g := fun z : ℂ => ‖z‖ ^ 2)]
      congr 1
      funext y
      simp [Complex.norm_real, sq_abs]
    rw [hRep, AddCircle.integral_haarAddCircle, hLift,
      AddCircle.integral_liftIoc_eq_intervalIntegral]
    let f : ℝ → ℝ := fun x => oddZeroExtension u x ^ 2
    change (2 : ℝ)⁻¹ * (∫ x in (-1 : ℝ)..(-1 + 2), f x) = _
    rw [show (-1 : ℝ) + 2 = 1 by norm_num]
    have hF : Integrable f :=
      (memLp_two_iff_integrable_sq (memLp_oddZeroExtension hu).aestronglyMeasurable).mp
        (memLp_oddZeroExtension hu)
    have hPos : (∫ x in (0 : ℝ)..1, f x) = ∫ z in (0 : ℝ)..1, u z ^ 2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro x hx
      simp [f, oddZeroExtension_of_mem ⟨hx.1, hx.2.le⟩]
    have hNeg : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1, f x := by
      calc
        _ = ∫ x in (0 : ℝ)..1, f (-x) := by
          simp [intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := 1)]
        _ = _ := by
          apply intervalIntegral.integral_congr
          intro x _
          simp [f, oddZeroExtension_neg]
    have hLeft : IntervalIntegrable f volume (-1) 0 := hF.intervalIntegrable
    have hRight : IntervalIntegrable f volume 0 1 := hF.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hLeft hRight, hNeg, hPos]
    ring
  rw [hInt] at hParseval
  convert hParseval using 1
  funext n
  have hCoeff : intervalCoefficient u n = 2 * rayleighSineCoefficient n.succ u := rfl
  have hIndex : (n : ℤ) + 1 = (n.succ : ℤ) := by simp
  have hNegIndex : (-1 : ℤ) + -(n : ℤ) = -(n.succ : ℤ) := by rw [← hIndex]; ring
  rw [hIndex, hNegIndex, fourierCoeff_oddIntervalL2_pos hu, fourierCoeff_oddIntervalL2_neg hu, hCoeff]
  simp [Complex.norm_real, sq_abs]
  ring

/-- Uniform exponential energy decay for the complete vertical profiles at fixed wavenumber. -/
theorem rayleigh_benard_profile_energy_decay (k Pr Ra : ℝ) (hk : 0 < k) (hPr : 0 < Pr)
    (hRa₀ : 0 ≤ Ra) (hRa : Ra < 27 * Real.pi ^ 4 / 4)
    (w θ : ℝ → ℝ → ℝ) (hEvol : RayleighBenardProjectedEvolution k Pr Ra w θ)
    (hw : ∀ t, MemLp (w t) 2 (volume.restrict (Ioc 0 1)))
    (hθ : ∀ t, MemLp (θ t) 2 (volume.restrict (Ioc 0 1))) :
    ∃ γ > 0, ∃ c > 0, ∀ t ≥ 0,
      (∫ z in (0 : ℝ)..1, w t z ^ 2) + γ * (∫ z in (0 : ℝ)..1, θ t z ^ 2) ≤
        ((∫ z in (0 : ℝ)..1, w 0 z ^ 2) + γ * (∫ z in (0 : ℝ)..1, θ 0 z ^ 2)) *
          Real.exp (-c * t) := by
  let A := k ^ 2 + Real.pi ^ 2
  let r := Ra * k ^ 2 / A ^ 3
  let γ := Pr * A ^ 2
  let c := A * (1 - r) * min Pr 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr : r < 1 := by
    dsimp [r]
    rw [div_lt_iff₀ (by positivity : 0 < A ^ 3), one_mul]
    have hNeutral := rayleigh_benard_free_free_neutral_lower_bound hk (n := 1) (by decide)
    have h := lt_of_lt_of_le hRa hNeutral
    simpa [A, lt_div_iff₀ (sq_pos_of_pos hk)] using h
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hmin : 0 < min Pr 1 := lt_min hPr zero_lt_one
  have hc : 0 < c := by dsimp [c]; positivity
  have hMode (n : ℕ) :
      ∀ t ≥ 0,
        rayleighSineCoefficient n.succ (w t) ^ 2 +
            γ * rayleighSineCoefficient n.succ (θ t) ^ 2 ≤
          (rayleighSineCoefficient n.succ (w 0) ^ 2 +
            γ * rayleighSineCoefficient n.succ (θ 0) ^ 2) * Real.exp (-c * t) := by
    let a := k ^ 2 + ((n.succ : ℝ) * Real.pi) ^ 2
    let b := Pr * Ra * k ^ 2 / a
    let W := fun t => rayleighSineCoefficient n.succ (w t)
    let T := fun t => rayleighSineCoefficient n.succ (θ t)
    let V := fun t => W t ^ 2 + γ * T t ^ 2
    obtain ⟨hW, hT, hODE⟩ := hEvol n
    change Continuous W at hW
    change Continuous T at hT
    change ∀ t > 0, HasDerivAt W (-(Pr * a) * W t + b * T t) t ∧
      HasDerivAt T (-a * T t + W t) t at hODE
    have hAa : A ≤ a := by
      dsimp [A, a]
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n.succ by exact_mod_cast n.succ_pos)
        Real.pi_pos.le
      gcongr
      simpa using h
    have ha : 0 < a := hA.trans_le hAa
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hbBound : b ≤ γ * r := by
      calc
        b ≤ Pr * Ra * k ^ 2 / A :=
          div_le_div_of_nonneg_left (by positivity) hA hAa
        _ = _ := by dsimp [γ, r]; field_simp
    let Vdot := fun t => 2 * (-(Pr * a) * W t ^ 2 - γ * a * T t ^ 2 +
      (b + γ) * (W t * T t))
    have hD : ∀ t > 0, HasDerivAt V (Vdot t) t := by
      intro t ht
      convert ((hODE t ht).1.pow 2).add (((hODE t ht).2.pow 2).const_mul γ) using 1
      dsimp [Vdot]
      ring
    have hDle : ∀ t > 0, Vdot t ≤ -c * V t := by
      intro t _
      let Z := W t ^ 2 + A ^ 2 * T t ^ 2
      have hZ : 0 ≤ Z := by dsimp [Z]; positivity
      have hy : W t * T t ≤ Z / (2 * A) := by
        apply (le_div_iff₀ (by positivity)).2
        dsimp [Z]
        nlinarith [sq_nonneg (W t - A * T t)]
      have hCross : (b + γ) * (W t * T t) ≤ Pr * a * (1 + r) / 2 * Z := by
        calc
          _ ≤ (b + γ) * (Z / (2 * A)) := mul_le_mul_of_nonneg_left hy (by positivity)
          _ ≤ (γ * r + γ) * (Z / (2 * A)) :=
            mul_le_mul_of_nonneg_right (add_le_add hbBound le_rfl) (by positivity)
          _ = Pr * A * (1 + r) / 2 * Z := by dsimp [γ]; field_simp; ring
          _ ≤ _ := by gcongr
      have hDecay : Vdot t ≤ -(a * (1 - r)) * (Pr * Z) := by
        dsimp [Vdot, γ] at hCross ⊢
        dsimp [Z] at *
        linarith only [hCross]
      have hCompare : min Pr 1 * V t ≤ Pr * Z := by
        have hFirst := mul_le_mul_of_nonneg_right (min_le_left Pr 1) (sq_nonneg (W t))
        have hSecond := mul_le_mul_of_nonneg_right (min_le_right Pr 1)
          (show 0 ≤ γ * T t ^ 2 by positivity)
        dsimp [V, Z, γ] at *
        nlinarith only [hFirst, hSecond]
      have hDecay' : c * V t ≤ (a * (1 - r)) * (Pr * Z) := by
        calc
          _ = A * (1 - r) * (min Pr 1 * V t) := by dsimp [c]; ring
          _ ≤ a * (1 - r) * (min Pr 1 * V t) := by
            have hV : 0 ≤ V t := by dsimp [V]; positivity
            gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_left hCompare (by positivity)
      linarith only [hDecay, hDecay']
    let F := fun t => V t * Real.exp (c * t)
    have hF : Continuous F :=
      ((hW.pow 2).add ((hT.pow 2).const_mul γ)).mul (by fun_prop)
    have hFD (t : ℝ) (ht : 0 < t) :
        HasDerivAt F ((Vdot t + c * V t) * Real.exp (c * t)) t := by
      have he : HasDerivAt (fun x => Real.exp (c * x)) (Real.exp (c * t) * c) t := by
        simpa using ((hasDerivAt_id t).const_mul c).exp
      convert (hD t ht).mul he using 1
      ring
    have hAnti : AntitoneOn F (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hF.continuousOn
      · rw [interior_Ici]
        exact fun t ht => (hFD t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        rw [(hFD t ht).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hDle t ht]) (Real.exp_pos _).le
    intro t ht
    have h := hAnti self_mem_Ici ht ht
    change V t * Real.exp (c * t) ≤ V 0 * Real.exp (c * 0) at h
    rw [mul_zero, Real.exp_zero, mul_one] at h
    have hE := mul_le_mul_of_nonneg_right h (Real.exp_pos (-c * t)).le
    rw [mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring,
      Real.exp_zero, mul_one] at hE
    exact hE
  refine ⟨γ, hγ, c, hc, fun t ht => ?_⟩
  have hSum (s : ℝ) := (rayleigh_vertical_sine_parseval (w s) (hw s)).add
    ((rayleigh_vertical_sine_parseval (θ s) (hθ s)).mul_left γ)
  refine hasSum_mono (hSum t) ((hSum 0).mul_right (Real.exp (-c * t))) ?_
  intro n
  have h := mul_le_mul_of_nonneg_left (hMode n t ht) (show (0 : ℝ) ≤ 2 by norm_num)
  dsimp only
  nlinarith only [h]

end Coelestis.ContinuumMechanics
