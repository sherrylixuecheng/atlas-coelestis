import Coelestis.Plasma.VlasovCoulombFieldBound
import Coelestis.Plasma.VlasovCharacteristicSupport

/-!
# PL-15 · Short-time self-consistent velocity support for Vlasov–Poisson

A nonnegative phase-space slice bounded by M with velocities inside the
radius S has spatial density at most (4π/3)MS³. Translate the Coulomb
estimate to an arbitrary field point and choose the spatial cutoff 1/S.
This bounds the acceleration by a constant times S². For a supplied
classical characteristic family with a continuous attained maximal
speed covering the support, a first-crossing argument then bounds that
speed on an explicit short time interval. No existence theorem or
long-time control of arbitrary classical solutions is assumed or proved.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Metric Set Filter

/-- The repulsive Coulomb convolution centered at the evaluation point. -/
noncomputable def vlasovUnnormalizedForce (ρ : VlasovVelocity3 → ℝ)
    (x : VlasovVelocity3) : VlasovVelocity3 :=
  -∫ y, ρ (x + y) • vlasovCoulombKernel y

/-- Velocity support and phase-space height control the spatial density. -/
theorem vlasov_density_bounded_by_velocity_ball (f : VlasovVelocity3 → ℝ)
    (M S : ℝ) (hS : 0 < S) (hfM : ∀ v, f v ≤ M) (hf : Integrable f)
    (hSupport : ∀ v, S ≤ ‖v‖ → f v = 0) :
    (∫ v, f v) ≤ (4 * Real.pi / 3) * M * S ^ 3 := by
  have hFar : (∫ v in (ball (0 : VlasovVelocity3) S)ᶜ, f v) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball.compl] with v hv
    apply hSupport v
    simpa [mem_ball_zero_iff] using hv
  have hNear : (∫ v in ball (0 : VlasovVelocity3) S, f v) ≤
      (4 * Real.pi / 3) * M * S ^ 3 := by
    calc
      _ ≤ ∫ _ in ball (0 : VlasovVelocity3) S, M := setIntegral_mono_on hf.integrableOn
        (integrableOn_const (by rw [EuclideanSpace.volume_ball_fin_three]; finiteness))
        measurableSet_ball (fun v _ => hfM v)
      _ = _ := by
        rw [setIntegral_const]
        simp [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal hS.le,
          ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 from by positivity), smul_eq_mul]
        ring
  have hBall : MeasurableSet (ball (0 : VlasovVelocity3) S) := measurableSet_ball
  rw [← integral_add_compl hBall hf, hFar, add_zero]
  exact hNear

/-- A force bound uniform in the spatial evaluation point. -/
theorem vlasov_force_bounded_by_velocity_ball (f : VlasovVelocity3 → VlasovVelocity3 → ℝ)
    (M B S : ℝ) (hM : 0 ≤ M) (hS : 0 < S)
    (hf0 : ∀ x v, 0 ≤ f x v) (hfM : ∀ x v, f x v ≤ M)
    (hf : ∀ x, Integrable (f x))
    (hSupport : ∀ x v, S ≤ ‖v‖ → f x v = 0)
    (hρ : Integrable (fun x => ∫ v, f x v))
    (hMass : (∫ x, ∫ v, f x v) ≤ B) (x : VlasovVelocity3) :
    ‖vlasovUnnormalizedForce (fun y => ∫ v, f y v) x‖ ≤
      ((4 * Real.pi / 3) * (4 * Real.pi) * M + B) * S ^ 2 := by
  let ρ : VlasovVelocity3 → ℝ := fun y => ∫ v, f y v
  let densityBound := (4 * Real.pi / 3) * M * S ^ 3
  have hTranslate : MeasurePreserving (fun y : VlasovVelocity3 => x + y) volume volume :=
    measurePreserving_add_left volume x
  have hTranslated : Integrable (ρ ∘ fun y : VlasovVelocity3 => x + y) :=
    hTranslate.integrable_comp_of_integrable (show Integrable ρ from hρ)
  have h := (vlasov_coulomb_field_bound (fun y => ρ (x + y)) densityBound S⁻¹
    (by dsimp [densityBound]; positivity) (inv_pos.mpr hS)
    (fun y => integral_nonneg (hf0 (x + y)))
    (fun y => vlasov_density_bounded_by_velocity_ball (f (x + y)) M S hS
      (hfM (x + y)) (hf (x + y)) (hSupport (x + y)))
    hTranslated).2
  rw [integral_add_left_eq_self ρ x] at h
  unfold vlasovUnnormalizedForce
  rw [norm_neg]
  change ‖∫ y, ρ (x + y) • vlasovCoulombKernel y‖ ≤ _
  calc
    _ ≤ densityBound * (4 * Real.pi) * S⁻¹ + B / (S⁻¹) ^ 2 :=
      h.trans (add_le_add_right
        (div_le_div_of_nonneg_right hMass (sq_nonneg (S⁻¹))) _)
    _ = _ := by
      dsimp [densityBound]
      field_simp [hS.ne'] <;> ring

/-- The force bound closes a short-time bootstrap for a classical characteristic family. -/
theorem vlasov_velocity_support_short_time {Z : Type*}
    (f : ℝ → VlasovVelocity3 → VlasovVelocity3 → ℝ)
    (position velocity : Z → ℝ → VlasovVelocity3) (speed : ℝ → ℝ)
    (M B S T : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hS : 0 < S) (hT : 0 ≤ T)
    (hSmall : ((4 * Real.pi / 3) * (4 * Real.pi) * M + B) * S ^ 2 * T <
      S - speed 0)
    (hContinuous : Continuous speed)
    (hMax : ∀ t ∈ Icc 0 T, (∀ z, ‖velocity z t‖ ≤ speed t) ∧
      ∃ z, ‖velocity z t‖ = speed t)
    (hf0 : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v)
    (hfM : ∀ t ∈ Icc 0 T, ∀ x v, f t x v ≤ M)
    (hf : ∀ t ∈ Icc 0 T, ∀ x, Integrable (f t x))
    (hSupport : ∀ t ∈ Icc 0 T, ∀ x v, speed t < ‖v‖ → f t x v = 0)
    (hρ : ∀ t ∈ Icc 0 T, Integrable (fun x => ∫ v, f t x v))
    (hMass : ∀ t ∈ Icc 0 T, (∫ x, ∫ v, f t x v) ≤ B)
    (hFlow : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (velocity z)
      (vlasovUnnormalizedForce (fun x => ∫ v, f t x v) (position z t)) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    speed t < S := by
  let C := ((4 * Real.pi / 3) * (4 * Real.pi) * M + B) * S ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  by_contra! hHit
  let hits := Icc 0 T ∩ {s | S ≤ speed s}
  have hClosed : IsClosed hits := isClosed_Icc.inter (isClosed_le continuous_const hContinuous)
  have hNonempty : hits.Nonempty := ⟨t, ht, hHit⟩
  have hBelow : BddBelow hits := ⟨0, fun _ hs => hs.1.1⟩
  obtain ⟨hFirst, hLeast⟩ := hClosed.isLeast_csInf hNonempty hBelow
  let first := sInf hits
  have hFirstTime : first ∈ Icc 0 T := hFirst.1
  obtain ⟨z, hz⟩ := (hMax first hFirstTime).2
  have hDisplacement := vlasov_velocity_displacement (velocity z)
    (fun s => vlasovUnnormalizedForce (fun x => ∫ v, f s x v) (position z s))
    C first hFirstTime.1
    (fun s hs => hFlow s ⟨hs.1, hs.2.trans hFirstTime.2⟩ z) (by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans hFirstTime.2⟩
      have hsSpeed : speed s < S := by
        by_contra! h
        exact (not_le_of_gt hs.2) (hLeast (show s ∈ hits from ⟨hsT, h⟩))
      exact vlasov_force_bounded_by_velocity_ball (f s) M B S hM hS
        (hf0 s hsT) (hfM s hsT) (hf s hsT)
        (fun x v hv => hSupport s hsT x v (hsSpeed.trans_le hv))
        (hρ s hsT) (hMass s hsT) (position z s))
  have hStart : ‖velocity z 0‖ ≤ speed 0 := (hMax 0 ⟨le_rfl, hT⟩).1 z
  have hTriangle : ‖velocity z first‖ ≤
      ‖velocity z first - velocity z 0‖ + ‖velocity z 0‖ := by
    simpa [sub_add_cancel] using norm_add_le (velocity z first - velocity z 0) (velocity z 0)
  have hFirstSpeed : S ≤ speed first := hFirst.2
  rw [hz] at hTriangle
  have hTimeBound := mul_le_mul_of_nonneg_left hFirstTime.2 hC
  change C * T < S - speed 0 at hSmall
  linarith

end Coelestis.Plasma
