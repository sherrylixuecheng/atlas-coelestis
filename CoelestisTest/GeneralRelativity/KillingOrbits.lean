import Coelestis.GeneralRelativity.KillingOrbits

/-!
# Tests for GR-49 · Killing conserved quantities and Schwarzschild orbit structure

* **Non-vacuity of Part I.** In the Euclidean plane (constant metric `1`), the straight line
  `s ↦ x₀ + s w` with zero acceleration satisfies the lowered geodesic equation, the translation
  `∂_0` is Killing (GR-49.3), and GR-49.2 gives a constant charge; its value is `w 0`.
* **Non-vacuity of the Schwarzschild hypotheses.** A point of the exterior chart (the constant
  curve at `(0, 4M, π/2, 0)` with zero velocity and acceleration) satisfies all hypotheses of
  GR-49.4. This only shows that the hypotheses are consistent; it is not a moving orbit.
* **Known answers.** At the ISCO `r = 6M` with `L² = 12M²` the timelike potential is critical,
  `V₁(6M) = 8/9` (so `E² = 8/9`), and `V₁″(6M) = 0`; the null potential is critical at `r = 3M`.
-/

open Lightlike Matrix Real Filter Topology Set

noncomputable section

namespace Coelestis.GeneralRelativity.Test.KillingOrbits

open Coelestis.GeneralRelativity

/-! ## Part I: straight lines in the flat plane -/

/-- Known answer: the charge of `∂_0` for the Euclidean metric is the `0`-component of `w`. -/
private theorem flat_charge (x w : Fin 2 → ℝ) :
    killingCharge (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ Pi.single 0 1) x w = w 0 := by
  simp [killingCharge, Matrix.one_apply, Fin.sum_univ_two, Pi.single_apply]

/-- Witness: a straight line in the flat plane satisfies the hypotheses of GR-49.2. -/
private theorem flat_line_charge_const (x₀ w : Fin 2 → ℝ) (τ₀ τ₁ : ℝ) :
    ∀ τ ∈ Icc τ₀ τ₁,
      killingCharge (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ Pi.single 0 1)
          (x₀ + τ • w) w =
        killingCharge (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ Pi.single 0 1)
          (x₀ + τ₀ • w) w := by
  have hq : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + s • w) w τ := fun τ ↦ by
    simpa only [id_eq, one_smul] using HasDerivAt.const_add x₀ ((hasDerivAt_id τ).smul_const w)
  refine killingCharge_const (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ Pi.single 0 1)
    (fun s ↦ x₀ + s • w) (fun _ ↦ w) (fun _ _ ↦ 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x i j
    rcases eq_or_ne i j with h | h
    · subst h; rfl
    · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h.symm]
  · intro _ _ _ _
    exact differentiableAt_const _
  · intro _ _ _
    exact differentiableAt_const _
  · intro τ _
    exact hq τ
  · intro τ _ j
    exact hasDerivAt_const τ (w j)
  · intro τ _
    unfold IsLoweredGeodesicAt
    intro i
    simp [metricChristoffelLower, fderiv_const_apply]
  · intro τ _
    exact isCoordKillingAt_of_translationInvariant _ 0 (fun _ _ ↦ rfl) _
      (fun _ _ ↦ differentiableAt_const _)

/-! ## Part II: Schwarzschild -/

/-- The point `(0, 4M, π/2, 0)` lies in the exterior chart. -/
private theorem ext_point_mem {M : ℝ} (hM : 0 < M) : (![0, 4 * M, π / 2, 0] : Fin 4 → ℝ) ∈ schU M :=
  ⟨by simp; linarith, by simp [pi_pos], by simp; linarith [pi_pos]⟩

/-- Witness: the hypotheses of GR-49.4 hold together (constant curve in the exterior). -/
private theorem schwarzschild_hypotheses_witness {M : ℝ} (hM : 0 < M) :
    ∀ τ ∈ Icc (0 : ℝ) 1,
      schwarzschildEnergy M ![0, 4 * M, π / 2, 0] 0 =
          schwarzschildEnergy M ![0, 4 * M, π / 2, 0] 0 ∧
        schwarzschildAngularMomentum ![0, 4 * M, π / 2, 0] 0 =
          schwarzschildAngularMomentum ![0, 4 * M, π / 2, 0] 0 :=
  schwarzschild_energy_angularMomentum_conserved hM (fun _ ↦ ![0, 4 * M, π / 2, 0])
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ ext_point_mem hM)
    (fun τ _ ↦ hasDerivAt_const τ _) (fun τ _ _ ↦ hasDerivAt_const τ _)
    (fun _ _ ↦ by
      unfold IsLoweredGeodesicAt
      intro i
      simp)

/-- Known answer: `r = 6M` with `L² = 12M²` is a timelike circular orbit. -/
private theorem isco_circular {M L : ℝ} (hM : 0 < M) (hL : L ^ 2 = 12 * M ^ 2) :
    deriv (schwarzschildVeff M 1 L) (6 * M) = 0 := by
  rw [timelike_circular_iff (by positivity), hL]
  ring

/-- Known answer: the ISCO energy `E² = V₁(6M) = 8/9`. -/
private theorem isco_energy {M L : ℝ} (hM : 0 < M) (hL : L ^ 2 = 12 * M ^ 2) :
    schwarzschildVeff M 1 L (6 * M) = 8 / 9 := by
  have hM' : M ≠ 0 := hM.ne'
  unfold schwarzschildVeff
  rw [hL]
  field_simp
  ring

/-- Known answer: the ISCO is marginally stable, `V₁″(6M) = 0`. -/
private theorem isco_marginal {M L : ℝ} (hM : 0 < M) (hL : L ^ 2 = 12 * M ^ 2) :
    deriv (deriv (schwarzschildVeff M 1 L)) (6 * M) = 0 :=
  (timelike_circular_stability hM (by linarith) (isco_circular hM hL)).2.mpr rfl

/-- Known answer: for `M = 1`, `L = 1` the photon sphere is at `r = 3`. -/
private theorem photon_sphere_three : deriv (schwarzschildVeff 1 0 1) 3 = 0 :=
  (null_circular_iff one_ne_zero (by norm_num)).mpr (by norm_num)

end Coelestis.GeneralRelativity.Test.KillingOrbits
