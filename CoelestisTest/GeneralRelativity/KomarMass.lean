import Coelestis.GeneralRelativity.KomarMass
import Coelestis.GeneralRelativity.ReissnerNordstrom

/-!
# Tests for GR-25 · Komar mass

* **Non-vacuity of Part I.** The Euclidean plane (constant metric `1`, chart `U = ℝ²`) is a
  coordinate metric, the rotation field `ξ = −y dx + x dy` is a smooth Killing covector
  (`∇_x ξ_y = 1 = −∇_y ξ_x`), and the Killing identity then forces `∇∇ξ = 0` (flat space).
  The dilation `ξ = x dx` is not Killing (`∇_x ξ_x = 1`), so the predicate is not vacuous.
* **Known answers for Part II.** The angular integral `∫₀^π |sin θ| dθ = 2`; the Komar integral of
  the Reissner–Nordström metric (GR-21) is `M − Q²/r`, so it depends on the sphere outside a
  charged source (the electromagnetic field is not vacuum); for `M = 1`, `Q = 0`, every sphere
  gives `1`.
* **Non-vacuity of the shell hypotheses.** For Schwarzschild with `M = 1` the shell
  `3 ≤ r ≤ 4` satisfies all regularity hypotheses of `ss_komar_gauss`, and the volume integral of
  the Komar Ricci density over it vanishes, as it must in vacuum.
-/

open GRLab Matrix Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity.Test.KomarMass

open Coelestis.GeneralRelativity

/-! ## Part I: flat plane -/

/-- The Euclidean plane: constant identity metric. -/
private def flatPlane : MetricFn 2 := fun _ => 1

private theorem flatPlane_isCoordMetric : Lightlike.IsCoordMetric flatPlane Set.univ where
  isOpen := isOpen_univ
  symm _ _ := Matrix.transpose_one
  isUnit_det _ _ := by simp [flatPlane]
  smooth _ _ := contDiffOn_const

/-- The rotation field `ξ_a = (−y, x)`. -/
private def rotation (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![-(y 1), y 0]

/-- The dilation field `ξ_a = (x, 0)`. -/
private def dilation (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![y 0, 0]

private theorem rotation_smooth : ∀ b, ContDiffOn ℝ ∞ (fun y => rotation y b) Set.univ := by
  intro b
  fin_cases b
  · simp only [rotation, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
  · simp only [rotation, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; fun_prop

private theorem flatPlane_christoffel (x : Fin 2 → ℝ) (a b c : Fin 2) :
    christoffel flatPlane x a b c = 0 :=
  christoffel_eq_zero_of_const (G := 1) (fun _ => rfl) x a b c

private theorem rotation_covDeriv (x : Fin 2 → ℝ) (a b : Fin 2) :
    killingCovDeriv flatPlane rotation x a b = ![![0, 1], ![-1, 0]] a b := by
  unfold killingCovDeriv
  simp only [flatPlane_christoffel, zero_mul, Finset.sum_const_zero, sub_zero]
  fin_cases a <;> fin_cases b <;> simp [rotation, komar_pderiv_neg, pderiv_coord]

private theorem rotation_isKilling : IsKillingCovectorOn flatPlane rotation Set.univ := by
  intro x _ a b
  rw [rotation_covDeriv, rotation_covDeriv]
  fin_cases a <;> fin_cases b <;> simp

private theorem dilation_not_killing : ¬ IsKillingCovectorOn flatPlane dilation Set.univ := by
  intro h
  have h00 := h 0 (Set.mem_univ _) 0 0
  have hK : killingCovDeriv flatPlane dilation 0 0 0 = 1 := by
    unfold killingCovDeriv
    simp [flatPlane_christoffel, dilation, pderiv_coord]
  rw [hK] at h00
  norm_num at h00

/-- The Killing identity in flat space: `∇_a∇_b ξ_c = 0` for the rotation field. -/
private theorem rotation_secondDeriv (x : Fin 2 → ℝ) (a b c : Fin 2) :
    killingCovDerivTwo flatPlane rotation x a b c = 0 := by
  rw [killing_identity flatPlane_isCoordMetric rotation_smooth rotation_isKilling
    (Set.mem_univ x)]
  simp [riemann_eq_zero_of_christoffel_eq_zero (fun y => flatPlane_christoffel y)]

/-! ## Part II: known answers -/

private theorem abs_sin_integral : ∫ θ in (0 : ℝ)..π, |sin θ| = 2 := komar_integral_abs_sin

/-- **Reissner–Nordström**: the Komar integral is `M − Q²/r`. -/
private theorem reissnerNordstrom_komar (M Q t : ℝ) {r : ℝ} (hr : 0 < r) (hf : rnLapse M Q r ≠ 0) :
    komarIntegral (rnMetric M Q) (staticTimeCovector (rnMetric M Q)) t r = M - Q ^ 2 / r := by
  unfold rnMetric
  rw [ss_komarIntegral (f₁ := rnLapseD M Q) t hr hf (hasDerivAt_rnLapse M Q hr.ne')]
  simp only [rnLapseD]
  field_simp

private theorem reissnerNordstrom_komar_depends :
    komarIntegral (rnMetric 1 1) (staticTimeCovector (rnMetric 1 1)) 0 4 ≠
      komarIntegral (rnMetric 1 1) (staticTimeCovector (rnMetric 1 1)) 0 8 := by
  rw [reissnerNordstrom_komar 1 1 0 (by norm_num) (by norm_num [rnLapse]),
    reissnerNordstrom_komar 1 1 0 (by norm_num) (by norm_num [rnLapse])]
  norm_num

/-- With `Q = 0` every sphere gives the mass. -/
private theorem schwarzschild_komar_one (t : ℝ) {r : ℝ} (hr : 0 < r) (hHorizon : r ≠ 2) :
    komarIntegral (Lightlike.schMetric 1) (staticTimeCovector (Lightlike.schMetric 1)) t r = 1 :=
  schwarzschild_komarMass 1 t hr (by simpa using hHorizon)

/-! ## Shell hypotheses for Schwarzschild, `M = 1`, `3 ≤ r ≤ 4` -/

private def schLapse (r : ℝ) : ℝ := 1 - 2 / r
private def schLapseD (r : ℝ) : ℝ := 2 / r ^ 2
private def schLapseDD (r : ℝ) : ℝ := -(4 / r ^ 3)

private theorem schLapse_hasDerivAt {r : ℝ} (hr : r ≠ 0) : HasDerivAt schLapse (schLapseD r) r := by
  unfold schLapse schLapseD
  have h := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_const r (2 : ℝ)).div (hasDerivAt_id' r) hr)
  convert h using 1
  field_simp
  ring

private theorem schLapseD_hasDerivAt {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt schLapseD (schLapseDD r) r := by
  unfold schLapseD schLapseDD
  have h := (hasDerivAt_const r (2 : ℝ)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)
  convert h using 1
  field_simp
  ring

private theorem shell_static : ∀ s ∈ Set.Icc (3 : ℝ) 4, 0 < schLapse s := by
  intro s hs
  have h3 : (3 : ℝ) ≤ s := hs.1
  unfold schLapse
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

private theorem shell_deriv : ∀ s ∈ Set.Icc (3 : ℝ) 4, ∀ᶠ u in 𝓝 s, HasDerivAt schLapse (schLapseD u) u := by
  intro s hs
  filter_upwards [continuousAt_id.eventually_ne (show s ≠ 0 by linarith [hs.1])] with u hu
  exact schLapse_hasDerivAt hu

private theorem shell_deriv2 : ∀ s ∈ Set.Icc (3 : ℝ) 4, HasDerivAt schLapseD (schLapseDD s) s :=
  fun s hs => schLapseD_hasDerivAt (by linarith [hs.1])

private theorem shell_cont : ContinuousOn schLapseDD (Set.Icc 3 4) := by
  intro s hs
  have : s ≠ 0 := by linarith [hs.1]
  unfold schLapseDD
  fun_prop (disch := simp [this])

/-- The Gauss law applies on the shell, and the volume term vanishes (vacuum). -/
private theorem shell_volume_zero :
    komarVolumeIntegral (komarRicciDensity (ssMetric schLapse) staticTimeVector) 0 3 4 = 0 := by
  rw [← ss_komar_gauss 0 (by norm_num) (by norm_num) shell_static shell_deriv shell_deriv2
    shell_cont]
  rw [ss_komarIntegral (f₁ := schLapseD) 0 (by norm_num) (by norm_num [schLapse])
      (schLapse_hasDerivAt (by norm_num)),
    ss_komarIntegral (f₁ := schLapseD) 0 (by norm_num) (by norm_num [schLapse])
      (schLapse_hasDerivAt (by norm_num))]
  norm_num [schLapseD]

end Coelestis.GeneralRelativity.Test.KomarMass
