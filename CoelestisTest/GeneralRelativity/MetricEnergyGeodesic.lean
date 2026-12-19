import Coelestis.GeneralRelativity.MetricEnergyGeodesic
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Nonconstant one-dimensional metric test for GR-04

At time 1 on the curve q(t) = t, the metric g(q) = q has derivative 1,
with velocity 1 and acceleration 0. The Euler–Lagrange residual is 1/2.
-/

open Coelestis.GeneralRelativity

namespace CoelestisTest.GeneralRelativity

private noncomputable def coordinate : (Fin 1 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (0 : Fin 1)

private def line (t : ℝ) : Fin 1 → ℝ := fun _ ↦ t

private theorem line_hasDerivAt (t : ℝ) : HasDerivAt line (line 1) t := by
  let lineMap : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  exact lineMap.hasDerivAt

private noncomputable def metric (x : Fin 1 → ℝ) (_ _ : Fin 1) : ℝ :=
  coordinate x

example : metricEnergy metric (line 2) (line 3) = 9 := by
  norm_num [metricEnergy, metric, coordinate, line, Fin.sum_univ_one]

example :
    deriv (fun s ↦ metricMomentum metric (line s) (line 1) 0) 1 -
      deriv (fun s : ℝ ↦ metricEnergy metric (line 1 + s • Pi.single 0 1) (line 1)) 0 =
      1 / 2 := by
  have hv (j : Fin 1) : HasDerivAt (fun _ : ℝ ↦ line 1 j) 0 1 := hasDerivAt_const _ _
  rw [metricEnergy_eulerLagrange metric line (fun _ ↦ line 1) 0 1
    (fun _ _ ↦ coordinate) (fun _ _ _ ↦ rfl) (fun _ _ ↦ coordinate.hasFDerivAt) (line_hasDerivAt 1) hv]
  norm_num [metricChristoffelLower, metric, coordinate, line, Fin.sum_univ_one]

example :
    ¬ ∀ i,
      deriv (fun s ↦ metricMomentum metric (line s) (line 1) i) 1 =
        deriv (fun s : ℝ ↦ metricEnergy metric (line 1 + s • Pi.single i 1) (line 1)) 0 := by
  have hv (j : Fin 1) : HasDerivAt (fun _ : ℝ ↦ line 1 j) 0 1 := hasDerivAt_const _ _
  have hmetric : Function.Injective (fun z : Fin 1 → ℝ ↦
      fun i ↦ ∑ j, metric (line 1) i j * z j) := by
    intro z w h
    funext i
    simpa [metric, coordinate, line, Fin.sum_univ_one, Fin.eq_zero i] using congrFun h 0
  have hlower (i j k : Fin 1) :
      (∑ l : Fin 1, metric (line 1) i l * (1 / 2)) =
        metricChristoffelLower (fun _ _ ↦ coordinate) i j k := by
    norm_num [metricChristoffelLower, metric, coordinate, line, Fin.sum_univ_one,
      Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k]
  intro hel
  have hz := (metricEnergy_eulerLagrange_iff_geodesic metric line (fun _ ↦ line 1) 0 1
    (fun _ _ ↦ coordinate) (fun _ _ _ ↦ 1 / 2) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ coordinate.hasFDerivAt) (line_hasDerivAt 1) hv hmetric hlower).1 hel 0
  norm_num [line, Fin.sum_univ_one] at hz

end CoelestisTest.GeneralRelativity
