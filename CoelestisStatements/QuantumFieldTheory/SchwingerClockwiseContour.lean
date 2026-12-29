import CoelestisStatements.QuantumFieldTheory.SchwingerEuclideanHeatTrace
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Integrated clockwise boundary of the spinor proper-time kernel

At positive clockwise continuation parameter the proper-time pole
lattice is below the positive real axis. After multiplying proper
time by the complex field, a finite positive real segment and its
upper indentations fit in a disk in the right half-plane. The
holomorphic primitive on that disk proves equality of the rotated
real and indented path integrals. At a fixed nonzero indentation
radius, compact-path dominated convergence then takes the clockwise
boundary value. The ordered pole limit yields the causal imaginary
part from the rotated real integrals.

At positive mass the real-axis integrals also converge absolutely at
positive continuation parameter. A horizontal contour at fixed positive
height has an integrable tail uniformly through the clockwise boundary.

Dunne, arXiv:hep-th/0406216, Eqs. (1.18) and (1.23)–(1.25),
describes the magnetic and causal electric proper-time formulas.
This result concerns continuation of the renormalized proper-time
integrals. An independent Lorentzian continuum in–out determinant
requires a separate construction.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace Coelestis.QuantumFieldTheory

/-- The real-axis integral with `N` poles in its limiting electric
interval. Its upper endpoint is halfway between the last retained
pole and its successor. -/
noncomputable def schwingerClockwiseRealIntegral (b m cutoff ε : ℝ) (N : ℕ) : ℂ :=
  ∫ x in cutoff..((2 * (N : ℝ) + 1) * (Real.pi / (2 * b))),
    schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ)

/-- The same finite cutoff with upper indentations, evaluated before
taking the clockwise electric boundary value. -/
noncomputable def schwingerClockwiseIndentedIntegral (b m cutoff ε r : ℝ) (N : ℕ) : ℂ :=
  let h := Real.pi / (2 * b)
  let K := schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * Complex.I) m
  (∫ x in cutoff..h, K (x : ℂ)) + ∑ n ∈ Finset.range N,
    let p := schwingerProperTimePole b n
    (∫ x in p - h..p - r, K (x : ℂ)) +
      (∫ θ in Real.pi..0,
        ((circleMap (p : ℂ) r θ - (p : ℂ)) * K (circleMap (p : ℂ) r θ)) * Complex.I) +
      (∫ x in p + r..p + h, K (x : ℂ))

/-- The absolutely convergent real-axis proper-time integral at positive
clockwise continuation parameter and positive mass. -/
noncomputable def schwingerClockwiseInfiniteIntegral (b m cutoff ε : ℝ) : ℂ :=
  ∫ x in Set.Ioi cutoff,
    schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ)

/-- Exact clockwise deformation at each positive continuation
parameter, with the upper arcs oriented from left to right. -/
theorem schwinger_clockwise_finite_deformation (b m cutoff ε r : ℝ) (N : ℕ)
    (hb : 0 < b) (hε : 0 < ε) (hCutoff : 0 < cutoff) (hCutoffh : cutoff ≤ Real.pi / (2 * b))
    (hr : 0 < r) (hrh : r < Real.pi / (2 * b)) :
    schwingerClockwiseRealIntegral b m cutoff ε N =
      schwingerClockwiseIndentedIntegral b m cutoff ε r N := by
  sorry

/-- The finite rotated real integral tends to the actual causal contour
at fixed nonzero indentation radius. -/
theorem schwinger_clockwise_finite_boundary (b m cutoff r : ℝ) (N : ℕ)
    (hb : 0 < b) (hCutoff : 0 < cutoff) (hCutoffh : cutoff ≤ Real.pi / (2 * b))
    (hr : 0 < r) (hrh : r < Real.pi / (2 * b)) :
    Tendsto (fun ε => schwingerClockwiseRealIntegral b m cutoff ε N) (𝓝[>] (0 : ℝ))
      (𝓝 (schwingerProperTimeContour b m cutoff r N)) := by
  sorry

/-- Taking the clockwise boundary before removing the pole-count cutoff
gives twice the causal imaginary density with the existing normalization. -/
theorem schwinger_clockwise_ordered_decay (b m cutoff : ℝ) (hb : 0 < b)
    (hCutoff : 0 < cutoff) (hCutoffh : cutoff ≤ Real.pi / (2 * b)) :
    Tendsto (fun N : ℕ => limUnder (𝓝[>] (0 : ℝ))
      (fun ε => 2 * (schwingerClockwiseRealIntegral b m cutoff ε N).im))
      atTop (𝓝 (schwingerCausalProperTimeDecay b m cutoff)) := by
  sorry

/-- At every positive clockwise parameter the real proper-time kernel is
absolutely integrable above the positive lower cutoff. -/
theorem schwinger_clockwise_real_integrable (b m cutoff ε : ℝ) (hm : 0 < m)
    (hCutoff : 0 < cutoff) (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ =>
      schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ))
      (Set.Ioi cutoff) := by
  sorry

/-- Removing the proper-time cutoff at each positive clockwise parameter,
then taking the electric boundary, gives the same causal imaginary density
as the finite-first contour prescription. -/
theorem schwinger_clockwise_infinite_decay (b m cutoff : ℝ) (hb : 0 < b) (hm : 0 < m)
    (hCutoff : 0 < cutoff) (hCutoffh : cutoff ≤ Real.pi / (2 * b)) :
    Tendsto (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m cutoff ε).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (schwingerCausalProperTimeDecay b m cutoff)) := by
  sorry

end Coelestis.QuantumFieldTheory
