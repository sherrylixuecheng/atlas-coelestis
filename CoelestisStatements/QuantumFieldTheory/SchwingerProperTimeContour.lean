import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedTransverseAssembly
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Causal pole contributions to the spinor Schwinger rate

In 3+1 dimensions with positive field scale `b = |eE|` and mass `m`,
take the vacuum- and charge-subtracted one-loop proper-time integrand
from Dunne, arXiv:hep-th/0406216, Eq. (1.23), with its time variable
rescaled by `b`. Integrate along the positive real axis with clockwise
upper semicircles at the positive poles. The real-axis segments have
zero imaginary part, and the derivative of the sine denominator
determines the limit of each arc. Shrink the arcs at fixed pole count,
then remove the pole-count cutoff. Match twice this imaginary part to
a cofinal diagonal of switched finite-box vacuum-persistence products.
The prepared Dirac modes come from the global Landau–Zener initial-value
solution at an exact negative-energy spinor.

The proper-time representation and the causal contour are physical
inputs. Constructing the operator determinant, taking a limit of the
real part and proving regulator-independent joint convergence are
outside this result. Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Renormalized spinor one-loop integrand in dimensionful proper time. -/
noncomputable def schwingerProperTimeKernel (b m : ℝ) (z : ℂ) : ℂ :=
  -(Complex.exp (-(m : ℂ) ^ 2 * z) / (8 * (Real.pi : ℂ) ^ 2 * z ^ 3)) *
    ((b : ℂ) * z * Complex.cos ((b : ℂ) * z) / Complex.sin ((b : ℂ) * z) -
      1 + ((b : ℂ) * z) ^ 2 / 3)

/-- Positive pole with zero-based index `n`. -/
noncomputable def schwingerProperTimePole (b : ℝ) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * Real.pi / b

/-- Integral on the upper arc from `p - r` to `p + r`. The integrand
contains the derivative of the parametrized path. -/
noncomputable def schwingerProperTimeUpperArc (b m p r : ℝ) : ℂ :=
  ∫ θ in Real.pi..0,
    ((circleMap (p : ℂ) r θ - (p : ℂ)) *
      schwingerProperTimeKernel b m (circleMap (p : ℂ) r θ)) * Complex.I

/-- Finite contour from `δ` through the first `N` poles, ending half a
pole spacing past the last pole. For the contour interpretation,
`0 < δ ≤ π/(2b)` and `0 < r < π/(2b)`. -/
noncomputable def schwingerProperTimeContour (b m δ r : ℝ) (N : ℕ) : ℂ :=
  let h := Real.pi / (2 * b)
  let K := schwingerProperTimeKernel b m
  (∫ x in δ..h, K (x : ℂ)) +
    ∑ n ∈ Finset.range N,
      let p := schwingerProperTimePole b n
      (∫ x in p - h..p - r, K (x : ℂ)) + schwingerProperTimeUpperArc b m p r +
        (∫ x in p + r..p + h, K (x : ℂ))

/-- Twice the imaginary part under the ordered causal contour prescription.
The positive-field limit assertions below certify the
use of `limUnder` at each stage. -/
noncomputable def schwingerCausalProperTimeDecay (b m δ : ℝ) : ℝ :=
  limUnder atTop (fun N : ℕ => limUnder (𝓝[>] (0 : ℝ))
    (fun r => 2 * (schwingerProperTimeContour b m δ r N).im))

/-- The simple-pole coefficient follows from differentiating the sine
denominator. The vacuum and charge subtractions contribute zero. -/
theorem schwinger_proper_time_residue (b m : ℝ) (hb : 0 < b) (n : ℕ) :
    let p := schwingerProperTimePole b n
    Tendsto (fun z : ℂ => (z - (p : ℂ)) * schwingerProperTimeKernel b m z)
      (𝓝[≠] (p : ℂ)) (𝓝 ((-(Real.exp (-m ^ 2 * p) / (8 * Real.pi ^ 2 * p ^ 2)) : ℝ) : ℂ)) := by
  sorry

/-- Shrinking the common indentation radius at fixed pole count gives
the partial Schwinger series for twice the contour's imaginary part. -/
theorem schwinger_proper_time_cutoff_imaginary (b m δ : ℝ) (hb : 0 < b) (N : ℕ) :
    Tendsto (fun r => 2 * (schwingerProperTimeContour b m δ r N).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑ n ∈ Finset.range N,
        Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2)) := by
  sorry

/-- The pole-count limit exists and gives the stated causal imaginary
action density, with the normalized spinor Schwinger coefficient. -/
theorem schwinger_causal_proper_time_decay (b m δ : ℝ) (hb : 0 < b) :
    Tendsto (fun N : ℕ => limUnder (𝓝[>] (0 : ℝ))
      (fun r => 2 * (schwingerProperTimeContour b m δ r N).im))
      atTop (𝓝 (schwingerCausalProperTimeDecay b m δ)) ∧
    schwingerCausalProperTimeDecay b m δ =
      b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
        Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2 := by
  sorry

/-- Exact negative-band preparation has a global normalized Dirac
solution for every longitudinal momentum and positive transverse mass. -/
theorem schwinger_switched_prepared_mode (b k M : ℝ) (hb : 0 < b) (hM : 0 < M) :
    ∃ u v : ℝ → ℂ, IsSchwingerDiracMode b k M u v ∧
      (∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1) ∧
      schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0 := by
  sorry

/-- Choose global Dirac modes in the exact negative-energy state at pulse
start. The normalized finite switched products of those modes along a
cofinal diagonal have the same log loss as twice the causal imaginary
action density. -/
theorem schwinger_switched_transverse_proper_time (b m δ : ℝ) (hb : 0 < b) (hm : 0 < m)
    (mesh : ℕ → Finset (ℤ × ℤ)) (L T r : ℕ → ℕ → ℝ) (Npos Nneg : ℕ → ℕ → ℕ)
    (hL : ∀ n s, 0 < L n s) (hT : ∀ n s, 0 < T n s)
    (hr : ∀ n s, 0 < r n s) (hWidth : ∀ n s, 2 * r n s ≤ T n s)
    (hSchedules : ∀ n, Tendsto (L n) atTop atTop ∧ Tendsto (T n) atTop atTop ∧
      Tendsto (r n) atTop atTop ∧ Tendsto (fun s => r n s / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => (b * r n s) ^ 2 / T n s) atTop (𝓝 0) ∧
      Tendsto (fun s => L n s * T n s) atTop atTop)
    (hMesh : Tendsto (fun n => schwingerTransverseMeshReference b m n (mesh n)) atTop
      (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' j : ℕ,
        Real.exp (-(j + 1 : ℝ) * Real.pi * m ^ 2 / b) / (j + 1 : ℝ) ^ 2))) :
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n s (k : ℤ) => (2 * Real.pi / L n s) * (k : ℝ)
    (∀ n s j, j ∈ mesh n → 2 * M n j ≤ b * r n s) →
    ∃ (u v : ℕ → ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) (stage : ℕ → ℕ),
      (∀ n s j k, IsSchwingerDiracMode b (p n s k) (M n j) (u n s j k) (v n s j k) ∧
        (∀ t, Complex.normSq (u n s j k t) + Complex.normSq (v n s j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n s k) (M n j) (u n s j k 0) (v n s j k 0) = 0) ∧
      Tendsto stage atTop atTop ∧
      Tendsto (fun n => L n (stage n)) atTop atTop ∧
      Tendsto (fun n => T n (stage n)) atTop atTop ∧
      Tendsto (fun n => r n (stage n)) atTop atTop ∧
      Tendsto (fun n => schwingerSwitchedMeshRate b m (L n (stage n)) (T n (stage n)) (r n (stage n))
        (Npos n (stage n)) (Nneg n (stage n)) n (mesh n) (u n (stage n)) (v n (stage n))) atTop
        (𝓝 (schwingerCausalProperTimeDecay b m δ)) := by
  sorry

end Coelestis.QuantumFieldTheory
