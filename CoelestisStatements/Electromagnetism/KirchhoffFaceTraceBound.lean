import CoelestisStatements.Electromagnetism.KirchhoffScreenFresnel

/-!
# EL-10 · Trace bounds for the five non-screen faces in Kirchhoff's box integral

For a real wavenumber and a complex scalar field, take the outgoing kernel
`G(y) = exp(ik|y|)/(4π|y|)` with the convention of EL-61 and EL-64. A face
at positive coordinate distance `d` from the observation point contributes
at most the integral of `|∂ᵢu| + (|k| + 1/d)|u|` divided by `4πd`.
The five-face estimate uses each face's actual coordinate distance.

The face estimate needs a globally `C²` field, as in the existing finite-box
representation. The field-versus-screen estimate additionally needs the
homogeneous Helmholtz equation on the closed box and an interior observation
point. It controls the contribution of the omitted faces at finite size.
An infinite screen still requires decay or radiation estimates, and replacing
the exact screen traces by aperture data still requires their deviation bound.
Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Trace-size contribution of a rectangle in the coordinate plane `xᵢ = c`.
The positive separation hypothesis belongs to its use as an upper bound. -/
noncomputable def kirchhoffFaceTraceBound (k : ℝ) (u : E3 → ℂ) (x₀ : E3)
    (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) : ℝ :=
  let d := |c - x₀ i|
  (∫ w in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    let y : E3 := WithLp.toLp 2 (Fin.insertNth i c w)
    ‖kirchhoffPartial3 u i y‖ + (|k| + 1 / d) * ‖u y‖) / (4 * Real.pi * d)

/-- A single face contribution is controlled by the traces on that face. -/
theorem norm_kirchhoffBoxFace_le_traceBound (k : ℝ) (u : E3 → ℂ) (x₀ : E3)
    (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ)
    (hu : ContDiff ℝ 2 u) (hSep : c ≠ x₀ i) :
    ‖kirchhoffBoxFace k u x₀ a b i c‖ ≤ kirchhoffFaceTraceBound k u x₀ a b i c := by
  sorry

/-- With the exact screen traces, the field-versus-screen discrepancy is bounded by
the five omitted faces' trace integrals for a Helmholtz field on the box. -/
theorem kirchhoff_box_screen_error_le_traceBound (k z : ℝ) (hz : 0 < z)
    (u : E3 → ℂ) (x : ScreenPlane) (a b : Fin 3 → ℝ) (hu : ContDiff ℝ 2 u)
    (hx0 : a 0 < x 0 ∧ x 0 < b 0) (hx1 : a 1 < x 1 ∧ x 1 < b 1) (hzb : a 2 + z < b 2)
    (hHelmholtz : ∀ y : E3, (∀ i, y i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0) :
    let x₀ := screenPoint3 (a 2 + z) x
    let T := kirchhoffFaceTraceBound k u x₀ a b
    ‖u x₀ - kirchhoffField k z (screenRect a b) (fun r => u (screenPoint3 (a 2) r))
      (fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r)) x‖ ≤
      (T 0 (b 0) + T 0 (a 0)) + (T 1 (b 1) + T 1 (a 1)) + T 2 (b 2) := by
  sorry

end Coelestis.Electromagnetism
