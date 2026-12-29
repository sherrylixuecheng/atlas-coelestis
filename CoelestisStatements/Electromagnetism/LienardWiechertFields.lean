import CoelestisStatements.Electromagnetism.Larmor
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Off-worldline Liénard–Wiechert electric and magnetic fields (EL-14)

In SI units, differentiate the existing retarded scalar and vector potentials to obtain
`E = −∇Φ − ∂ₜA` and `B = curl A` in Cartesian coordinates. The trajectory is uniformly
subluminal and differentiable, with acceleration at the retarded time of the observation
event. The observation lies off the worldline. The light-cone derivative yields the
inverse-square velocity field and inverse-distance acceleration field, and the curl gives
`B = n × E / c`. The formulas are pointwise and off the source.
-/

set_option autoImplicit false

open scoped NNReal InnerProductSpace Matrix

namespace Coelestis.Electromagnetism

/-- Cartesian cross product on three-dimensional Euclidean space. -/
def lwCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Magnetic field obtained from the Cartesian curl of the vector potential. -/
noncomputable def lwMagneticField (z : ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let partA (i j : Fin 3) :=
    deriv (fun r : ℝ =>
      lwVectorField z (x + r • EuclideanSpace.single i (1 : ℝ)) c ε₀ q t j) 0
  WithLp.toLp 2 ![partA 1 2 - partA 2 1, partA 2 0 - partA 0 2,
    partA 0 1 - partA 1 0]

/-- Off the worldline the differentiated potentials give the separated velocity and
acceleration fields, with the magnetic field obtained by crossing with the retarded
direction and dividing by the speed of light. -/
theorem lw_electric_magnetic_fields
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    {c ε₀ t : ℝ} {k : ℝ≥0} (q : ℝ) (hc : 0 < c) (hε₀ : 0 < ε₀)
    (hk : (k : ℝ) < c) (hz : LipschitzWith k z) (hd : Differentiable ℝ z)
    (hd2 : DifferentiableAt ℝ (deriv z) (lwRetardedTime z x c t))
    (hx : x ≠ z (lwRetardedTime z x c t)) :
    let s := lwRetardedTime z x c t
    let w := x - z s
    let R := ‖w‖
    let n := R⁻¹ • w
    let v := deriv z s
    let a := deriv (deriv z) s
    let κ := 1 - ⟪n, v⟫_ℝ / c
    let d := n - c⁻¹ • v
    let C := q / (4 * Real.pi * ε₀)
    lwElectricField z x c ε₀ q t =
      (C * (1 - ‖v‖ ^ 2 / c ^ 2) / (κ ^ 3 * R ^ 2)) • d +
        (C / (c ^ 2 * κ ^ 3 * R)) • lwCross n (lwCross d a) ∧
      lwMagneticField z x c ε₀ q t = c⁻¹ • lwCross n (lwElectricField z x c ε₀ q t) := by
  sorry

end Coelestis.Electromagnetism
