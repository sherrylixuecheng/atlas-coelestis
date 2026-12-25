import Coelestis.ParticlePhysics.YangMillsConstantBackground

/-!
# Tests for PP-13: one-loop Yang–Mills in a covariantly constant background

Witnesses that the flux-quantization hypotheses of `landau_plane_heat_trace` hold together
(`e = B = 1`, `Lₓ = 2π`, `L_y = 1`, `N = 1`), and known answers: the plane factor is `1` with no
field, the fluctuation field strength in a zero background is the commutator, the
background-gauge condition vanishes for a zero background, the Seeley–DeWitt value for one
component with `b = 1`, `e = 1` is `1/3`, a `2×2` Grassmann Gaussian gives `det = -2`, and a unit
Gaussian has bosonic weight `-½ log 2π`.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics.YangMillsConstantBackground

open Matrix Coelestis.ParticlePhysics

/-- The flux-quantization hypotheses are jointly satisfiable. -/
example : ∃ e B Lx Ly : ℝ, ∃ N : ℕ, 0 < Lx ∧ 0 < Ly ∧ 0 < N ∧
    e * B * Lx * Ly = 2 * Real.pi * N ∧ 0 < e * B :=
  ⟨1, 1, 2 * Real.pi, 1, 1, by positivity, one_pos, one_pos, by push_cast; ring, by norm_num⟩

/-- No field: the plane factor is `1`. -/
example (s : ℝ) : planeFactor 0 s = 1 := by simp [planeFactor]

/-- Zero background: the field strength of the fluctuation is its commutator. -/
example (a : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (μ ν : Fin 4) :
    fluctFieldStrength (fun _ => 0) (fun _ _ => 0) a μ ν = a μ * a ν - a ν * a μ := by
  simp [fluctFieldStrength]

/-- Zero background: the background-gauge condition vanishes identically. -/
example (a : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    backgroundGauge (adjointCovDeriv (fun _ => 0)) a = 0 := by
  simp [backgroundGauge, adjointCovDeriv]

/-- One component with `b = 1`, `e = 1`: `-1/6 + 1/2 = 1/3`. -/
example : seeleyDeWittA2 (planeCurvature (k := 1) (fun _ => 1)) (diagonal fun _ => ((1 : ℝ) : ℂ)) =
    ((1 / 3 : ℝ) : ℂ) := by
  rw [seeleyDeWittA2_plane]
  norm_num

/-- A `2×2` Grassmann Gaussian: `(θ₁ + 2θ₂)(3θ₁ + 4θ₂) = -2 θ₁θ₂`. -/
example : ExteriorAlgebra.ιMulti ℂ 2 (fun i => (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℂ) i) =
    (-2 : ℂ) • ExteriorAlgebra.ιMulti ℂ 2 (fun i => Pi.basisFun ℂ (Fin 2) i) := by
  rw [grassmann_wedge_det, det_fin_two_of]
  norm_num

/-- A unit Gaussian in one dimension has `-log Z = -½ log 2π`. -/
example : -Real.log (∫ x : Fin 1 → ℝ, Real.exp (-(x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x))
    / (2 * 1))) = -(1 / 2) * Real.log (2 * Real.pi) := by
  rw [boson_gaussian_weight 1 PosDef.one]
  simp

end CoelestisTest.ParticlePhysics.YangMillsConstantBackground
