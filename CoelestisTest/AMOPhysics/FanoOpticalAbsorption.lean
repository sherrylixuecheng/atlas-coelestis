import Coelestis.AMOPhysics.FanoOpticalAbsorption

/-!
# Tests for AM-55 · Driven continuum absorption from the Friedrichs equations

1. **Hypotheses of `fano_optical_elimination` hold together** on concrete data: band `[0, 1]`,
   `E = 0`, `d = t = 1`, zero coupling `c = 0`, `z = i`, `A = -i`, `ψ = 0`.
2. **Known answer for the normalization**: at `w = 1`, `Δ = 0`, `Γ = 1`, `d = 0`, `t = 1`
   (so `ε = 1`, `q = 0`) the normalized absorption is `1 / 2`.

Not covered: a concrete instance of the boundary-limit theorems `fano_optical_absorption` and
`fano_affine_optical_profile`, whose channel equations and limits require explicit band integrals.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.AMOPhysics

-- Test 1: the elimination identity applied to concrete data.
example :
    let selfEnergy := ∫ u in (0 : ℝ)..1, ((((fun _ : ℝ => (0 : ℝ)) u) ^ 2 : ℝ) : ℂ) / (I - (u : ℂ))
    (((1 : ℝ) : ℂ) * (-I) + ((1 : ℝ) : ℂ) *
        (∫ u in (0 : ℝ)..1, (((fun _ : ℝ => (0 : ℝ)) u : ℝ) : ℂ) * (fun _ : ℝ => (0 : ℂ)) u)) *
        (I - ((0 : ℝ) : ℂ) - selfEnergy) =
      (((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * (I - ((0 : ℝ) : ℂ))) ^ 2 -
      (2 * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) ^ 2 * (I - ((0 : ℝ) : ℂ))) *
        (I - ((0 : ℝ) : ℂ) - selfEnergy) :=
  fano_optical_elimination 0 1 0 1 1 (fun _ => 0) I (-I) (fun _ => 0)
    (by simp) (by simp) (by intro u; simp)

-- Test 2: known answer `1 / 2` for the normalized profile at `ε = 1`, `q = 0`.
example :
    let w : ℝ := 1
    let D : ℂ := ((w - 0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I;
    -(Complex.im ((((0 + 1 * w : ℝ) : ℂ) ^ 2 / D) - ((2*0*1 + 1^2*w : ℝ) : ℂ))) /
      (1^2 * 1) = (1 / 2 : ℝ) := by
  dsimp only
  have hz := fano_optical_normalization 1 0 1 0 1 one_pos one_ne_zero
  dsimp only at hz
  rw [hz]
  norm_num

-- Known answer for the sign convention: `-Im(1 / i - 2) = 1`.
example : -((((1 : ℂ) ^ 2 / I - 2).im)) = 1 := by
  norm_num [Complex.div_im]

end Coelestis.AMOPhysics
