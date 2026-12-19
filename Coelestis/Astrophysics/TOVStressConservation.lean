import Lightlike.GR.Schwarzschild
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# AC-10 · Radial stress conservation for a static perfect fluid

In a diagonal areal-radius chart with `gₜₜ = -exp(2Φ)`, the mixed
perfect-fluid stress has entries `(-ρ,p,p,p)`. Contract its coordinate
covariant derivative and compute the surviving Christoffel symbol from
the lapse. The radial conservation equation is `p' = -(ρ+p)Φ'`.
The radial Einstein curvature components remain separate.
Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Coelestis.Astrophysics

open Lightlike Matrix

/-- Mixed stress tensor of a static isotropic perfect fluid in its rest frame. -/
def tovMixedStress (density pressure : ℝ → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal fun i => if i = 0 then -density (x 1) else pressure (x 1)

/-- Coordinate covariant divergence of a mixed rank-two tensor. -/
noncomputable def tovMixedDiv (g T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (j : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, (pd i (fun y => T y i j) x +
    ∑ k, (christoffel g i i k x * T x k j - christoffel g k i j x * T x i k))

/-- Conservation of the geometric perfect-fluid stress gives the radial
pressure gradient from the logarithmic lapse. -/
theorem tov_pressure_of_covariant_conservation
    (d : (Fin 4 → ℝ) → Fin 4 → ℝ) (density pressure lapse : ℝ → ℝ)
    (x : Fin 4 → ℝ) {p' Φ' : ℝ}
    (hd : ∀ i, d x i ≠ 0)
    (htt : ∀ y, d y 0 = -Real.exp (2 * lapse (y 1)))
    (hp : HasDerivAt pressure p' (x 1)) (hΦ : HasDerivAt lapse Φ' (x 1))
    (hConserved : tovMixedDiv (fun y => diagonal (d y)) (tovMixedStress density pressure) 1 x = 0) :
    HasDerivAt pressure (-(density (x 1) + pressure (x 1)) * Φ') (x 1) := by
  have hpd {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (x 1)) :
      pd 1 (fun y => f (y 1)) x = f' := by
    simp [pd, (hasFDerivAt_coord 1 hf).fderiv]
  have hp' := hpd hp
  have hΦ' : pd 1 (fun y => d y 0) x = -(Real.exp (2 * lapse (x 1)) * (2 * Φ')) := by
    simp_rw [htt]
    exact hpd (((hΦ.const_mul 2).exp).neg)
  have hΓ : christoffel (fun y => diagonal (d y)) 0 0 1 x = Φ' := by
    rw [christoffel_diagonal d x hd]
    norm_num
    rw [hΦ', htt]
    field_simp [Real.exp_ne_zero]
  simp [tovMixedDiv, tovMixedStress, Fin.sum_univ_four, pd, diagonal_apply] at hConserved
  have hpCoord : fderiv ℝ (fun y : Fin 4 → ℝ => pressure (y 1)) x (Pi.single 1 1) = p' := hp'
  rw [hpCoord, hΓ] at hConserved
  exact hp.congr_deriv (by linarith)

end Coelestis.Astrophysics
