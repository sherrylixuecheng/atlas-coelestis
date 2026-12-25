import Coelestis.ContinuumMechanics.KolmogorovViscousBalance

namespace Coelestis.ContinuumMechanics

/-- With S₂(r) = r, ν = 1, and ε = 0, the constant third-order profile
has zero corrected flux and satisfies the finite-viscosity formula. -/
example : (6 : ℝ) = 6 * deriv (fun r : ℝ ↦ r) 1 - (4 / 5 : ℝ) * 0 * 1 := by
  simpa only [mul_one] using kolmogorov_viscous_correction (S₂ := fun r ↦ r) (S₃ := fun _ ↦ 6)
    (D₂ := fun _ ↦ 1) (ν := 1) (ε := 0) (R := 2)
    (by norm_num) (fun r _ ↦ hasDerivAt_id r) continuousAt_const
    (by
      intro r _
      convert hasDerivAt_const r (0 : ℝ) using 1 <;> norm_num)
    (r := 1) (by constructor <;> norm_num)

end Coelestis.ContinuumMechanics

/-!
## Tests: the radial balance derived from KHM

A one-dimensional model of the FL-15 two-point data with `ν = G = R = 1`: unit increment,
constant advective term `−2`, Laplacian term `−2`, no pressure, no forcing, trace third moment
`T(s) = −(4/3) s` and `D = 0`; isotropic split `S₃(s) = −(4/5) s`, `B(s) = −(4/15) s`,
`D₂ = P = 0`. Every field of `KHMTrace` and `KHMIsotropy` holds, and the derived law returns
the known four-fifths value.
-/

set_option autoImplicit false

open Set
open scoped InnerProductSpace

namespace Coelestis.ContinuumMechanics

/-- Two-point data satisfying every `KHMTrace` field. -/
noncomputable def fl44A : KHMTrace ℝ 1 1 1 where
  u := fun _ => 1
  dt := fun _ => 0
  adv := fun _ => -2
  pressure := fun _ => 0
  lap := fun _ => -2
  force := fun _ => 0
  T := fun s => -(4 / 3) * s
  D := fun _ => 0
  momentum := by intro r _; norm_num
  stationary := by intro r _; simp
  pressureWork := by intro r _; simp
  transport := by
    intro r _
    convert ((hasDerivAt_id' r).fun_pow 3).const_mul (-(4 / 3 : ℝ)) using 1
    · funext s
      show s ^ 2 * (-(4 / 3) * s) = -(4 / 3) * s ^ 3
      ring
    · simp <;> ring
  diffusion := by
    intro r _
    convert hasDerivAt_const r (0 : ℝ) using 1
    · funext s; simp
    · simp

/-- Isotropic split satisfying every `KHMIsotropy` field. -/
noncomputable def fl44I : KHMIsotropy fl44A where
  S₃ := fun s => -(4 / 5) * s
  D₂ := fun _ => 0
  B := fun s => -(4 / 15) * s
  P := fun _ => 0
  smooth₃ := fun s _ => by fun_prop
  smooth₂ := fun s _ => by fun_prop
  trace₃ := by
    intro s _
    show -(4 / 3) * s = -(4 / 5) * s + 2 * (-(4 / 15) * s)
    ring
  trace₂ := by
    intro s _
    show (0 : ℝ) = 0 + 2 * 0
    norm_num
  mixed := by
    intro s _
    have hd : deriv (fun s : ℝ => -(4 / 5) * s) s = -(4 / 5) := by
      simpa using ((hasDerivAt_id' s).const_mul (-(4 / 5 : ℝ))).deriv
    show 6 * (-(4 / 15) * s) = -(4 / 5) * s + s * deriv (fun s : ℝ => -(4 / 5) * s) s
    rw [hd]; ring
  transverse := by
    intro s _
    show 2 * (0 : ℝ) = 3 * 0 + s * deriv (fun _ : ℝ => (0 : ℝ)) s
    simp

/-- Known answer: the derived law gives `S₃(1/2) − 6 ν D₂(1/2) = −(4/5) · (1/2)`. -/
example : fl44I.S₃ (1 / 2) - 6 * 1 * fl44I.D₂ (1 / 2) = -(4 / 5 : ℝ) * (1 * 1) * (1 / 2) :=
  khm_unforced_viscous_four_fifths fl44I one_pos (fun _ _ => rfl) ⟨by norm_num, by norm_num⟩

/-- Non-vacuity of the derived radial balance in the model. -/
example : HasDerivAt (fun t => t ^ 4 * (fl44I.S₃ t - 6 * 1 * fl44I.D₂ t))
    (-4 * (1 * 1) * (1 / 2 : ℝ) ^ 4) (1 / 2) :=
  khm_unforced_radial_balance fl44I zero_le_one (fun _ _ => rfl) ⟨by norm_num, by norm_num⟩

end Coelestis.ContinuumMechanics
