import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Darken equations: interdiffusion coefficient and Kirkendall marker velocity (DD-07)

A binary substitutional alloy of atoms `A` and `B` interdiffuses along one direction `x`.
Concentrations `c_A(x)`, `c_B(x)` (moles per volume) add up to a constant total `c > 0`
(constant molar volume, no vacancy build-up), so the mole fractions are `x_A = c_A/c` and
`x_B = c_B/c = 1 − x_A`.

**Intrinsic fluxes.** Relative to the crystal lattice (the frame of inert Kirkendall markers),
each species obeys Fick's first law with its own intrinsic diffusion coefficient:
`J_A = −D_A ∂c_A/∂x`, `J_B = −D_B ∂c_B/∂x`. The coefficients may vary with position (through
composition); they enter pointwise.

**Laboratory frame.** The lattice moves with velocity `v(x)` relative to the laboratory frame,
so the laboratory fluxes are `J_A + v c_A` and `J_B + v c_B`. The laboratory frame is the one in
which the total flux vanishes (no net volume flow at constant molar volume).

**Results.**
* DD-07.1 `labFrameFlux_add_eq_zero_iff`: the total laboratory flux vanishes at `x` if and only
  if the lattice (marker) velocity is Darken's `v = (D_A − D_B) ∂x_A/∂x`.
* DD-07.2 `labFrameFlux_A_eq_darken`: with this velocity the laboratory flux of `A` is
  `−D̃ ∂c_A/∂x` with Darken's interdiffusion coefficient `D̃ = x_B D_A + x_A D_B`.
* DD-07.3 `labFrameFlux_B_eq_darken`: the laboratory flux of `B` is `−D̃ ∂c_B/∂x` with the same
  `D̃`, so one interdiffusion coefficient describes both species.
* DD-07.4 `darken_fick_second_law`: for time-dependent profiles, if `c_A` obeys the continuity
  equation in the laboratory frame (in which the total flux vanishes), then
  `∂c_A/∂t = ∂/∂x (D̃ ∂c_A/∂x)`.

Assumptions (all explicit): one dimension, two species only, positive constant total concentration
`c > 0` (hypothesis `c_A + c_B = c` at every point), Fick-type intrinsic fluxes relative to the
lattice, laboratory frame defined by zero total flux.

Not covered: Darken's second relation `D_i = D_i* (1 + ∂ln γ_i/∂ln x_i)` linking intrinsic and
tracer coefficients through the thermodynamic factor; Manning's vacancy-wind correction;
molar-volume changes, vacancy supersaturation and pore formation (Kirkendall voids); the
Boltzmann–Matano analysis of measured profiles (DD-02); and more than two components. The
marker velocity is the lattice velocity at a given position; the parabolic marker shift
`x_K ∝ √t` of a diffusion couple is not derived.

Proof sketch: `c_B = c − c_A` gives `∂c_B = −∂c_A` and `∂x_A = ∂c_A / c`. The total laboratory
flux is `(D_B − D_A) ∂c_A + v c`, which vanishes iff `v = (D_A − D_B) ∂c_A / c`. Substituting,
`J_A + v c_A = −∂c_A (D_A − x_A (D_A − D_B)) = −(x_B D_A + x_A D_B) ∂c_A`, and similarly for `B`.
Fick's second law follows by rewriting the flux in the continuity equation.

Catalogue id: DD-07 (depends on CE-06, Fick's laws).
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- Intrinsic (lattice-frame) Fick flux `−D(x) ∂c/∂x` of one species with intrinsic diffusion
coefficient `D` and concentration profile `c`. -/
noncomputable def intrinsicFlux (D c : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D x * deriv c x

/-- Laboratory-frame flux of one species: its intrinsic flux plus convection `v c` with the
lattice, which moves with velocity `v(x)` relative to the laboratory. -/
noncomputable def labFrameFlux (D c v : ℝ → ℝ) (x : ℝ) : ℝ :=
  intrinsicFlux D c x + v x * c x

/-- Mole fraction `c_i(x)/c` of a species with concentration profile `c_i` in an alloy of
constant total concentration `c`. -/
noncomputable def moleFraction (ci : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  ci x / c

/-- Darken's interdiffusion coefficient `D̃ = x_B D_A + x_A D_B`. -/
def darkenInterdiffusivity (DA DB xA xB : ℝ) : ℝ :=
  xB * DA + xA * DB

/-- Darken's lattice (Kirkendall marker) velocity `v = (D_A − D_B) ∂x_A/∂x`. -/
noncomputable def darkenMarkerVelocity (DA DB cA : ℝ → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  (DA x - DB x) * deriv (moleFraction cA c) x

lemma deriv_of_sum_const {cA cB : ℝ → ℝ} {c : ℝ} (hsum : ∀ x, cA x + cB x = c) (x : ℝ) :
    deriv cB x = -deriv cA x := by
  have hB : cB = fun y => c - cA y := by
    funext y; rw [← hsum y]; ring
  rw [hB, deriv_const_sub]

lemma deriv_moleFraction (cA : ℝ → ℝ) (c x : ℝ) :
    deriv (moleFraction cA c) x = deriv cA x / c := by
  have : moleFraction cA c = fun y => cA y / c := rfl
  rw [this, deriv_div_const]

/-- DD-07.1. With constant total concentration, the total laboratory-frame flux vanishes at `x`
if and only if the lattice moves with Darken's marker velocity `v = (D_A − D_B) ∂x_A/∂x`. -/
theorem labFrameFlux_add_eq_zero_iff {DA DB cA cB v : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∀ x, cA x + cB x = c) (x : ℝ) :
    labFrameFlux DA cA v x + labFrameFlux DB cB v x = 0 ↔
      v x = darkenMarkerVelocity DA DB cA c x := by
  have hB := deriv_of_sum_const hsum x
  have hxsum := hsum x
  have key : labFrameFlux DA cA v x + labFrameFlux DB cB v x =
      c * (v x - darkenMarkerVelocity DA DB cA c x) := by
    unfold labFrameFlux intrinsicFlux darkenMarkerVelocity
    rw [deriv_moleFraction, hB]
    field_simp
    linear_combination (v x) * hxsum
  rw [key, mul_eq_zero, sub_eq_zero]
  exact or_iff_right (ne_of_gt hc)

/-- DD-07.2. When the lattice moves with Darken's marker velocity, the laboratory-frame flux of
`A` is `−D̃ ∂c_A/∂x` with Darken's interdiffusion coefficient `D̃ = x_B D_A + x_A D_B`. -/
theorem labFrameFlux_A_eq_darken {DA DB cA cB : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∀ x, cA x + cB x = c) (x : ℝ) :
    labFrameFlux DA cA (darkenMarkerVelocity DA DB cA c) x =
      -darkenInterdiffusivity (DA x) (DB x) (moleFraction cA c x) (moleFraction cB c x) *
        deriv cA x := by
  have hxsum := hsum x
  unfold labFrameFlux intrinsicFlux darkenMarkerVelocity
  rw [deriv_moleFraction]
  unfold darkenInterdiffusivity moleFraction
  field_simp
  linear_combination (DA x * deriv cA x) * hxsum

/-- DD-07.3. With the same marker velocity, the laboratory-frame flux of `B` is `−D̃ ∂c_B/∂x`
with the same interdiffusion coefficient `D̃ = x_B D_A + x_A D_B`. -/
theorem labFrameFlux_B_eq_darken {DA DB cA cB : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∀ x, cA x + cB x = c) (x : ℝ) :
    labFrameFlux DB cB (darkenMarkerVelocity DA DB cA c) x =
      -darkenInterdiffusivity (DA x) (DB x) (moleFraction cA c x) (moleFraction cB c x) *
        deriv cB x := by
  have hB := deriv_of_sum_const hsum x
  have hxsum := hsum x
  unfold labFrameFlux intrinsicFlux darkenMarkerVelocity
  rw [deriv_moleFraction, hB]
  unfold darkenInterdiffusivity moleFraction
  field_simp
  linear_combination (-(DB x * deriv cA x)) * hxsum

/-- DD-07.4. Lab-frame Fick's second law with Darken's coefficient. Let `c_A(t, x)` and
`c_B(t, x)` add up to the constant `c ≠ 0`, let the lattice velocity `v(t, x)` make the total
laboratory flux vanish, and let `c_A` obey the laboratory-frame continuity equation
`∂c_A/∂t = −∂J_A^lab/∂x`. Then `∂c_A/∂t = ∂/∂x (D̃ ∂c_A/∂x)` with `D̃ = x_B D_A + x_A D_B`. -/
theorem darken_fick_second_law {DA DB cA cB v : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hsum : ∀ t x, cA t x + cB t x = c)
    (hlab : ∀ t x, labFrameFlux (DA t) (cA t) (v t) x + labFrameFlux (DB t) (cB t) (v t) x = 0)
    (hcont : ∀ t x, HasDerivAt (fun s => cA s x)
      (-deriv (labFrameFlux (DA t) (cA t) (v t)) x) t) (t x : ℝ) :
    deriv (fun s => cA s x) t =
      deriv (fun y => darkenInterdiffusivity (DA t y) (DB t y) (moleFraction (cA t) c y)
        (moleFraction (cB t) c y) * deriv (cA t) y) x := by
  have hflux : labFrameFlux (DA t) (cA t) (v t) = fun y =>
      -(darkenInterdiffusivity (DA t y) (DB t y) (moleFraction (cA t) c y)
        (moleFraction (cB t) c y) * deriv (cA t) y) := by
    funext y
    have hv : v t = darkenMarkerVelocity (DA t) (DB t) (cA t) c := by
      funext z
      exact (labFrameFlux_add_eq_zero_iff hc (hsum t) z).mp (hlab t z)
    rw [hv, labFrameFlux_A_eq_darken hc (hsum t) y, neg_mul]
  rw [(hcont t x).deriv, hflux, deriv.fun_neg, neg_neg]

end Coelestis.DefectsDiffusion
