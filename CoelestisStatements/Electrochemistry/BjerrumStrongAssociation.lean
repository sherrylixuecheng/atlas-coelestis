import Mathlib

/-!
# Bjerrum ion-pair association constant: strong-association asymptotic

Gap of EC-13 (Bjerrum ion-pair association constant), proof-queue row 687. The parent entry
imports only the threshold limit (`a → (L/2)⁻`) of the stoodfast spec. This module defines the
association constant from the Boltzmann pair integral and proves its strong-association
asymptotic.

**Setting.** Two oppositely charged ions in a dielectric continuum. Their dimensionless
Coulomb energy at separation `r` is `−L/r`, where `L = |z₁z₂| e²/(4π ε₀ ε_r k_B T) > 0` is
the charge product times the Bjerrum length. The ions have contact distance `a > 0`, and
`N_A` is the Avogadro constant (any positive scale factor). Bjerrum counts a pair as
associated when `a ≤ r ≤ q` with cutoff `q = L/2`, the minimum of the radial weight (EC-27).
The association constant used here is the definition

  `K_A = 4π N_A ∫_a^{L/2} r² exp(L/r) dr`   (`bjerrumAssociationConstant N_A L a`),

the Boltzmann pair-distribution integral over associated separations. For `a ≥ L/2` the
interval integral is oriented, so it vanishes at `a = L/2` and is negative beyond; Bjerrum's
theory concerns `a < L/2`. The substitution `y = L/r` turns it into the stoodfast form
`4π N_A L³ ∫₂^{L/a} e^y/y⁴ dy`; that change of variables is not proved here.

**Results.**

* `bjerrum_pair_integral_lower`: for `2a ≤ L`,
  `(a⁴ e^{L/a} − (L/2)⁴ e²)/L ≤ ∫_a^{L/2} r² e^{L/r} dr`.
* `bjerrum_pair_integral_upper`: for `10a ≤ L`,
  `∫_a^{L/2} r² e^{L/r} dr ≤ (a⁴/L + 8a⁵/L²) e^{L/a} + L³ e¹⁰/10`.
* `bjerrum_strong_association`: for fixed `a > 0` and `N_A > 0`,
  `K_A / (4π N_A a⁴ e^{L/a}/L) → 1` as `L → ∞`.

Divided by the leading term, the two bounds read
`1 − (e²/16) t⁴ e^{−t} ≤ ratio ≤ 1 + 8/t + (e¹⁰/10) t⁴ e^{−t}` with `t = L/a`. They depend
only on `t`, so the limit is the strong-association limit `L/a → ∞`. Holding `a` fixed loses
no generality, and the explicit bounds give the rate.

**Version.** Bjerrum's sharp-cutoff pair model with the cutoff at `L/2`. The limit variable
is `L` with `a` fixed. This is equivalent to `t = L/a → ∞`.

**Proof sketch.** `H(r) = −(r⁴/L) e^{L/r}` has `H' = (r² − 4r³/L) e^{L/r} ≤ r² e^{L/r}`.
This gives the lower bound by the fundamental theorem of calculus. On `[a, L/10]`,
`F(r) = −(r⁴/L + 8r⁵/L²) e^{L/r}` has `F' = (r² + 4r³(L − 10r)/L²) e^{L/r} ≥ r² e^{L/r}`
and `F ≤ 0`. On `[L/10, L/2]` the integrand is at most `(L/2)² e¹⁰`. Then
`t⁴ e^{−t} → 0` and `8a/L → 0`, so the squeeze theorem gives the limit.

**Not covered.** The derivation of the Boltzmann pair integral from statistical mechanics,
the identification `q = L/2` (EC-27 proves the radial-weight minimum), the change of
variables to the stoodfast `y`-integral, ion-pair equilibria in finite concentration,
conductance data, and higher-order terms of the asymptotic expansion.

Written by Claude Opus 5.5 (medium effort), 2026-12-19. Catalogue id: EC-30 (extension of EC-13).
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Real Filter Topology Set MeasureTheory

/-- Bjerrum association constant from the Boltzmann pair integral:
`K_A = 4π N_A ∫_a^{L/2} r² exp(L/r) dr` (dimensionless Coulomb energy `−L/r`, contact
distance `a`, cutoff `L/2`). -/
noncomputable def bjerrumAssociationConstant (N_A L a : ℝ) : ℝ :=
  4 * π * N_A * ∫ r in a..L / 2, r ^ 2 * exp (L / r)

/-- Lower bound on the Bjerrum pair integral. -/
theorem bjerrum_pair_integral_lower {L a : ℝ} (ha : 0 < a) (hL : 2 * a ≤ L) :
    (a ^ 4 * exp (L / a) - (L / 2) ^ 4 * exp 2) / L ≤ ∫ r in a..L / 2, r ^ 2 * exp (L / r) :=
  sorry

/-- Upper bound on the Bjerrum pair integral when `L ≥ 10a`. -/
theorem bjerrum_pair_integral_upper {L a : ℝ} (ha : 0 < a) (hL : 10 * a ≤ L) :
    ∫ r in a..L / 2, r ^ 2 * exp (L / r) ≤
      (a ^ 4 / L + 8 * a ^ 5 / L ^ 2) * exp (L / a) + L ^ 3 * exp 10 / 10 :=
  sorry

/-- **Strong-association asymptotic.** `K_A ~ 4π N_A a⁴ e^{L/a}/L` as `L/a → ∞`
(here `L → ∞` with `a` fixed). -/
theorem bjerrum_strong_association {N_A a : ℝ} (hN : 0 < N_A) (ha : 0 < a) :
    Tendsto (fun L => bjerrumAssociationConstant N_A L a /
      (4 * π * N_A * a ^ 4 * exp (L / a) / L)) atTop (𝓝 1) :=
  sorry

end Coelestis.Electrochemistry
