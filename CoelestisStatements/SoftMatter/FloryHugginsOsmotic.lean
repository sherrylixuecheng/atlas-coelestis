import Stoodfast.Chemistry.Colligative

/-!
# PS-108 · Flory–Huggins osmotic pressure: van 't Hoff limit, second virial coefficient, theta condition

A binary Flory–Huggins lattice solution of chains of length `N ≥ 1` (lattice sites per chain)
in a monomeric solvent, with lattice site volume `v > 0`, Boltzmann constant `k > 0`,
temperature `T > 0` and interaction parameter `χ`. At polymer volume fraction `φ` the
osmotic pressure is

  `Π v/(k T) = −ln(1 − φ) − (1 − 1/N) φ − χ φ²`.

This is the vendored `Stoodfast.Chemistry.floryHugginsPi` with the gas constant read as `k`
and the solvent molar volume read as the site volume `v`. Upstream derives it as
`Π = −(∂ΔG_mix/∂n₁)/V₁` from the PS-02 free energy of mixing
(`Stoodfast.Chemistry.floryHuggins_of_mixing`, catalogue TH-20.7); this file does not
repeat that derivation and starts from the formula. With the number concentration of
chains `c = φ/(N v)`, `Π(c) = floryHugginsPi k T v N χ (N v c)`.

## Main results

* `reducedOsmotic_virial`: `Π v/(k T) − (φ/N + (1/2 − χ) φ²) = O(φ³)` as `φ → 0`
  (explicit bound `2|φ|³` for `|φ| < 1/2`).
* `osmotic_virial_concentration`: `Π/(k T) − (c + A₂ c²) = O(c³)` as `c → 0`, with
  `A₂ = (1/2 − χ) N² v` (`secondVirial`), so `A₂ ∝ (1/2 − χ)`.
* `secondVirial_unique`: `A₂` is the only `B` with `Π/(k T) − c − B c² = o(c²)`; this
  identifies `secondVirial` as the second virial coefficient rather than defining it so.
* `vantHoff_limit`: `Π/(c k T) → 1` as `c → 0`, `c ≠ 0` (van 't Hoff law for chains).
* `secondVirial_eq_zero_iff`, `theta_condition`: `A₂ = 0` iff `χ = 1/2`, i.e.
  `Π/(k T) − c = o(c²)` iff `χ = 1/2` (theta solvent).
* `secondVirial_pos_iff`: `A₂ > 0` iff `χ < 1/2` (good solvent).

## Not covered

The derivation of the Flory–Huggins free energy itself (PS-02), the derivation of `Π` from it
(imported as TH-20.7), the third virial coefficient (TH-20.9 gives the `φ³/3` term upstream),
temperature dependence of `χ` and the theta temperature, polydispersity, concentration
fluctuations and excluded-volume corrections beyond mean-field lattice theory, and the
relation between `A₂` and the chain's excluded volume or coil size.

Catalogue id: PS-108 (direction 53).
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.SoftMatter

open Stoodfast.Chemistry Filter Asymptotics Real
open scoped Topology

/-- Reduced Flory–Huggins osmotic pressure `Π v/(k T) = −ln(1 − φ) − (1 − 1/N) φ − χ φ²`
at polymer volume fraction `φ`. -/
def reducedOsmotic (N χ φ : ℝ) : ℝ :=
  -(log (1 - φ) + (1 - 1 / N) * φ + χ * φ ^ 2)

/-- Flory–Huggins osmotic pressure at chain number concentration `c` (chains per volume):
the volume fraction is `φ = N v c`. -/
def osmoticPressureConc (k T v N χ c : ℝ) : ℝ :=
  floryHugginsPi k T v N χ (N * v * c)

/-- Second virial coefficient in number-concentration units, `A₂ = (1/2 − χ) N² v`. -/
def secondVirial (v N χ : ℝ) : ℝ :=
  (1 / 2 - χ) * N ^ 2 * v

/-- The vendored Flory–Huggins osmotic pressure is `k T/v` times the reduced one. -/
theorem floryHugginsPi_eq_reduced (k T v N χ φ : ℝ) :
    floryHugginsPi k T v N χ φ = k * T / v * reducedOsmotic N χ φ := by
  sorry

/-- **Virial expansion in the volume fraction:**
`Π v/(k T) = φ/N + (1/2 − χ) φ² + O(φ³)` as `φ → 0`. -/
theorem reducedOsmotic_virial (N χ : ℝ) :
    (fun φ => reducedOsmotic N χ φ - (φ / N + (1 / 2 - χ) * φ ^ 2))
      =O[𝓝 0] fun φ => φ ^ 3 := by
  sorry

/-- **Virial expansion in the chain number concentration:**
`Π/(k T) = c + A₂ c² + O(c³)` as `c → 0`, with `A₂ = (1/2 − χ) N² v`. -/
theorem osmotic_virial_concentration {k T v N χ : ℝ} (hk : 0 < k) (hT : 0 < T) (hv : 0 < v)
    (hN : 1 ≤ N) :
    (fun c => osmoticPressureConc k T v N χ c / (k * T) - (c + secondVirial v N χ * c ^ 2))
      =O[𝓝 0] fun c => c ^ 3 := by
  sorry

/-- **Uniqueness of the second virial coefficient:** `A₂` is the only coefficient `B` with
`Π/(k T) − c − B c² = o(c²)` as `c → 0`. -/
theorem secondVirial_unique {k T v N χ : ℝ} (hk : 0 < k) (hT : 0 < T) (hv : 0 < v)
    (hN : 1 ≤ N) (B : ℝ) :
    (fun c => osmoticPressureConc k T v N χ c / (k * T) - (c + B * c ^ 2))
        =o[𝓝 0] (fun c => c ^ 2) ↔ B = secondVirial v N χ := by
  sorry

/-- **van 't Hoff limit for chains:** `Π/(c k T) → 1` as `c → 0`, `c ≠ 0`. -/
theorem vantHoff_limit {k T v N χ : ℝ} (hk : 0 < k) (hT : 0 < T) (hv : 0 < v)
    (hN : 1 ≤ N) :
    Tendsto (fun c => osmoticPressureConc k T v N χ c / (c * k * T)) (𝓝[≠] 0) (𝓝 1) := by
  sorry

/-- **Theta condition:** the second virial coefficient vanishes exactly at `χ = 1/2`. -/
theorem secondVirial_eq_zero_iff {v N χ : ℝ} (hv : 0 < v) (hN : 1 ≤ N) :
    secondVirial v N χ = 0 ↔ χ = 1 / 2 := by
  sorry

/-- **Good solvent:** the second virial coefficient is positive exactly when `χ < 1/2`. -/
theorem secondVirial_pos_iff {v N χ : ℝ} (hv : 0 < v) (hN : 1 ≤ N) :
    0 < secondVirial v N χ ↔ χ < 1 / 2 := by
  sorry

/-- **Theta solvent, intrinsic form:** `Π/(k T) − c = o(c²)` as `c → 0` iff `χ = 1/2`. -/
theorem theta_condition {k T v N χ : ℝ} (hk : 0 < k) (hT : 0 < T) (hv : 0 < v)
    (hN : 1 ≤ N) :
    (fun c => osmoticPressureConc k T v N χ c / (k * T) - c) =o[𝓝 0] (fun c => c ^ 2) ↔
      χ = 1 / 2 := by
  sorry

end Coelestis.SoftMatter
