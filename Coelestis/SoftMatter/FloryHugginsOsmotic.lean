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

## Proof sketch

Mathlib's `abs_log_sub_add_sum_range_le` bounds `|φ + φ²/2 + ln(1 − φ)|` by `|φ|³/(1 − |φ|)`,
which is at most `2|φ|³` for `|φ| < 1/2`; the reduced pressure minus `φ/N + (1/2 − χ) φ²` is
exactly `−(φ + φ²/2 + ln(1 − φ))`. Composing with `c ↦ N v c` gives the concentration form.
Uniqueness: two `o(c²)` remainders differ by `(B − A₂) c²`, whose quotient by `c²` is the
constant `B − A₂` on the punctured neighbourhood and tends to `0`. The van 't Hoff limit
follows because `Π/(k T) − c = o(c)`.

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
  rw [floryHugginsPi, reducedOsmotic]
  ring

/-- **Virial expansion in the volume fraction:**
`Π v/(k T) = φ/N + (1/2 − χ) φ² + O(φ³)` as `φ → 0`. -/
theorem reducedOsmotic_virial (N χ : ℝ) :
    (fun φ => reducedOsmotic N χ φ - (φ / N + (1 / 2 - χ) * φ ^ 2))
      =O[𝓝 0] fun φ => φ ^ 3 := by
  have hO : (fun φ : ℝ => φ + φ ^ 2 / 2 + log (1 - φ)) =O[𝓝 0] fun φ => φ ^ 3 := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1 / 2)] with φ hφ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hφ
    have hb := abs_log_sub_add_sum_range_le (by linarith : |φ| < 1) 2
    norm_num [Finset.sum_range_succ] at hb
    have h3 : |φ| ^ 3 / (1 - |φ|) ≤ 2 * |φ| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (pow_nonneg (abs_nonneg φ) 3) (by linarith : (0:ℝ) ≤ 1 - 2 * |φ|)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    linarith
  refine (hO.const_mul_left (-1)).congr_left (fun φ => ?_)
  rw [reducedOsmotic]
  ring

/-- **Virial expansion in the chain number concentration:**
`Π/(k T) = c + A₂ c² + O(c³)` as `c → 0`, with `A₂ = (1/2 − χ) N² v`. -/
theorem osmotic_virial_concentration {k T v N χ : ℝ} (hk : 0 < k) (hT : 0 < T) (hv : 0 < v)
    (hN : 1 ≤ N) :
    (fun c => osmoticPressureConc k T v N χ c / (k * T) - (c + secondVirial v N χ * c ^ 2))
      =O[𝓝 0] fun c => c ^ 3 := by
  have hk' : k ≠ 0 := hk.ne'
  have hT' : T ≠ 0 := hT.ne'
  have hv' : v ≠ 0 := hv.ne'
  have hN' : N ≠ 0 := (lt_of_lt_of_le one_pos hN).ne'
  have hlin : Tendsto (fun c : ℝ => N * v * c) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun c : ℝ => N * v * c).tendsto' 0 0 (by simp)
  have h := (reducedOsmotic_virial N χ).comp_tendsto hlin
  have h' : (fun c : ℝ => (N * v * c) ^ 3) =O[𝓝 0] fun c => c ^ 3 :=
    ((isBigO_refl (fun c : ℝ => c ^ 3) (𝓝 0)).const_mul_left ((N * v) ^ 3)).congr_left
      (fun c => by ring)
  refine ((h.trans h').const_mul_left v⁻¹).congr_left (fun c => ?_)
  simp only [Function.comp_apply, osmoticPressureConc, floryHugginsPi_eq_reduced, secondVirial]
  field_simp

/-- **Uniqueness of the second virial coefficient:** `A₂` is the only coefficient `B` with
`Π/(k T) − c − B c² = o(c²)` as `c → 0`. -/
theorem secondVirial_unique {k T v N χ : ℝ} (hk : 0 < k) (hT : 0 < T) (hv : 0 < v)
    (hN : 1 ≤ N) (B : ℝ) :
    (fun c => osmoticPressureConc k T v N χ c / (k * T) - (c + B * c ^ 2))
        =o[𝓝 0] (fun c => c ^ 2) ↔ B = secondVirial v N χ := by
  have hk' : k ≠ 0 := hk.ne'
  have hT' : T ≠ 0 := hT.ne'
  have ho : (fun c => osmoticPressureConc k T v N χ c / (k * T) -
      (c + secondVirial v N χ * c ^ 2)) =o[𝓝 0] fun c => c ^ 2 :=
    (osmotic_virial_concentration hk hT hv hN).trans_isLittleO
      (isLittleO_pow_pow (by norm_num : 2 < 3))
  constructor
  · intro hB
    have hlim := (ho.sub hB).tendsto_div_nhds_zero.mono_left
      (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have hconst : Tendsto (fun _ : ℝ => B - secondVirial v N χ) (𝓝[≠] 0) (𝓝 0) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c hc
      have hc' : c ≠ 0 := hc
      field_simp
      ring
    have hzero := tendsto_nhds_unique tendsto_const_nhds hconst
    linarith
  · intro hB
    rw [hB]
    exact ho

/-- **van 't Hoff limit for chains:** `Π/(c k T) → 1` as `c → 0`, `c ≠ 0`. -/
theorem vantHoff_limit {k T v N χ : ℝ} (hk : 0 < k) (hT : 0 < T) (hv : 0 < v)
    (hN : 1 ≤ N) :
    Tendsto (fun c => osmoticPressureConc k T v N χ c / (c * k * T)) (𝓝[≠] 0) (𝓝 1) := by
  have hk' : k ≠ 0 := hk.ne'
  have hT' : T ≠ 0 := hT.ne'
  have ho : (fun c => osmoticPressureConc k T v N χ c / (k * T) - c) =o[𝓝 0] fun c => c := by
    have h1 := (osmotic_virial_concentration (χ := χ) hk hT hv hN).trans_isLittleO
      (isLittleO_pow_id (by norm_num : 1 < 3))
    have h2 := (isLittleO_pow_id (𝕜 := ℝ) (by norm_num : 1 < 2)).const_mul_left
      (secondVirial v N χ)
    refine (h1.add h2).congr_left (fun c => ?_)
    ring
  have hlim := (ho.tendsto_div_nhds_zero.mono_left
    (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_add 1
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hc' : c ≠ 0 := hc
  field_simp
  ring

/-- **Theta condition:** the second virial coefficient vanishes exactly at `χ = 1/2`. -/
theorem secondVirial_eq_zero_iff {v N χ : ℝ} (hv : 0 < v) (hN : 1 ≤ N) :
    secondVirial v N χ = 0 ↔ χ = 1 / 2 := by
  have hN2 : 0 < N ^ 2 := pow_pos (lt_of_lt_of_le one_pos hN) 2
  unfold secondVirial
  constructor
  · intro h
    have hhalf : 1 / 2 - χ = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact h2
        · exact absurd h2 hN2.ne'
      · exact absurd h1 hv.ne'
    linarith
  · intro h
    rw [h]
    ring

/-- **Good solvent:** the second virial coefficient is positive exactly when `χ < 1/2`. -/
theorem secondVirial_pos_iff {v N χ : ℝ} (hv : 0 < v) (hN : 1 ≤ N) :
    0 < secondVirial v N χ ↔ χ < 1 / 2 := by
  have hNv : 0 < N ^ 2 * v := mul_pos (pow_pos (lt_of_lt_of_le one_pos hN) 2) hv
  have he : secondVirial v N χ = (1 / 2 - χ) * (N ^ 2 * v) := by
    unfold secondVirial
    ring
  rw [he, mul_pos_iff_of_pos_right hNv, sub_pos]

/-- **Theta solvent, intrinsic form:** `Π/(k T) − c = o(c²)` as `c → 0` iff `χ = 1/2`. -/
theorem theta_condition {k T v N χ : ℝ} (hk : 0 < k) (hT : 0 < T) (hv : 0 < v)
    (hN : 1 ≤ N) :
    (fun c => osmoticPressureConc k T v N χ c / (k * T) - c) =o[𝓝 0] (fun c => c ^ 2) ↔
      χ = 1 / 2 := by
  have h := secondVirial_unique (χ := χ) hk hT hv hN 0
  simp only [zero_mul, add_zero] at h
  rw [h, eq_comm, secondVirial_eq_zero_iff hv hN]

end Coelestis.SoftMatter
