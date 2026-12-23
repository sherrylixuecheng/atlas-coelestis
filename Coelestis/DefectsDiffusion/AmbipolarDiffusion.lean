import Coelestis.DefectsDiffusion.NernstEinstein

/-!
# Ambipolar diffusion of two charged species (DD-01 extension)

Two mobile species of charges `q₁ = z₁ e` and `q₂ = z₂ e` (charge numbers `z₁, z₂ ≠ 0`, unit
charge `e`) move in one dimension. In defect chemistry they are, for example, a cation vacancy
and an electron hole in an oxide, or the two ions of a salt; in a plasma they are ions
(`z₁ = 1`) and electrons (`z₂ = −1`). Each species carries the drift–diffusion (Nernst–Planck)
particle flux of DD-01 (`particleFlux`, with absolute mobility `B_i`, drift velocity per unit
force, and the sign convention `E = −φ'`):

  `J_i = −D_i n_i' + B_i n_i (z_i e) E`.

In plasma notation the electrical mobility is `μ_i = e |z_i| B_i`, so the drift term is
`± μ_i n_i E`.

**Ambipolar coupling.** Assume local electroneutrality `z₁ n₁ + z₂ n₂ = 0` everywhere (so also
`z₁ n₁' + z₂ n₂' = 0`, `deriv_of_neutral`) and zero electric current at the point `x`,
written as `z₁ J₁ + z₂ J₂ = 0` (the current density is `e` times this). The current condition
fixes the self-consistent (ambipolar) field

  `e n₁ E = (D₁ − D₂) n₁' / (B₁ z₁ − B₂ z₂)`   (`ambipolar_field`),

and eliminating `E` leaves both species diffusing with one coefficient (`ambipolar_flux`):

  `J₁ = −D_a n₁'`, `J₂ = −D_a n₂'`,  `D_a = (B₁ z₁ D₂ − B₂ z₂ D₁) / (B₁ z₁ − B₂ z₂)`.

With the Einstein relation `D_i = B_i k T` for both species,
`D_a = D₁ D₂ (z₁ − z₂) / (z₁ D₁ − z₂ D₂)` (`ambipolarDiffusivity_einstein`); for a 1:1 pair
(`z₁ = 1`, `z₂ = −1`) this is `2 D₁ D₂ / (D₁ + D₂)`. In plasma notation, with ion and electron
mobilities `μ_i = e B₁`, `μ_e = e B₂`, `D_a = (μ_i D_e + μ_e D_i) / (μ_i + μ_e)`
(`ambipolarDiffusivity_ion_electron`). For identical species parameters `D_a = D`
(`ambipolarDiffusivity_same`). The denominator `B₁ z₁ − B₂ z₂` is positive for opposite charges
`z₁ > 0 > z₂` and positive mobilities (`ambipolar_den_pos`).

Setting and assumptions (explicit hypotheses): one dimension, two dilute species with constant
`D_i`, `B_i`, linear response; `z₁ ≠ 0`, `z₂ ≠ 0`; the nonzero denominator
`B₁ z₁ − B₂ z₂ ≠ 0` (`z₁ D₁ − z₂ D₂ ≠ 0` in the Einstein form); neutrality on the whole line and
zero current at `x`. The results are pointwise algebra at `x`; no differentiability of the
profiles is assumed (the derivatives are Mathlib's `deriv`), and the field result needs no
`n₁ x ≠ 0` or `e ≠ 0`.

Proof sketch: neutrality makes `n₂ = (−z₁/z₂) n₁`, so `n₂' = (−z₁/z₂) n₁'`. Substituting into
`z₁ J₁ + z₂ J₂` gives `z₁ ((D₂ − D₁) n₁' + (B₁ z₁ − B₂ z₂) e n₁ E) = 0`, which yields the field;
substituting the field back into `J₁` and `J₂` is linear algebra (`linear_combination`).

Not covered: the time-dependent ambipolar diffusion equation `∂n/∂t = D_a n''` and its
solutions, more than two species, unequal species temperatures in the Einstein form
(`T_e ≠ T_i`), the `μ_e ≫ μ_i` limit, magnetized plasmas and the stellarator ambipolar radial
field, departures from neutrality within the Debye length, concentration-dependent
coefficients and activity corrections, and Wagner's oxidation flux (DD-25 takes the ambipolar
coefficient as given). Sources to be checked (textbook ambipolar diffusion in plasma physics and
in solid-state ionics).

Catalogue id: DD-26 (extension of DD-01). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- Ambipolar diffusion coefficient `D_a = (B₁ z₁ D₂ − B₂ z₂ D₁) / (B₁ z₁ − B₂ z₂)` of two
species with diffusion coefficients `D_i`, absolute mobilities `B_i` and charge numbers `z_i`. -/
noncomputable def ambipolarDiffusivity (D₁ D₂ B₁ B₂ z₁ z₂ : ℝ) : ℝ :=
  (B₁ * z₁ * D₂ - B₂ * z₂ * D₁) / (B₁ * z₁ - B₂ * z₂)

/-- Local electroneutrality `z₁ n₁ + z₂ n₂ = 0` on the whole line also balances the gradients:
`z₁ n₁' + z₂ n₂' = 0` (no differentiability needed). -/
theorem deriv_of_neutral {n₁ n₂ : ℝ → ℝ} {z₁ z₂ : ℝ} (hz₂ : z₂ ≠ 0)
    (hNeutral : ∀ y, z₁ * n₁ y + z₂ * n₂ y = 0) (x : ℝ) :
    z₁ * deriv n₁ x + z₂ * deriv n₂ x = 0 := by
  have hn₂ : n₂ = fun y => -z₁ / z₂ * n₁ y := by
    funext y
    rw [div_mul_eq_mul_div, eq_div_iff hz₂]
    linear_combination hNeutral y
  rw [hn₂, deriv_const_mul_field]
  calc z₁ * deriv n₁ x + z₂ * (-z₁ / z₂ * deriv n₁ x)
      = z₁ * deriv n₁ x - z₂ / z₂ * (z₁ * deriv n₁ x) := by ring
    _ = 0 := by rw [div_self hz₂]; ring

/-- Ambipolar field: under neutrality and zero current, the self-consistent field `E = −φ'`
satisfies `e n₁ E = (D₁ − D₂) n₁' / (B₁ z₁ − B₂ z₂)`. -/
theorem ambipolar_field {n₁ n₂ φ : ℝ → ℝ} {D₁ D₂ B₁ B₂ z₁ z₂ e x : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hDen : B₁ * z₁ - B₂ * z₂ ≠ 0)
    (hNeutral : ∀ y, z₁ * n₁ y + z₂ * n₂ y = 0)
    (hZeroCurrent : z₁ * particleFlux D₁ B₁ (z₁ * e) n₁ φ x
      + z₂ * particleFlux D₂ B₂ (z₂ * e) n₂ φ x = 0) :
    e * n₁ x * -(deriv φ x) = (D₁ - D₂) * deriv n₁ x / (B₁ * z₁ - B₂ * z₂) := by
  have hN := hNeutral x
  have hNd := deriv_of_neutral hz₂ hNeutral x
  unfold particleFlux at hZeroCurrent
  rw [eq_div_iff hDen]
  have h : z₁ * (e * n₁ x * -(deriv φ x) * (B₁ * z₁ - B₂ * z₂) - (D₁ - D₂) * deriv n₁ x) = 0 := by
    linear_combination hZeroCurrent + D₂ * hNd - B₂ * z₂ * e * (-(deriv φ x)) * hN
  have h' := (mul_eq_zero.mp h).resolve_left hz₁
  linear_combination h'

/-- Ambipolar diffusion: under local neutrality and zero current both species diffuse with the
common coefficient `D_a`, `J₁ = −D_a n₁'` and `J₂ = −D_a n₂'`. -/
theorem ambipolar_flux {n₁ n₂ φ : ℝ → ℝ} {D₁ D₂ B₁ B₂ z₁ z₂ e x : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hDen : B₁ * z₁ - B₂ * z₂ ≠ 0)
    (hNeutral : ∀ y, z₁ * n₁ y + z₂ * n₂ y = 0)
    (hZeroCurrent : z₁ * particleFlux D₁ B₁ (z₁ * e) n₁ φ x
      + z₂ * particleFlux D₂ B₂ (z₂ * e) n₂ φ x = 0) :
    particleFlux D₁ B₁ (z₁ * e) n₁ φ x =
        -ambipolarDiffusivity D₁ D₂ B₁ B₂ z₁ z₂ * deriv n₁ x ∧
      particleFlux D₂ B₂ (z₂ * e) n₂ φ x =
        -ambipolarDiffusivity D₁ D₂ B₁ B₂ z₁ z₂ * deriv n₂ x := by
  have hN := hNeutral x
  have hNd := deriv_of_neutral hz₂ hNeutral x
  have hF := ambipolar_field hz₁ hz₂ hDen hNeutral hZeroCurrent
  rw [eq_div_iff hDen] at hF
  have hDa : ambipolarDiffusivity D₁ D₂ B₁ B₂ z₁ z₂ * (B₁ * z₁ - B₂ * z₂) =
      B₁ * z₁ * D₂ - B₂ * z₂ * D₁ := by
    unfold ambipolarDiffusivity
    exact div_mul_cancel₀ _ hDen
  unfold particleFlux
  constructor
  · apply mul_right_cancel₀ hDen
    linear_combination (B₁ * z₁) * hF + deriv n₁ x * hDa
  · apply mul_left_cancel₀ (mul_ne_zero hz₂ hDen)
    linear_combination
      (-D₂ * (B₁ * z₁ - B₂ * z₂)
          + ambipolarDiffusivity D₁ D₂ B₁ B₂ z₁ z₂ * (B₁ * z₁ - B₂ * z₂)) * hNd
        + (B₂ * z₂ * (B₁ * z₁ - B₂ * z₂) * e * (-(deriv φ x))) * hN
        - (B₂ * z₂ * z₁) * hF - (z₁ * deriv n₁ x) * hDa

/-- Einstein form: if `D_i = B_i k T` for both species, then
`D_a = D₁ D₂ (z₁ − z₂) / (z₁ D₁ − z₂ D₂)`. -/
theorem ambipolarDiffusivity_einstein {D₁ D₂ B₁ B₂ z₁ z₂ k T : ℝ}
    (hEinstein₁ : D₁ = B₁ * k * T) (hEinstein₂ : D₂ = B₂ * k * T)
    (hDen : z₁ * D₁ - z₂ * D₂ ≠ 0) :
    ambipolarDiffusivity D₁ D₂ B₁ B₂ z₁ z₂ = D₁ * D₂ * (z₁ - z₂) / (z₁ * D₁ - z₂ * D₂) := by
  have hDenB : B₁ * z₁ - B₂ * z₂ ≠ 0 := by
    intro h
    apply hDen
    rw [hEinstein₁, hEinstein₂]
    linear_combination (k * T) * h
  unfold ambipolarDiffusivity
  rw [div_eq_div_iff hDenB hDen, hEinstein₁, hEinstein₂]
  ring

/-- Plasma form: for ions (`z₁ = 1`) and electrons (`z₂ = −1`) with electrical mobilities
`μ_i = e B₁`, `μ_e = e B₂`, `D_a = (μ_i D_e + μ_e D_i) / (μ_i + μ_e)`. -/
theorem ambipolarDiffusivity_ion_electron {Di De μi μe e : ℝ} (he : e ≠ 0)
    (hμ : μi + μe ≠ 0) :
    ambipolarDiffusivity Di De (μi / e) (μe / e) 1 (-1) = (μi * De + μe * Di) / (μi + μe) := by
  have hDen : μi / e * 1 - μe / e * -1 ≠ 0 := by
    rw [show μi / e * 1 - μe / e * -1 = (μi + μe) / e by ring]
    exact div_ne_zero hμ he
  unfold ambipolarDiffusivity
  rw [div_eq_div_iff hDen hμ]
  ring

/-- For identical species parameters (`D₁ = D₂ = D`, `B₁ = B₂ = B ≠ 0`, `z₁ ≠ z₂`) the
ambipolar coefficient is `D`. -/
theorem ambipolarDiffusivity_same {D B z₁ z₂ : ℝ} (hB : B ≠ 0) (hz : z₁ ≠ z₂) :
    ambipolarDiffusivity D D B B z₁ z₂ = D := by
  have hDen : B * z₁ - B * z₂ ≠ 0 := by
    rw [← mul_sub]
    exact mul_ne_zero hB (sub_ne_zero.mpr hz)
  unfold ambipolarDiffusivity
  rw [div_eq_iff hDen]
  ring

/-- For opposite charges `z₁ > 0 > z₂` and positive mobilities the denominator
`B₁ z₁ − B₂ z₂` is positive, so the nonzero-denominator hypothesis holds. -/
theorem ambipolar_den_pos {B₁ B₂ z₁ z₂ : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hz₁ : 0 < z₁)
    (hz₂ : z₂ < 0) : 0 < B₁ * z₁ - B₂ * z₂ := by
  have h₁ := mul_pos hB₁ hz₁
  have h₂ := mul_pos hB₂ (neg_pos.mpr hz₂)
  nlinarith

end Coelestis.DefectsDiffusion
