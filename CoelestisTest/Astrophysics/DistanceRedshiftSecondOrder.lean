import Coelestis.Astrophysics.DistanceRedshiftSecondOrder
import CoelestisShared.Physlib.Relativity

/-!
# Tests for the second-order distance–redshift expansion (AC-07 gap)

* Milne model `a(t) = c t` (Physlib `FLRW.milne`, hyperbolic geometry): at `t₀ = 1` the Hubble
  constant is `1` and `q₀ = 0` (known answers), the redshift of a source at `τ = 2` is `-1/2`,
  and the luminosity-distance expansion holds with these values (non-vacuity in a curved
  geometry). Exactly, `d_L = (c/H₀)(z + z²/2)` here, matching `(1 - q₀)/2 = 1/2`.
* de Sitter model (Physlib `FLRW.deSitter`, flat, `q₀ = -1`): the proper-distance expansion
  reduces to `H₀ D / c - z = o(z²)`; exactly, `H₀ D / c = z` in de Sitter space.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter Asymptotics Cosmology Cosmology.FLRW.FriedmannEquation
open scoped Topology Time

/-- Known answer: the Milne Hubble constant at `t₀ = 1` is `1`. -/
example (c : SpeedOfLight) : hubbleConstant (FLRW.milne c).a ⟨1⟩ = 1 := by
  show hubbleConstant (milneScaleFactor c) ⟨1⟩ = 1
  unfold hubbleConstant
  rw [deriv_milneScaleFactor]
  simp only [milneScaleFactor]
  have hc : (c : ℝ) ≠ 0 := c.val_pos.ne'
  field_simp

/-- Known answer: in the Milne model, a source emitting at `τ = 2` seen at `t₀ = 1` has
redshift `a(1)/a(2) - 1 = -1/2`. -/
example (c : SpeedOfLight) : (FLRW.milne c).redshift ⟨1⟩ ⟨2⟩ = -1 / 2 := by
  show milneScaleFactor c ⟨1⟩ / milneScaleFactor c ⟨2⟩ - 1 = -1 / 2
  simp only [milneScaleFactor]
  have hc : (c : ℝ) ≠ 0 := c.val_pos.ne'
  field_simp
  norm_num

/-- Non-vacuity in a curved geometry: the luminosity-distance expansion for the Milne model at
`t₀ = 1`, with `H₀ = 1` and `q₀ = 0`. -/
example (c : SpeedOfLight) :
    (fun τ : ℝ => hubbleConstant (FLRW.milne c).a ⟨1⟩ *
          ((1 + (FLRW.milne c).redshift ⟨1⟩ ⟨τ⟩) *
            (FLRW.milne c).properDistance ((FLRW.milne c).transverseComovingDistance
              ((FLRW.milne c).comovingDistance c ⟨τ⟩ ⟨1⟩)) ⟨1⟩) / (c : ℝ)
        - ((FLRW.milne c).redshift ⟨1⟩ ⟨τ⟩ + 1 / 2 * (FLRW.milne c).redshift ⟨1⟩ ⟨τ⟩ ^ 2))
      =o[𝓝 1] fun τ => (FLRW.milne c).redshift ⟨1⟩ ⟨τ⟩ ^ 2 := by
  have hH : hubbleConstant (FLRW.milne c).a ⟨1⟩ ≠ 0 := by
    show hubbleConstant (milneScaleFactor c) ⟨1⟩ ≠ 0
    unfold hubbleConstant
    rw [deriv_milneScaleFactor]
    simp only [milneScaleFactor]
    have hc : (c : ℝ) ≠ 0 := c.val_pos.ne'
    field_simp
    exact one_ne_zero
  have h := flrw_luminosity_distance_redshift_second_order (FLRW.milne c) c
    (t₀ := ⟨1⟩) (show (0 : ℝ) < 1 from one_pos) hH
  have hq : decelerationParameter (FLRW.milne c).a ⟨1⟩ = 0 :=
    decelerationParameter_milneScaleFactor c ⟨1⟩
  rw [hq, sub_zero] at h
  exact h

/-- de Sitter (`q₀ = -1`): the proper-distance expansion has no second-order term. -/
example (c : SpeedOfLight) {Λ : ℝ} (hΛ : 0 < Λ) (t₀ : Time) :
    (fun τ : ℝ =>
        hubbleConstant (FLRW.deSitter 1 1 Λ c one_pos).a t₀ *
            (FLRW.deSitter 1 1 Λ c one_pos).properDistance
              ((FLRW.deSitter 1 1 Λ c one_pos).comovingDistance c ⟨τ⟩ t₀) t₀ / (c : ℝ)
          - (FLRW.deSitter 1 1 Λ c one_pos).redshift t₀ ⟨τ⟩)
      =o[𝓝 t₀.val] fun τ => (FLRW.deSitter 1 1 Λ c one_pos).redshift t₀ ⟨τ⟩ ^ 2 := by
  have hH : hubbleConstant (FLRW.deSitter 1 1 Λ c one_pos).a t₀ ≠ 0 := by
    show hubbleConstant (deSitterScaleFactor 1 1 Λ c) t₀ ≠ 0
    rw [hubbleConstant_deSitterScaleFactor one_ne_zero]
    have hs : 0 < √(Λ / 3) := Real.sqrt_pos.mpr (by linarith)
    have hc : 0 < (c : ℝ) := c.val_pos
    positivity
  have h := flrw_present_distance_redshift_second_order (FLRW.deSitter 1 1 Λ c one_pos) c
    (Set.mem_univ t₀) hH
  have hq : decelerationParameter (FLRW.deSitter 1 1 Λ c one_pos).a t₀ = -1 :=
    decelerationParameter_deSitterScaleFactor hΛ one_ne_zero (Or.inl rfl) t₀
  rw [hq] at h
  simpa only [add_neg_cancel, zero_div, zero_mul, sub_zero] using h

end Coelestis.Astrophysics
