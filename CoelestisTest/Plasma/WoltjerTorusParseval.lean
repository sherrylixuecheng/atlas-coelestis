import Coelestis.Plasma.WoltjerTorusParseval

/-!
# Unit-cell check for the first positive-helicity mode

The transverse one-mode field has integrated squared norm one and
saturates the spatial helicity bound on the unit cell.
-/

set_option autoImplicit false
open Matrix

namespace Coelestis.Plasma

example :
    let m : Unit → Fin 3 → ℤ := fun _ => ![1, 0, 0]
    let B : Unit → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun _ => (![0, 1, 0], ![0, 0, -1])
    let k := fun j => woltjerWaveVector (m j)
    let F := woltjerSynthesis k B
    let A := woltjerSynthesis k (fun j => woltjerModePotential (k j) (B j))
    torusIntegral (fun x => F x ⬝ᵥ F x) = 1 ∧
      torusIntegral (fun x => A x ⬝ᵥ F x) = 1 / (2 * Real.pi) := by
  let m : Unit → Fin 3 → ℤ := fun _ => ![1, 0, 0]
  let B : Unit → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun _ => (![0, 1, 0], ![0, 0, -1])
  let k := fun j => woltjerWaveVector (m j)
  have hInj : Function.Injective m := fun _ _ _ => Subsingleton.elim _ _
  have hOpp (j l : Unit) : m j ≠ -m l := by
    intro h
    have h0 := congrFun h (0 : Fin 3)
    norm_num [m] at h0
  have hk (j : Unit) : k j = ![2 * Real.pi, 0, 0] := by
    funext i
    fin_cases i <;> norm_num [k, m, woltjerWaveVector]
  have ha (j : Unit) : k j ⬝ᵥ (B j).1 = 0 := by
    rw [hk j]
    norm_num [B, vec3_dotProduct]
  have hb (j : Unit) : k j ⬝ᵥ (B j).2 = 0 := by
    rw [hk j]
    norm_num [B, vec3_dotProduct]
  have _ := woltjer_torus_polynomial_helicity_bound m hInj hOpp B ha hb
  change torusIntegral (fun x => woltjerSynthesis k B x ⬝ᵥ woltjerSynthesis k B x) = 1 ∧
    torusIntegral (fun x => woltjerSynthesis k (fun j => woltjerModePotential (k j) (B j)) x ⬝ᵥ
      woltjerSynthesis k B x) = 1 / (2 * Real.pi)
  rw [woltjer_torus_polynomial_parseval m hInj hOpp B B,
    woltjer_torus_polynomial_parseval m hInj hOpp _ B]
  constructor
  · norm_num [Fintype.sum_unique, B, woltjerModeInner, vec3_dotProduct]
  · simp only [Fintype.sum_unique, hk]
    unfold woltjerModePotential woltjerModeInner
    simp only [smul_dotProduct, neg_dotProduct, smul_eq_mul, B, cross_apply, vec3_dotProduct]
    norm_num
    field_simp [Real.pi_ne_zero]

end Coelestis.Plasma
