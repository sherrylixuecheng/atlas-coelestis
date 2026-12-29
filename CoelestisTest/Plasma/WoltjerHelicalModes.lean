import Coelestis.Plasma.WoltjerHelicalModes

/-!
# Sharp unit-torus mode

The nonzero integer mode along the first axis, with cosine amplitude
along the second axis and sine amplitude along minus the third axis,
has positive curl eigenvalue 2π. Its squared coefficient amplitude is
2, and its magnetic helicity equals 2/(2π), attaining the bound.
-/

set_option autoImplicit false
open Matrix

namespace Coelestis.Plasma

example :
    let m : Fin 3 → ℤ := ![1, 0, 0]
    let B : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![0, 1, 0], ![0, 0, -1])
    woltjerModeCurl (woltjerWaveVector m) B = (2 * Real.pi) • B ∧
      woltjerModeInner (woltjerModePotential (woltjerWaveVector m) B) B =
        woltjerModeInner B B / (2 * Real.pi) := by
  let m : Fin 3 → ℤ := ![1, 0, 0]
  let B : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![0, 1, 0], ![0, 0, -1])
  let k : Fin 3 → ℝ := ![2 * Real.pi, 0, 0]
  have hk : woltjerWaveVector m = k := by
    funext j
    fin_cases j <;> norm_num [woltjerWaveVector, m, k]
  have hCurl : woltjerModeCurl k B = (2 * Real.pi) • B := by
    apply Prod.ext <;> funext j <;> fin_cases j <;>
      norm_num [woltjerModeCurl, cross_apply, k, B, Pi.smul_apply, smul_eq_mul]
  have hPos : 0 < 2 * Real.pi := by positivity
  change woltjerModeCurl (woltjerWaveVector m) B = _ ∧
    woltjerModeInner (woltjerModePotential (woltjerWaveVector m) B) B = _
  rw [hk]
  refine ⟨hCurl, ?_⟩
  unfold woltjerModePotential woltjerModeInner
  simp only [smul_dotProduct, neg_dotProduct, smul_eq_mul, k, B, cross_apply, vec3_dotProduct]
  norm_num
  field_simp [Real.pi_ne_zero]
  ring

-- A one-mode family satisfies every hypothesis of the finite lattice bound.
example :
    let m : Unit → Fin 3 → ℤ := fun _ => ![1, 0, 0]
    let B : Unit → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun _ => (![0, 1, 0], ![0, 0, -1])
    |∑ j, woltjerModeInner (woltjerModePotential (woltjerWaveVector (m j)) (B j)) (B j)| ≤
      (∑ j, woltjerModeInner (B j) (B j)) / (2 * Real.pi) := by
  dsimp only
  apply woltjer_unitTorus_modal_helicity_bound
  · intro j h
    have h0 := congrFun h (0 : Fin 3)
    norm_num at h0
  · intro j
    norm_num [woltjerWaveVector, vec3_dotProduct, vecHead, vecTail]
  · intro j
    norm_num [woltjerWaveVector, vec3_dotProduct, vecHead, vecTail]

end Coelestis.Plasma
