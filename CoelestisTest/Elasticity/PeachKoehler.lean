import Coelestis.Elasticity.PeachKoehler

/-!
# Tests for EA-11 · Peach–Koehler force

Frame: line direction `ξ = e₃`, slip-plane normal `n = e₂`, slip direction `s = e₁`.

1. **The hypotheses can hold together**: `s`, `n`, `ξ` are orthonormal and the pure-shear tensor
   is symmetric, so every hypothesis of the glide, decomposition and magnitude theorems holds.
2. **Known answer, edge dislocation** (`b = b e₁`, `ξ = e₃`, Hirth–Lothe): a general stress gives
   `F = (σ_xy b, −σ_xx b, 0)`: glide force `σ_xy b` along `x`, climb force `−σ_xx b` along `y`.
3. **Known answer, pure shear**: `τ = 2` on the slip system and `b = 3 e₁` give the glide force
   `F = (6, 0, 0)`, of magnitude `τ b = 6`.
4. **Known answer, screw dislocation** (`b = b e₃ ∥ ξ`) under the shear `σ_yz = τ`:
   `F = (τ b, 0, 0)`, a glide force along `x` on the slip plane `y = 0`.
5. **Known answer, hydrostatic**: pressure `p` on the edge dislocation gives the climb force
   `(0, p b, 0)`, and nothing on a screw.
-/

namespace Coelestis.Elasticity.Test

open Coelestis.Elasticity Matrix

/-- Slip direction `s = e₁`. -/
private def pkS : Fin 3 → ℝ := ![1, 0, 0]

/-- Slip-plane normal `n = e₂`. -/
private def pkN : Fin 3 → ℝ := ![0, 1, 0]

/-- Line direction `ξ = e₃`. -/
private def pkXi : Fin 3 → ℝ := ![0, 0, 1]

/-- Test 1: the slip direction, plane normal and line direction are orthonormal and the pure
shear is a symmetric stress, so all hypotheses hold together. -/
private theorem pk_hypotheses_consistent (τ : ℝ) :
    pkS ⬝ᵥ pkS = 1 ∧ pkN ⬝ᵥ pkN = 1 ∧ pkXi ⬝ᵥ pkXi = 1 ∧ pkS ⬝ᵥ pkN = 0 ∧
      pkN ⬝ᵥ pkXi = 0 ∧ (pureShear τ pkS pkN)ᵀ = pureShear τ pkS pkN := by
  refine ⟨by simp [pkS, dotProduct, Fin.sum_univ_three],
    by simp [pkN, dotProduct, Fin.sum_univ_three],
    by simp [pkXi, dotProduct, Fin.sum_univ_three],
    by simp [pkS, pkN, dotProduct, Fin.sum_univ_three],
    by simp [pkN, pkXi, dotProduct, Fin.sum_univ_three], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureShear, vecMulVec, pkS, pkN, transpose_apply]

/-- Test 2: edge dislocation `b = (b, 0, 0)`, `ξ = e₃` in a general (symmetric) stress:
`F = (σ_xy b, −σ_xx b, 0)`. -/
private theorem pk_edge (σ : Matrix (Fin 3) (Fin 3) ℝ) (b : ℝ) (hSymm : σᵀ = σ) :
    peachKoehlerForce σ ![b, 0, 0] pkXi = ![σ 0 1 * b, -(σ 0 0 * b), 0] := by
  have h10 : σ 1 0 = σ 0 1 := by
    have := congrFun (congrFun hSymm 0) 1
    simpa [transpose_apply] using this
  ext i
  fin_cases i <;>
    simp [peachKoehlerForce, cross_apply, mulVec, dotProduct, Fin.sum_univ_three, pkXi, h10]

/-- Test 3: `τ = 2`, `b = 3 e₁` on the slip system `(s, n) = (e₁, e₂)` with `ξ = e₃`:
`F = (6, 0, 0)`. -/
private theorem pk_pureShear_value :
    peachKoehlerForce (pureShear 2 pkS pkN) ((3 : ℝ) • pkS) pkXi = ![6, 0, 0] := by
  rw [peachKoehlerForce_pureShear 2 3 pkS pkN pkXi
    (by simp [pkS, dotProduct, Fin.sum_univ_three])
    (by simp [pkS, pkN, dotProduct, Fin.sum_univ_three])]
  ext i
  fin_cases i <;> simp [cross_apply, pkN, pkXi]; norm_num

/-- Test 3: the magnitude squared of that force is `(τ b)² = 36`. -/
private theorem pk_pureShear_sq_value :
    peachKoehlerForce (pureShear 2 pkS pkN) ((3 : ℝ) • pkS) pkXi ⬝ᵥ
      peachKoehlerForce (pureShear 2 pkS pkN) ((3 : ℝ) • pkS) pkXi = 36 := by
  rw [pk_pureShear_value]
  simp [dotProduct, Fin.sum_univ_three]; norm_num

/-- Test 3 against the general glide formula: the glide component is the resolved shear stress
`b · (σ n) = 6`. -/
private theorem pk_glide_value :
    peachKoehlerForce (pureShear 2 pkS pkN) ((3 : ℝ) • pkS) pkXi ⬝ᵥ (pkN ⨯₃ pkXi) =
      resolvedShearStress (pureShear 2 pkS pkN) ((3 : ℝ) • pkS) pkN := by
  obtain ⟨-, -, hξ, -, hnξ, hSymm⟩ := pk_hypotheses_consistent 2
  exact peachKoehlerForce_glide _ _ _ _ hSymm hξ hnξ

/-- Test 4: screw dislocation `b = b e₃ ∥ ξ` under the shear `σ_yz = σ_zy = τ`:
`F = (τ b, 0, 0)` (Hirth–Lothe `F_x = σ_yz b`). -/
private theorem pk_screw (τ b : ℝ) :
    peachKoehlerForce (pureShear τ pkN pkXi) ![0, 0, b] pkXi = ![τ * b, 0, 0] := by
  ext i
  fin_cases i <;>
    simp only [peachKoehlerForce, pureShear, vecMulVec, cross_apply, mulVec, dotProduct,
      Fin.sum_univ_three, pkN, pkXi, Matrix.smul_apply, Matrix.add_apply, of_apply,
      smul_eq_mul] <;> simp

/-- Test 5: hydrostatic pressure `p` on the edge dislocation `b = (b, 0, 0)`, `ξ = e₃`:
climb force `(0, p b, 0)`. -/
private theorem pk_hydrostatic_edge (p b : ℝ) :
    peachKoehlerForce ((-p) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ![b, 0, 0] pkXi = ![0, p * b, 0] := by
  rw [peachKoehlerForce_hydrostatic]
  ext i
  fin_cases i <;> simp [cross_apply, pkXi]

/-- Test 5: no hydrostatic force on the screw dislocation `b = 2 e₃`. -/
private theorem pk_hydrostatic_screw_value (p : ℝ) :
    peachKoehlerForce ((-p) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ((2 : ℝ) • pkXi) pkXi = 0 :=
  peachKoehlerForce_hydrostatic_screw p 2 pkXi

end Coelestis.Elasticity.Test
