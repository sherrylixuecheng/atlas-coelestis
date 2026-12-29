import Coelestis.AMOPhysics.LandeFactor

/-!
# Tests for AM-01 · Landé g-factor from the projection theorem

1. **Known answers.** An `s` electron (`²S_{1/2}`: `L = 0`, `S = J = 1/2`) has `g_J = 2`; the
   `³P₁` level (`L = S = J = 1`) has `g_J = 1 + (2 + 2 − 2)/4 = 3/2`.
2. **The hypotheses of `lande_g_of_projection` can hold together.** Take `L` the spin-½
   representation `V(1)` of Physlib and `S` the spin-0 representation on `ℂ` (all components
   zero). On `M = V(1) ⊗ ℂ` (the whole space) `J² = L² = 3/4`, `S² = 0`, `M` is `J`-invariant,
   and with `π = 1` the compression of `μ = g_L L + g_S S = g_L J` is `g_L J`. The theorem then
   gives `g_L = g_J(L = J = 1/2, S = 0)`, consistent with `landeGFactor_spinless` at `g_L = 1`.
3. **Physlib's projection theorem applies.** The angular momentum itself is a tensor operator,
   so `projection_theorem_scalar` has a witness.
-/

namespace Coelestis.AMOPhysics.Test

open scoped TensorProduct
open Coelestis.AMOPhysics PhyslibAlpha.Sl2 PhyslibAlpha.Sl2.AngularMomentumRepresentation

/-- A spin-0 angular momentum on `ℂ`: all three components are zero. -/
private def spinZero : AngularMomentumRepresentation ℂ where
  Jx := 0
  Jy := 0
  Jz := 0
  comm_xy := by simp
  comm_yz := by simp
  comm_zx := by simp

private lemma spinZero_comp (i : Fin 3) : angComp spinZero i = 0 := by
  fin_cases i <;> rfl

private lemma spinZero_Jsq : spinZero.Jsq = 0 := by simp [Jsq, spinZero]

/-- Test 1: `²S_{1/2}` has `g_J = 2`. -/
example : landeGFactor 1 2 (1 / 2) 0 (1 / 2) = 2 := by norm_num [landeGFactor]

/-- Test 1: `³P₁` has `g_J = 3/2`. -/
example : landeGFactor 1 2 1 1 1 = 3 / 2 := by norm_num [landeGFactor]

/-- Test 2: the hypotheses of `lande_g_of_projection` hold for spin ½ coupled to spin 0. -/
example (gL gS : ℝ) : (gL : ℂ) = (landeGFactor gL gS (1 / 2) (1 / 2) 0 : ℂ) := by
  have hL : (standard 1).Jsq = (((1 / 2) * ((1 / 2) + 1) : ℝ) : ℂ) • 1 := by
    rw [Jsq_standard]; norm_num
  have hdot : dot (standard 1) spinZero = 0 := by
    simp [dot, spinZero]
  have htot : ∀ i, totalOp (standard 1) spinZero i = orbitalOp (standard 1) ℂ i := by
    intro i
    fin_cases i <;> simp [totalOp, orbitalOp, angComp, tensor, diagEnd, spinZero]
  refine lande_g_of_projection gL gS (1 / 2) (1 / 2) 0 (standard 1) spinZero ⊤
    ?_ ?_ ?_ (fun _ _ _ => Submodule.mem_top) (by simp) (by norm_num) 1 (fun _ _ => rfl) gL ?_
  · intro ψ _
    rw [Jsq_tensor, hdot, spinZero_Jsq, hL]
    simp [Module.End.one_eq_id, LinearMap.rTensor_id]
  · intro ψ _
    rw [hL]; simp [Module.End.one_eq_id, LinearMap.rTensor_id]
  · intro ψ _
    rw [spinZero_Jsq]; simp
  · intro i ψ _
    rw [htot]
    simp only [magMoment, spinOp, spinZero_comp, LinearMap.lTensor_zero, smul_zero, add_zero,
      LinearMap.smul_apply, one_apply_eq_self]

/-- Test 3: the angular momentum of `V(2)` (spin 1) is a vector operator, with `c = 1`. -/
example : ∃ c : ℂ, sl2Operator (K := ℂ) 2 = c • sl2Operator 2 ∧
    vectorDotJ (sl2Operator (K := ℂ) 2) = (c * (((2 : ℕ) : ℂ) / 2 * (((2 : ℕ) : ℂ) / 2 + 1))) • 1 :=
  projection_theorem_scalar isTensorOperator_sl2Operator


-- ==== appended: R-AM01-CD02-CD03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Test 4 (non-vacuity of `lande_g_multiplet`): for spin ½ coupled to spin 0, `M = ⊤` and
`π = 1` satisfy every hypothesis, including the projector conditions `π v ∈ M` and
`π J² = J² π`, so the compression of `μ` is `g_J J` with no projection hypothesis. -/
private theorem lande_multiplet_witness (gL gS : ℝ) (i : Fin 3) (ψ : StandardSl2Module ℂ 1 ⊗[ℂ] ℂ) :
    magMoment gL gS (standard 1) spinZero i ψ =
      (landeGFactor gL gS (1 / 2) (1 / 2) 0 : ℂ) • totalOp (standard 1) spinZero i ψ := by
  have hL : (standard 1).Jsq = (((1 / 2) * ((1 / 2) + 1) : ℝ) : ℂ) • 1 := by
    rw [Jsq_standard]; norm_num
  have hdot : dot (standard 1) spinZero = 0 := by
    simp [dot, spinZero]
  have h := lande_g_multiplet gL gS (1 / 2) (1 / 2) 0 (standard 1) spinZero ⊤
    (fun ψ _ => by
      rw [Jsq_tensor, hdot, spinZero_Jsq, hL]
      simp [Module.End.one_eq_id, LinearMap.rTensor_id])
    (fun ψ _ => by rw [hL]; simp [Module.End.one_eq_id, LinearMap.rTensor_id])
    (fun ψ _ => by rw [spinZero_Jsq]; simp)
    (fun _ _ _ => Submodule.mem_top) (by norm_num) 1 (fun _ _ => rfl)
    (fun _ => Submodule.mem_top) (by rw [one_mul, mul_one]) i ψ Submodule.mem_top
  simpa using h

/-- Test 5 (known answer): with `g_L = 1`, `g_S = 2` the witness gives `g_J = 1` (`S = 0`), so
`μ_z ψ = J_z ψ` on the coupled space. -/
example (ψ : StandardSl2Module ℂ 1 ⊗[ℂ] ℂ) :
    magMoment 1 2 (standard 1) spinZero 2 ψ = totalOp (standard 1) spinZero 2 ψ := by
  rw [lande_multiplet_witness 1 2 2 ψ,
    show landeGFactor 1 2 (1 / 2) (1 / 2) 0 = 1 by norm_num [landeGFactor]]
  simp

/-- Test 6: `μ = g_L L + g_S S` is a vector operator for `J = L + S` (here spin ½ ⊗ spin 0). -/
example (gL gS : ℝ) :
    IsVectorOp (totalOp (standard 1) spinZero) (magMoment gL gS (standard 1) spinZero) :=
  isVectorOp_magMoment gL gS (standard 1) spinZero

end Coelestis.AMOPhysics.Test
