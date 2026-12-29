import Coelestis.SolidState.IntegralArithmeticConjugacyAssembly
import Coelestis.SolidState.PrimitiveHexagonalConventionalCellAssembly

/-!
# Actual hexagonal same-type arithmetic equivalence (SS-11)

Every lattice with twenty-four isometries admits a primitive hexagonal
conventional cell. Its 120-degree basal pair and perpendicular axis form a
real basis of the actual lattice. The resulting integral Gram stabilizer
is the same for every positive basal and axial length, so any two actual
order-twenty-four lattices are arithmetically equivalent.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

private lemma hexagonal_primitive_gram_basis (b : Basis3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 24) :
    ∃ (c : Basis3) (A C : ℝ), 0 < A ∧ 0 < C ∧ RealBasisHasGram c (primitiveHexagonalGram A C) ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) := by
  obtain ⟨p, q, w, hp, hq, hpq, hw, hpw, hqw, hL⟩ :=
    primitive_hexagonal_conventional_cell_of_order24 b hCard
  let A := ⟪p, p⟫ / 2
  let C := ⟪w, w⟫ / 2
  let G := primitiveHexagonalGram A C
  have hA : 0 < A := div_pos hp (by norm_num)
  have hC : 0 < C := div_pos hw (by norm_num)
  let f : V3 →ₗ[ℝ] E3 := (Pi.basisFun ℝ (Fin 3)).constr ℝ ![p, q, w]
  have hf (x : V3) : f x = x 0 • p + x 1 • q + x 2 • w := by
    simp [f, Module.Basis.constr_apply_fintype, Fin.sum_univ_three]
  have hGram (x y : V3) : ⟪f x, f y⟫ = y ⬝ᵥ (G *ᵥ x) := by
    have hqp : ⟪q, p⟫ = -(⟪p, p⟫ / 2) := (real_inner_comm p q).trans hpq
    have hwp : ⟪w, p⟫ = 0 := (real_inner_comm p w).trans hpw
    have hwq : ⟪w, q⟫ = 0 := (real_inner_comm q w).trans hqw
    have hNorm : ‖q‖ ^ 2 = ‖p‖ ^ 2 := by simpa only [real_inner_self_eq_norm_sq] using hq
    rw [hf, hf]
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hNorm, hpq, hqp, hpw, hwp, hqw, hwq, G, A, C, primitiveHexagonalGram, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]
    ring
  have hDet : IsUnit G.det := by
    apply isUnit_iff_ne_zero.mpr
    have hd : G.det = 6 * A ^ 2 * C := by
      norm_num [G, primitiveHexagonalGram, Matrix.det_fin_three]
      ring
    rw [hd]
    positivity
  have hKer (x : V3) (hx : f x = 0) : x = 0 := by
    have he : G *ᵥ x = 0 := by
      funext i
      have hi := hGram x (Pi.single i 1)
      rw [hx, inner_zero_left, single_dotProduct, one_mul] at hi
      exact hi.symm
    have he' := congrArg (fun y : V3 => G⁻¹ *ᵥ y) he
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hDet, Matrix.one_mulVec, Matrix.mulVec_zero] at he'
    exact he'
  have hInj : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hKer
    rw [map_sub, hxy, sub_self]
  have hDim : Module.finrank ℝ V3 = Module.finrank ℝ E3 := by simp
  let F := f.linearEquivOfInjective hInj hDim
  let c := Module.Basis.ofEquivFun F.symm
  have hc : c.equivFun.symm = F := by simp [c]
  have hF (v : V3) : F v = f v := rfl
  refine ⟨c, A, C, hA, hC, ?_, ?_⟩
  · intro v u
    rw [hc, hF, hF]
    exact hGram v u
  · ext x
    rw [hL, c.mem_span_iff_repr_mem ℤ]
    have hRepr (i : Fin 3) : c.repr x i = F.symm x i := by
      rw [← Module.Basis.equivFun_apply, show c.equivFun = F.symm by simp [c]]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hx 0
      obtain ⟨j, hj⟩ := hx 1
      obtain ⟨k, hk⟩ := hx 2
      refine ⟨i, j, k, ?_⟩
      calc
        x = F (F.symm x) := (F.apply_symm_apply x).symm
        _ = (i : ℝ) • p + (j : ℝ) • q + (k : ℝ) • w := by
          rw [hF, hf, ← hRepr, ← hRepr, ← hRepr, ← hi, ← hj, ← hk]
          rfl
    · rintro ⟨i, j, k, hx⟩
      let z : V3 := ![(i : ℝ), (j : ℝ), (k : ℝ)]
      have hz : F z = x := by rw [hF, hf, hx] <;> rfl
      have he : F.symm x = z := by rw [← hz, F.symm_apply_apply]
      intro d
      rw [hRepr, he]
      fin_cases d
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
      · exact ⟨k, rfl⟩

/-- Any two actual rank-three lattices with holohedry order twenty-four have the same
primitive hexagonal arithmetic type. -/
theorem hexagonal_same_arithmetic_type (b c : Basis3)
    (hb : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 24)
    (hc : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range c))) = 24) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) := by
  obtain ⟨d, A, C, hA, hC, hGramD, hD⟩ := hexagonal_primitive_gram_basis b hb
  obtain ⟨e, D, E, hD', hE, hGramE, hE'⟩ := hexagonal_primitive_gram_basis c hc
  rw [← hD, ← hE']
  exact primitive_hexagonal_gram_models_same_arithmetic_type d e A C D E hA hC hD' hE hGramD hGramE

end Coelestis.SolidState
