import Coelestis.SolidState.OrthorhombicActualArithmeticClassificationAssembly

/-!
# Realization of all four actual orthorhombic arithmetic labels (SS-11)

The explicit orthorhombic examples with axial periods one, three, and nine
have the diagonal sign group in their physical Cartesian coordinates.
Passing to units of those periods commutes with every sign change.
Consequently each of these explicit lattices supplies the corresponding
canonical arithmetic model, with its index fixed as P, I, F or C.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- Each of the four canonical arithmetic models has an actual lattice
representative with exactly eight isometries. -/
theorem actual_orthorhombic_arithmetic_model_realized (k : Fin 4) :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8 ∧
      ActualOrthorhombicArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  obtain ⟨b, hGrid, hOrder, hActions⟩ := orthorhombic_standard_centerings_realized k
  let D : M3 := Matrix.diagonal orthoSeparatedPeriods
  have hD : IsUnit D.det := by
    apply isUnit_iff_ne_zero.mpr
    norm_num [D, orthoSeparatedPeriods, Matrix.det_diagonal, Fin.prod_univ_three]
  let V := Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) D hD
  have hV (x : V3) : V x = D *ᵥ x := by
    change (Matrix.toLin (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) D) x = D *ᵥ x
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
    rfl
  let F := V.trans (WithLp.linearEquiv 2 ℝ V3).symm
  have hF (x : V3) (i : Fin 3) : F x i = orthoSeparatedPeriods i * x i := by
    change V x i = _
    rw [hV, show D = Matrix.diagonal orthoSeparatedPeriods from rfl, Matrix.mulVec_diagonal]
  have hPlacement : (F : V3 → E3) = orthoSeparatedPlacement := by
    funext x
    ext i
    exact hF x i
  have hConjugate (s : Fin 3 → Bool) :
      conjugatedLatticeAction F (orthoSign s) = fun x : E3 => WithLp.toLp 2 (orthoSign s x.ofLp) := by
    funext x
    ext i
    change F (orthoSign s (F.symm x)) i = orthoSign s x.ofLp i
    have hInv : orthoSeparatedPeriods i * (F.symm x) i = x i :=
      (hF (F.symm x) i).symm.trans (congrArg (fun y : E3 => y i) (F.apply_symm_apply x))
    rw [hF]
    cases hs : s i <;> simp [orthoSign, hs, mul_neg, hInv]
  have hCoerce : actualLatticeActions (Submodule.span ℤ (Set.range b)) =
      Set.range (fun s : Fin 3 → Bool => fun x : E3 => WithLp.toLp 2 (orthoSign s x.ofLp)) := by
    have h := congrArg (fun S : Set (E3 → V3) => (fun f x => WithLp.toLp 2 (f x)) '' S) hActions
    rw [← Set.range_comp', ← Set.range_comp'] at h
    exact h
  refine ⟨b, hOrder, F, ?_, ?_⟩
  · rw [hPlacement]
    exact hGrid.symm
  · rw [← Set.range_comp', hCoerce]
    simp only [Function.comp_def, hConjugate]

end Coelestis.SolidState
