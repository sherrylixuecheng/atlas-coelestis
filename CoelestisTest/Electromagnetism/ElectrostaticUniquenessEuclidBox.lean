import Coelestis.Electromagnetism.ElectrostaticUniquenessEuclidBox

/-!
# Tests for EL-18 · Green's identity and uniqueness on a Euclidean box

Known answers: on the unit box the outward normal at the centre of the face `x₀ = 1` is `e₀`, and
at the centre of the face `x₁ = 0` it is `-e₁`; the centre of the box is in the open box.

Witnesses on the unit box `(0, 1)³`: the Dirichlet hypotheses hold for `u = v = x₀`; the Neumann
hypotheses hold for the distinct potentials `u = x₀ + 5` and `v = x₀`.
-/

set_option autoImplicit false

open Set Coelestis.Electromagnetism
open scoped Laplacian

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Known answer: outward normal `e₀` on the face `x₀ = 1`. -/
example : boxOuterNormal 0 1 (WithLp.toLp 2 ![1, 1 / 2, 1 / 2]) = EuclideanSpace.single 0 1 := by
  ext j
  fin_cases j <;> norm_num [boxOuterNormal, boxNormalCoeff, Fin.sum_univ_three]

/-- Known answer: outward normal `-e₁` on the face `x₁ = 0`. -/
example : boxOuterNormal 0 1 (WithLp.toLp 2 ![1 / 2, 0, 1 / 2]) = -EuclideanSpace.single 1 1 := by
  ext j
  fin_cases j <;> norm_num [boxOuterNormal, boxNormalCoeff, Fin.sum_univ_three]

/-- Known answer: the centre lies in the open unit box. -/
example : (WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2] : 𝔼) ∈ euclidOpenBox 0 1 := by
  intro i
  fin_cases i <;> norm_num

/-- The coordinate function `x₀`. -/
private noncomputable def coordX : 𝔼 → ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)

private theorem coord_contDiff : ContDiff ℝ 2 coordX :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff

/-- Witness: all Dirichlet hypotheses hold on the unit box. -/
example : EqOn coordX coordX (closure (euclidOpenBox 0 1)) :=
  euclidBox_dirichlet_unique 0 1 (fun _ => by norm_num) coord_contDiff coord_contDiff
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Witness: distinct potentials with equal sources and equal normal derivatives. -/
example : ∃ c : ℝ,
    EqOn ((coordX + fun _ => 5) - coordX) (fun _ => c) (closure (euclidOpenBox 0 1)) :=
  euclidBox_neumann_unique 0 1 (fun _ => by norm_num) (coord_contDiff.add contDiff_const)
    coord_contDiff
    (fun x _ => by
      rw [ContDiffAt.laplacian_add coord_contDiff.contDiffAt contDiffAt_const,
        InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero])
    (fun x _ => by
      show fderiv ℝ (fun y => coordX y + 5) x _ = _
      rw [fderiv_add_const])
