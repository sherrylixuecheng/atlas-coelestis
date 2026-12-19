import Coelestis.CondensedMatter.LiebMattisStrictSectorOrdering

/-!
CD-22 · Finite-dimensional ladder and strict sector energy checks.
-/

open Coelestis.CondensedMatter Matrix WithLp
open scoped RealInnerProductSpace Matrix

-- The spin-half doublet, with H zero and a unit upper-weight vector.
example :
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      Matrix.toEuclideanLin !![0, 0; 1, 0]
    L (toLp 2 ![1, 0]) ≠ 0 := by
  intro L
  let Z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin !![1 / 2, 0; 0, -(1 / 2)]
  let R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin !![0, 1; 0, 0]
  let v : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  have hv : v ≠ 0 := by
    intro h
    have he := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    norm_num [v] at he
  refine (lieb_mattis_ladder_descent 0 Z R L v hv 0 (1 / 2) (by norm_num)
    (by simp) ?_ ?_ ?_ ?_ (by simp)).1
  · ext i
    fin_cases i <;> norm_num [Z, v, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro x y
    simp [EuclideanSpace.inner_eq_star_dotProduct, R, L, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, mul_comm]
  · intro x
    ext i
    fin_cases i <;> simp [R, L, Z, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro x
    ext i
    fin_cases i <;>
      simp [L, Z, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

-- Restrict to a sector with two levels. L sends the trial vector to the
-- excited level, while its adjoint R kills the lower energy state.
example : (1 : ℝ) < 3 := by
  let H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin !![3, 0; 0, 1]
  let R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin !![1, 0; 0, 0]
  let v : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  let w : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 1]
  have hR (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      R u i = if i = 0 then u 0 else 0 := by
    fin_cases i <;>
      simp [R, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hH (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      H u i = if i = 0 then 3 * u 0 else u 1 := by
    fin_cases i <;>
      simp [H, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine lieb_mattis_strict_descent_energy H 0 R R v w 3 1 0 ?_ ?_ ?_ (by simp) ?_ ?_ ?_
  · intro x y
    simp [EuclideanSpace.inner_eq_star_dotProduct, R, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  · intro h
    have hx := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    norm_num [hR, v] at hx
  · ext i
    fin_cases i <;> norm_num [hR, hH, v]
  · ext i
    fin_cases i <;> norm_num [hR, w]
  · intro u a hne _ he
    by_contra! ha
    have hx := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) he
    have hy := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) he
    simp [hH] at hx hy
    have hx₀ : u 0 = 0 := hx.resolve_left (by linarith)
    have hy₀ : u 1 = 0 := by
      have hz : (1 - a) * u 1 = 0 := by nlinarith only [hy]
      exact (mul_eq_zero.mp hz).resolve_left (by linarith)
    apply hne
    ext i
    fin_cases i
    · simpa using hx₀
    · simpa using hy₀
  · intro u _ he
    have hx := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) he
    simp [hH] at hx
    have hx₀ : u 0 = 0 := by linarith
    refine ⟨u 1, ?_⟩
    ext i
    fin_cases i <;> simp [w, hx₀]
