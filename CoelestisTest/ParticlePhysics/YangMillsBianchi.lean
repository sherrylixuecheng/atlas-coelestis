import Coelestis.ParticlePhysics.YangMillsBianchi
import Mathlib.LinearAlgebra.Matrix.Notation

open Coelestis.ParticlePhysics

example : ymJetCurvature (R := ℤ) (fun _ => 0) (fun i _ => if i = 0 then 2 else 0) 0 1 = 2 := by
  norm_num [ymJetCurvature]

example : ymJetCovariantCurvature (R := ℤ) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3)
      0 1 2 +
    ymJetCovariantCurvature (R := ℤ) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3)
      1 2 0 +
    ymJetCovariantCurvature (R := ℤ) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3)
      2 0 1 = 0 :=
  ym_jet_bianchi (fun _ => 1) (fun _ _ => 0) (fun _ _ _ => 3) (fun _ _ _ => rfl)

/-! Non-Abelian instance over 2×2 integer matrices: A₀ = E, A₁ = F, A₂ = H, the
sl(2) generators, with [E, F] = H, [H, E] = 2E, [H, F] = −2F. Derivatives vanish,
so every term comes from commutators. -/

/-- The sl(2) triple (E, F, H) as constant connection values. -/
private def sl2Connection : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, -1]]

/-- The connection values do not commute: F₀₁ = [E, F] = H ≠ 0. -/
example : ymJetCurvature sl2Connection (fun _ _ => 0) 0 1 = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ymJetCurvature, sl2Connection, Matrix.mul_apply, Fin.sum_univ_two]

/-- An individual covariant term is nonzero: ∇₀F₁₂ = [E, [F, H]] = [E, 2F] = 2H. -/
example : ymJetCovariantCurvature sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) 0 1 2 =
    !![2, 0; 0, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ymJetCovariantCurvature, ymJetCurvature, sl2Connection, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- The cyclic sum nevertheless vanishes by the Bianchi identity. -/
example :
    ymJetCovariantCurvature sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) 0 1 2 +
      ymJetCovariantCurvature sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) 1 2 0 +
      ymJetCovariantCurvature sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) 2 0 1 = 0 :=
  ym_jet_bianchi sl2Connection (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => rfl)
