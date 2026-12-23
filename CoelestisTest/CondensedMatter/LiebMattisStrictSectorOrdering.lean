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

/-!
## Checks of the Lieb–Mattis ground spin (CD-22)

Known answers on the antiferromagnetic spin-half dimer `Fin 2` with `A = {0}`:
* the paired reference with the pair `0 ↦ 1` is the singlet `|↑↓⟩ - |↓↑⟩`, with
  coordinate `-1` when site `0` is down and `+1` when site `1` is down;
* on the fully polarized sector (no down spin) the Casimir is `S(S+1) = 2`, the
  triplet value.

Non-vacuity: the dimer with unit exchange satisfies every hypothesis of the headline
theorem, which then gives a normalized ground vector of total spin zero in the
`S^z = 0` sector, the singlet.
-/

set_option autoImplicit false
open Matrix QM.ManyBody Coelestis.CondensedMatter

private def downZero : SpinSector (Fin 2) 1 :=
  ⟨{0}, show ({0} : Finset (Fin 2)).card = 1 by decide⟩

private def downOne : SpinSector (Fin 2) 1 :=
  ⟨{1}, show ({1} : Finset (Fin 2)).card = 1 by decide⟩

-- The paired reference on the dimer is the singlet, with the Marshall sign of `A = {0}`.
example :
    liebMattisSectorReference ({0} : Finset (Fin 2)) {0} (fun _ => 1) 1 downZero = -1 ∧
      liebMattisSectorReference ({0} : Finset (Fin 2)) {0} (fun _ => 1) 1 downOne = 1 := by
  have hs0 : liebMattisPairedSupport ({0} : Finset (Fin 2)) (fun _ => 1) downZero := by
    unfold liebMattisPairedSupport
    decide
  have hs1 : liebMattisPairedSupport ({0} : Finset (Fin 2)) (fun _ => 1) downOne := by
    unfold liebMattisPairedSupport
    decide
  constructor
  · unfold liebMattisSectorReference
    rw [if_pos hs0]
    show (-1 : ℝ) ^ (({0} ∩ {0} : Finset (Fin 2))).card = -1
    rw [show (({0} ∩ {0} : Finset (Fin 2))).card = 1 by decide]
    norm_num
  · unfold liebMattisSectorReference
    rw [if_pos hs1]
    show (-1 : ℝ) ^ (({1} ∩ {0} : Finset (Fin 2))).card = 1
    rw [show (({1} ∩ {0} : Finset (Fin 2))).card = 0 by decide]
    norm_num

-- Fully polarized dimer: `S = S^z = 1`, so the Casimir is `S(S+1) = 2`.
example : liebMattisCasimir (Fin 2) 0 = (2 : ℝ) • 1 := by
  simp only [liebMattisCasimir, liebMattisSz, Fintype.card_fin]
  norm_num

-- Non-vacuity: the dimer satisfies all hypotheses, and its `S^z = 0` ground vector
-- has total spin zero.
example : ∃ v : SpinSector (Fin 2)
      (min ({0} : Finset (Fin 2)).card ({0}ᶜ : Finset (Fin 2)).card) → ℝ,
    v ⬝ᵥ v = 1 ∧ liebMattisCasimir (Fin 2) _ *ᵥ v = 0 := by
  have hAB : ∀ x y : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj x y →
      (x ∈ ({0} : Finset (Fin 2)) ↔ y ∉ ({0} : Finset (Fin 2))) := by decide
  obtain ⟨-, v, hv, -, -, hQ⟩ := lieb_mattis_ground_spin (⊤ : SimpleGraph (Fin 2))
    SimpleGraph.connected_top {0} hAB (fun _ _ => (1 : ℝ)) (fun _ _ _ => one_pos)
  refine ⟨v, hv, ?_⟩
  rw [hQ]
  have hc : ({0}ᶜ : Finset (Fin 2)).card = 1 := by decide
  simp [hc]
