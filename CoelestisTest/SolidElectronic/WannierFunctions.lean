import Coelestis.SolidElectronic.WannierFunctions

/-!
# Tests for BS-05 · Wannier functions

1. **The hypotheses can hold together**: on any finite lattice `G` with one orbital per cell,
   the plane waves `ψ_k(R) = N^{-1/2} e^{ik·R}` are an orthonormal Bloch family
   (`planeWave_orthonormal`, `planeWave_isBloch`); a concrete instance on the two-cell ring
   `ZMod 2` is `nonvacuous_zmod2`.
2. **Known answer (empty-lattice band)**: the Wannier functions of the plane-wave band are the
   site orbitals, `w_R = e_R` (`wannier_planeWave`), the textbook statement that the Wannier
   function of a band made from one atomic orbital per cell, with no overlap, is that orbital.
3. **Known answer (constant gauge)**: a k-independent phase `e^{iα}` acts on the Wannier
   functions as the scalar `e^{iα}`: `gaugeMatrix G (fun _ => α) = e^{iα} · 1`.
-/

namespace Coelestis.SolidElectronic.WannierTest

open Coelestis.SolidElectronic QM.Finite Matrix
open scoped InnerProductSpace ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The plane-wave band on one orbital per cell, `ψ_k(R) = N^{-1/2} e^{ik·R}`. -/
noncomputable def planeWave (k : AddChar G ℂ) : EuclideanSpace ℂ (G × Unit) :=
  WithLp.toLp 2 fun p => blochNorm G * k p.1

theorem planeWave_isBloch : IsBlochFamily (planeWave (G := G)) := by
  intro k a R i
  show blochNorm G * k (R + a) = k a * (blochNorm G * k R)
  rw [AddChar.map_add_eq_mul]; ring

theorem planeWave_orthonormal : Orthonormal ℂ (planeWave (G := G)) := by
  classical
  rw [orthonormal_iff_ite]
  intro k k'
  have h := congrFun (congrFun (wannierFourier_conjTranspose_mul (G := G)) k') k
  simp only [Matrix.mul_apply, conjTranspose_apply, wannierFourier, star_mul', star_star,
    Matrix.one_apply] at h
  have hc : conj (blochNorm G) = blochNorm G := by
    rw [blochNorm, map_inv₀, Complex.conj_ofReal]
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Finset.univ_unique, Finset.sum_singleton, planeWave, RCLike.inner_apply]
  refine (Finset.sum_congr rfl fun R _ => ?_).trans
    (h.trans (by by_cases hk : k = k' <;> simp [hk, Ne.symm]))
  simp only [Complex.star_def, map_mul, hc]

/-- Non-vacuity: an orthonormal Bloch family on the two-cell periodic lattice `ZMod 2`. -/
theorem nonvacuous_zmod2 :
    ∃ ψ : AddChar (ZMod 2) ℂ → EuclideanSpace ℂ (ZMod 2 × Unit),
      Orthonormal ℂ ψ ∧ IsBlochFamily ψ :=
  ⟨planeWave, planeWave_orthonormal, planeWave_isBloch⟩

/-- Known answer: the Wannier functions of the plane-wave band are the site orbitals. -/
theorem wannier_planeWave [DecidableEq G] (R : G) :
    wannier (planeWave (G := G)) R = EuclideanSpace.single (R, ()) 1 := by
  have hc : star (blochNorm G) = blochNorm G := by
    rw [blochNorm, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext ⟨S, u⟩
  have hS := congrFun (congrFun (wannierFourier_mul_conjTranspose (G := G)) R) S
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, wannierFourier,
    star_mul', star_star, hc] at hS
  rw [PiLp.single_apply]
  simp only [wannier, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, planeWave, wannierFourier]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans
    (hS.trans (by by_cases hRS : R = S <;> simp [hRS, Ne.symm, eq_comm]))
  ring

/-- Known answer: a constant gauge acts on the Wannier functions as a scalar phase. -/
theorem gaugeMatrix_const [DecidableEq G] (α : ℝ) :
    gaugeMatrix G (fun _ => α) = Complex.exp (α * Complex.I) • (1 : Matrix G G ℂ) := by
  rw [gaugeMatrix, show (diagonal fun _ : AddChar G ℂ => Complex.exp (α * Complex.I)) =
      Complex.exp (α * Complex.I) • (1 : Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ) by
    rw [← diagonal_one, ← diagonal_smul]; congr 1; funext; simp]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, wannierFourier_mul_conjTranspose]

end Coelestis.SolidElectronic.WannierTest
