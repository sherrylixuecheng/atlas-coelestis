import CoelestisShared.Physlib.Relativity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Four-component Dirac spin blocks in a longitudinal electric field (QF-130)

Use the chiral gamma representation and natural units. At fixed transverse
momenta, the Fourier-mode Hamiltonian is γ⁰(m + pₓγ¹ + pᵧγ² + pγ³), where
only the longitudinal kinetic momentum p varies in the spatially homogeneous
longitudinal field. The positive axial basis vectors and their images under
the normalized mass-and-transverse part give two orthonormal invariant
channels with the same two-level Hamiltonian. The zero transverse-mass
case is already diagonal after a coordinate permutation. One change of
basis works at every longitudinal momentum, so it is constant during the
time evolution. Away from the zero-energy degeneracy each instantaneous
energy root has multiplicity two. No assumption about the occupation or a
many-body vacuum-persistence factor is needed for this spin decomposition.

Catalogue parent: QF-130. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Complex Polynomial Fermion Fermion.Dirac

namespace Coelestis.QuantumFieldTheory

/-- Spatial Fourier-mode Dirac Hamiltonian in the concrete chiral basis. -/
noncomputable def schwingerDiracFourHamiltonian (m px py p : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix chiralBasis chiralBasis
    (gamma (Sum.inl 0) * ((m : ℂ) • (1 : Module.End ℂ Dirac) +
      (px : ℂ) • gamma (Sum.inr 0) + (py : ℂ) • gamma (Sum.inr 1) +
      (p : ℂ) • gamma (Sum.inr 2)))

/-- The single-channel two-level Hamiltonian used in Dirac scattering. -/
def schwingerDiracTwoHamiltonian (p M : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p : ℂ), (M : ℂ); (M : ℂ), -(p : ℂ)]

/-- Two identical channels in consecutive pairs of coordinates. -/
def schwingerDiracSpinDirectSum (p M : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(p : ℂ), (M : ℂ), 0, 0; (M : ℂ), -(p : ℂ), 0, 0;
    0, 0, (p : ℂ), (M : ℂ); 0, 0, (M : ℂ), -(p : ℂ)]

private theorem schwinger_fourHamiltonian_entries (m px py p : ℝ) :
    schwingerDiracFourHamiltonian m px py p =
      !![-(p : ℂ), -(px : ℂ) + I * py, (m : ℂ), 0;
        -(px : ℂ) - I * py, (p : ℂ), 0, (m : ℂ);
        (m : ℂ), 0, (p : ℂ), (px : ℂ) - I * py;
        0, (m : ℂ), (px : ℂ) + I * py, -(p : ℂ)] := by
  unfold schwingerDiracFourHamiltonian
  simp only [LinearMap.toMatrix_mul, map_add, map_smul, LinearMap.toMatrix_one, gamma_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Matrix.cons_val_two,
      Matrix.cons_val_three] <;> ring

private def schwingerSpinColumns (m px py M : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -(px : ℂ) + I * py, 0, (m : ℂ);
    (M : ℂ), 0, 0, 0;
    0, 0, (M : ℂ), 0;
    0, (m : ℂ), 0, (px : ℂ) + I * py]

private theorem schwingerSpinColumns_gram (m px py M : ℝ)
    (hMass : (M : ℂ) ^ 2 = (m : ℂ) ^ 2 + (px : ℂ) ^ 2 + (py : ℂ) ^ 2) :
    (schwingerSpinColumns m px py M)ᴴ * schwingerSpinColumns m px py M =
      ((M : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schwingerSpinColumns, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.conjTranspose_apply] <;>
    ring_nf <;> simp [Complex.I_sq, hMass, add_comm, add_assoc]

private theorem schwingerSpinColumns_intertwines (m px py M p : ℝ)
    (hMass : (M : ℂ) ^ 2 = (m : ℂ) ^ 2 + (px : ℂ) ^ 2 + (py : ℂ) ^ 2) :
    schwingerDiracFourHamiltonian m px py p * schwingerSpinColumns m px py M =
      schwingerSpinColumns m px py M * schwingerDiracSpinDirectSum p M := by
  rw [schwinger_fourHamiltonian_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schwingerSpinColumns, schwingerDiracSpinDirectSum, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    ring_nf <;> simp [Complex.I_sq, hMass, add_comm, add_assoc]

/-- One time-independent unitary identifies both spin channels with the
same two-level Hamiltonian for all longitudinal momenta. -/
theorem schwinger_dirac_two_equivalent_spin_blocks (m px py : ℝ) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ p : ℝ,
        Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
          schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) := by
  let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
  have hM2 : M ^ 2 = m ^ 2 + px ^ 2 + py ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hZero : M = 0
  · have hSumZero : m ^ 2 + px ^ 2 + py ^ 2 = 0 := by simpa [hZero] using hM2.symm
    have hm : m = 0 := by
      by_contra hm
      nlinarith only [hSumZero, sq_pos_of_ne_zero hm, sq_nonneg px, sq_nonneg py]
    have hpx : px = 0 := by
      by_contra hpx
      nlinarith only [hSumZero, sq_nonneg m, sq_pos_of_ne_zero hpx, sq_nonneg py]
    have hpy : py = 0 := by
      by_contra hpy
      nlinarith only [hSumZero, sq_nonneg m, sq_nonneg px, sq_pos_of_ne_zero hpy]
    let U : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    have hUnit : Uᴴ * U = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_four,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.conjTranspose_apply]
    refine ⟨U, hUnit, mul_eq_one_comm.mp hUnit, ?_⟩
    intro p
    change Uᴴ * schwingerDiracFourHamiltonian m px py p * U = schwingerDiracSpinDirectSum p M
    rw [hm, hpx, hpy, hZero, schwinger_fourHamiltonian_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, schwingerDiracSpinDirectSum, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.conjTranspose_apply]
  · have hM2C : (M : ℂ) ^ 2 = (m : ℂ) ^ 2 + (px : ℂ) ^ 2 + (py : ℂ) ^ 2 := by
      exact_mod_cast hM2
    let W := schwingerSpinColumns m px py M
    let U : Matrix (Fin 4) (Fin 4) ℂ := (M : ℂ)⁻¹ • W
    have hScalar : star ((M : ℂ)⁻¹) * (M : ℂ)⁻¹ * (M : ℂ)^2 = 1 := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      field_simp [Complex.ofReal_ne_zero.mpr hZero]
    have hUnit : Uᴴ * U = 1 := by
      unfold U
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      unfold W
      rw [schwingerSpinColumns_gram m px py M hM2C, smul_smul, hScalar, one_smul]
    refine ⟨U, hUnit, mul_eq_one_comm.mp hUnit, ?_⟩
    intro p
    have hIntertwines :
        schwingerDiracFourHamiltonian m px py p * U = U * schwingerDiracSpinDirectSum p M := by
      unfold U
      rw [Matrix.mul_smul, Matrix.smul_mul, schwingerSpinColumns_intertwines m px py M p hM2C]
    simpa only [← Matrix.mul_assoc, hUnit, one_mul] using congrArg (fun A ↦ Uᴴ * A) hIntertwines

private theorem schwingerSpinDirectSum_charpoly (p M : ℝ) :
    (schwingerDiracSpinDirectSum p M).charpoly =
      (X ^ 2 - C ((p : ℂ) ^ 2 + (M : ℂ) ^ 2)) ^ 2 := by
  let B := schwingerDiracTwoHamiltonian p M
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hBlock : schwingerDiracSpinDirectSum p M =
      Matrix.reindex e e (Matrix.fromBlocks B 0 0 B) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hSmall : B.charpoly = X ^ 2 - C ((p : ℂ) ^ 2 + (M : ℂ) ^ 2) := by
    rw [Matrix.charpoly_fin_two]
    dsimp only [B, schwingerDiracTwoHamiltonian]
    rw [Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    have hDet : (p : ℂ) * -(p : ℂ) - (M : ℂ) * M = -((p : ℂ) ^ 2 + (M : ℂ) ^ 2) := by
      ring
    rw [hDet, map_neg]
    simp [sub_eq_add_neg]
  rw [hBlock, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, hSmall]
  simp only [pow_two]

/-- Each distinct instantaneous energy root of the four-component
Hamiltonian has algebraic multiplicity exactly two. -/
theorem schwinger_dirac_energy_multiplicity_two (m px py p : ℝ)
    (hEnergy : 0 < p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2)) :
    let E := Real.sqrt (p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2))
    let χ := (schwingerDiracFourHamiltonian m px py p).charpoly
    rootMultiplicity (E : ℂ) χ = 2 ∧ rootMultiplicity (-(E : ℂ)) χ = 2 := by
  dsimp only
  classical
  let E := Real.sqrt (p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2))
  let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
  have hE : 0 < E := Real.sqrt_pos.mpr hEnergy
  have hSq : (E : ℂ) ^ 2 = (p : ℂ) ^ 2 + (M : ℂ) ^ 2 := by
    exact_mod_cast (show E ^ 2 = p ^ 2 + M ^ 2 by
      rw [show M ^ 2 = m ^ 2 + px ^ 2 + py ^ 2 from Real.sq_sqrt (by positivity)]
      exact Real.sq_sqrt hEnergy.le)
  obtain ⟨U, _, hUnit, hConj⟩ := schwinger_dirac_two_equivalent_spin_blocks m px py
  have hChar := Matrix.charpoly_mul_comm (Uᴴ * schwingerDiracFourHamiltonian m px py p) U
  rw [hConj p, ← Matrix.mul_assoc, hUnit, one_mul] at hChar
  have hFactor : X ^ 2 - C ((p : ℂ) ^ 2 + (M : ℂ) ^ 2) =
      (X - C (E : ℂ)) * (X - C (-(E : ℂ))) := by
    rw [← hSq, map_pow, map_neg]
    ring
  have hPoly : (schwingerDiracFourHamiltonian m px py p).charpoly =
      ((X - C (E : ℂ)) * (X - C (-(E : ℂ)))) ^ 2 := by
    rw [← hChar, schwingerSpinDirectSum_charpoly, ← hFactor]
  have hDiff : (E : ℂ) ≠ -(E : ℂ) := by
    intro hEq
    have hRe := congrArg Complex.re hEq
    simp at hRe
    linarith
  have hRoots : (schwingerDiracFourHamiltonian m px py p).charpoly.roots =
      (2 : ℕ) • (({(E : ℂ)} : Multiset ℂ) + {-(E : ℂ)}) := by
    rw [hPoly, Polynomial.roots_pow, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  change rootMultiplicity (E : ℂ) _ = 2 ∧ rootMultiplicity (-(E : ℂ)) _ = 2
  constructor <;> rw [← Polynomial.count_roots, hRoots] <;>
    simp [two_nsmul, hDiff, hDiff.symm]

end Coelestis.QuantumFieldTheory
