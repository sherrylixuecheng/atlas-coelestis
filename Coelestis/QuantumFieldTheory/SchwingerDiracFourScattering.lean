import Coelestis.QuantumFieldTheory.SchwingerDiracSpinBlocks
import Coelestis.QuantumFieldTheory.SchwingerDiracScattering

/-!
# QF-233 · Four-component Dirac scattering with arbitrary incident spin

The chiral Dirac Fourier Hamiltonian evolves a four-component spinor with
longitudinal momentum `k+bt`. In its constant orthonormal spin basis the
two channels obey identical two-component scattering equations. Their
squared norms and positive-energy weights add. A nonzero component can
be normalized before applying the two-component scattering theorem,
while a zero component remains zero. The total outgoing weight is
therefore independent of the incident coherent spin superposition.

The affine energy-projector formula is a spectral projection at nonzero
energy. At the isolated zero-energy crossing in the massless channel
the formula takes the value one-half times the identity by convention.
The asymptotic weights are insensitive to the convention at that point.
Many-body vacuum persistence and asymptotic scattering phases are separate.
-/

set_option autoImplicit false

open Matrix Complex Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

open Coelestis.ExcitedStates

/-- The squared spinor norm in the chiral coordinates. -/
def schwingerDiracFourNormSq (ψ : Fin 4 → ℂ) : ℝ :=
  ∑ j, Complex.normSq (ψ j)

/-- The affine positive-energy spectral operator, with the half-identity
convention at zero energy. -/
noncomputable def schwingerDiracFourPositiveProjector (m px py p : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (1 + ((Real.sqrt (p ^ 2 + (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) ^ 2) : ℝ) : ℂ)⁻¹ •
      schwingerDiracFourHamiltonian m px py p)

/-- The full spinor expectation of the instantaneous positive-energy operator. -/
noncomputable def schwingerDiracFourPositiveWeight (m px py p : ℝ) (ψ : Fin 4 → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (schwingerDiracFourPositiveProjector m px py p *ᵥ ψ)).re

/-- The actual four-component Fourier Dirac equation in a constant longitudinal field. -/
def IsSchwingerDiracFourMode (b k m px py : ℝ) (ψ : ℝ → Fin 4 → ℂ) : Prop :=
  ∀ (t : ℝ) (i : Fin 4), HasDerivAt (fun s => ψ s i)
    (-Complex.I * (schwingerDiracFourHamiltonian m px py (k + b * t) *ᵥ ψ t) i) t

private theorem schwinger_spinDirectSum_mulVec (p M : ℝ) (x : Fin 4 → ℂ) :
    schwingerDiracSpinDirectSum p M *ᵥ x =
      ![(p : ℂ) * x 0 + M * x 1, (M : ℂ) * x 0 - p * x 1,
        (p : ℂ) * x 2 + M * x 3, (M : ℂ) * x 2 - p * x 3] := by
  funext j
  fin_cases j <;>
    simp [schwingerDiracSpinDirectSum, mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three, sub_eq_add_neg]

/-- A constant unitary spin basis takes the four-component equation to two
independent copies of the two-component equation. -/
theorem schwinger_dirac_four_mode_blocks (b k m px py : ℝ) (ψ : ℝ → Fin 4 → ℂ)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (hRight : U * Uᴴ = 1)
    (hConj : ∀ p : ℝ, Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
      schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)))
    (hMode : IsSchwingerDiracFourMode b k m px py ψ) :
    let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
    let x (t : ℝ) := Uᴴ *ᵥ ψ t
    IsSchwingerDiracMode b k M (fun t => x t 0) (fun t => x t 1) ∧
      IsSchwingerDiracMode b k M (fun t => x t 2) (fun t => x t 3) := by
  dsimp only
  let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
  let x (t : ℝ) := Uᴴ *ᵥ ψ t
  have hInter (p : ℝ) :
      Uᴴ * schwingerDiracFourHamiltonian m px py p = schwingerDiracSpinDirectSum p M * Uᴴ := by
    have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A * Uᴴ) (hConj p)
    simpa only [Matrix.mul_assoc, hRight, Matrix.mul_one] using h
  have hDeriv (t : ℝ) (i : Fin 4) :
      HasDerivAt (fun s => x s i)
        (-I * (schwingerDiracSpinDirectSum (k + b * t) M *ᵥ x t) i) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => (hMode t j).const_mul (Uᴴ i j))
    refine h.congr_deriv ?_
    calc
      _ = -I * (Uᴴ *ᵥ (schwingerDiracFourHamiltonian m px py (k + b * t) *ᵥ ψ t)) i := by
        let y := schwingerDiracFourHamiltonian m px py (k + b * t) *ᵥ ψ t
        change (∑ j : Fin 4, Uᴴ i j * (-I * y j)) = -I * ∑ j : Fin 4, Uᴴ i j * y j
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact mul_left_comm (Uᴴ i j) (-I) (y j)
      _ = _ := by
        rw [mulVec_mulVec, hInter, ← mulVec_mulVec]
  constructor
  · intro t
    simpa only [x, M, schwinger_spinDirectSum_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
      using And.intro (hDeriv t 0) (hDeriv t 1)
  · intro t
    simpa only [x, M, schwinger_spinDirectSum_mulVec, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      using And.intro (hDeriv t 2) (hDeriv t 3)

private theorem schwinger_star_dot_self {ι : Type*} [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ∑ j, Complex.normSq (x j) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.sq_norm]

private theorem schwinger_quadratic_change {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (B *ᵥ (A *ᵥ x)) = star x ⬝ᵥ ((Aᴴ * B * A) *ᵥ x) := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec]

private noncomputable def schwingerSpinPositiveOperator (p M : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    (1 + (Real.sqrt (p ^ 2 + M ^ 2) : ℂ)⁻¹ • schwingerDiracSpinDirectSum p M)

private theorem schwinger_spin_weight_split (p M : ℝ) (x : Fin 4 → ℂ) :
    (star x ⬝ᵥ (schwingerSpinPositiveOperator p M *ᵥ x)).re =
      schwingerPositiveEnergyWeight p M (x 0) (x 1) +
        schwingerPositiveEnergyWeight p M (x 2) (x 3) := by
  simp [schwingerSpinPositiveOperator, schwingerPositiveEnergyWeight, add_mulVec, smul_mulVec,
    schwinger_spinDirectSum_mulVec, dotProduct, Fin.sum_univ_four,
    Complex.mul_re, Complex.mul_im, Complex.normSq_apply, ← Complex.ofReal_inv, div_eq_mul_inv,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

/-- Unitarity preserves the norm and the full energy weight is the sum of
the two channel weights, including for coherent superpositions. -/
theorem schwinger_dirac_four_norm_weight_split (m px py p : ℝ) (ψ : Fin 4 → ℂ)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (hLeft : Uᴴ * U = 1) (hRight : U * Uᴴ = 1)
    (hConj : Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
      schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2))) :
    let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
    let x := Uᴴ *ᵥ ψ
    schwingerDiracFourNormSq ψ =
      (Complex.normSq (x 0) + Complex.normSq (x 1)) +
        (Complex.normSq (x 2) + Complex.normSq (x 3)) ∧
    schwingerDiracFourPositiveWeight m px py p ψ =
      schwingerPositiveEnergyWeight p M (x 0) (x 1) +
        schwingerPositiveEnergyWeight p M (x 2) (x 3) := by
  dsimp only
  let x := Uᴴ *ᵥ ψ
  let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
  let P := schwingerDiracFourPositiveProjector m px py p
  have hx : U *ᵥ x = ψ := by
    change U *ᵥ (Uᴴ *ᵥ ψ) = ψ
    rw [mulVec_mulVec, hRight, one_mulVec]
  have hP : Uᴴ * P * U = schwingerSpinPositiveOperator p M := by
    unfold P schwingerDiracFourPositiveProjector schwingerSpinPositiveOperator M
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, hLeft, hConj]
  constructor
  · have h := congrArg Complex.re (schwinger_quadratic_change U (1 : Matrix (Fin 4) (Fin 4) ℂ) x)
    rw [hx, one_mulVec, mul_one, hLeft, one_mulVec] at h
    simp only [schwinger_star_dot_self, schwingerDiracFourNormSq, Fin.sum_univ_four] at h ⊢
    linarith only [h]
  · have h := congrArg Complex.re (schwinger_quadratic_change U P x)
    rw [hx, hP] at h
    exact h.trans (schwinger_spin_weight_split p M x)

private theorem schwinger_spinHamiltonian_hermitian (p M : ℝ) :
    (schwingerDiracSpinDirectSum p M)ᴴ = schwingerDiracSpinDirectSum p M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schwingerDiracSpinDirectSum, Matrix.conjTranspose_apply,
      Matrix.cons_val_two, Matrix.cons_val_three]

private theorem schwinger_spinHamiltonian_square (p M : ℝ) :
    schwingerDiracSpinDirectSum p M * schwingerDiracSpinDirectSum p M =
      ((p : ℂ) ^ 2 + (M : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schwingerDiracSpinDirectSum, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

private theorem schwinger_affine_projection (H : Matrix (Fin 4) (Fin 4) ℂ) (E : ℝ)
    (hE : E ≠ 0) (hHerm : Hᴴ = H)
    (hSq : H * H = (E : ℂ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) :
    let P := ((1 / 2 : ℝ) : ℂ) • (1 + (E : ℂ)⁻¹ • H)
    Pᴴ = P ∧ P * P = P ∧ H * P = (E : ℂ) • P := by
  dsimp only
  let c := ((1 / 2 : ℝ) : ℂ)
  let Q := (E : ℂ)⁻¹ • H
  have hEC : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE
  have hQherm : Qᴴ = Q := by
    simp [Q, Matrix.conjTranspose_smul, hHerm]
  have hQsq : Q * Q = 1 := by
    have hFactor : (E : ℂ)⁻¹ * (E : ℂ)⁻¹ * (E : ℂ) ^ 2 = 1 := by field_simp [hEC]
    change ((E : ℂ)⁻¹ • H) * ((E : ℂ)⁻¹ • H) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSq, smul_smul, hFactor, one_smul]
  have hSum : (1 + Q) * (1 + Q) = (2 : ℂ) • (1 + Q) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hQsq, two_smul]
    abel
  have hScale : c * c * 2 = c := by norm_num [c]
  have hHQ : H * Q = (E : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have hFactor : (E : ℂ)⁻¹ * (E : ℂ) ^ 2 = (E : ℂ) := by field_simp [hEC]
    change H * ((E : ℂ)⁻¹ • H) = (E : ℂ) • 1
    rw [Matrix.mul_smul, hSq, smul_smul, hFactor]
  have hEQ : (E : ℂ) • Q = H := by
    change (E : ℂ) • ((E : ℂ)⁻¹ • H) = H
    rw [smul_smul, mul_inv_cancel₀ hEC, one_smul]
  have hRange : H * (1 + Q) = (E : ℂ) • (1 + Q) := by
    rw [mul_add, mul_one, hHQ, smul_add, hEQ, add_comm]
  change (c • (1 + Q))ᴴ = c • (1 + Q) ∧
    (c • (1 + Q)) * (c • (1 + Q)) = c • (1 + Q) ∧
    H * (c • (1 + Q)) = (E : ℂ) • (c • (1 + Q))
  constructor
  · simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hQherm, c]
  constructor
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSum, smul_smul, hScale]
  · rw [Matrix.mul_smul, hRange, smul_smul, smul_smul, mul_comm c]

/-- Away from zero energy the full positive-energy operator is a Hermitian
projection and the Hamiltonian acts on its range by the positive energy. -/
theorem schwinger_dirac_four_positive_projector (m px py p : ℝ)
    (hEnergy : 0 < p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2)) :
    let E := Real.sqrt (p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2))
    let P := schwingerDiracFourPositiveProjector m px py p
    Pᴴ = P ∧ P * P = P ∧
      schwingerDiracFourHamiltonian m px py p * P = (E : ℂ) • P := by
  dsimp only
  let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
  let E := Real.sqrt (p ^ 2 + M ^ 2)
  let H := schwingerDiracFourHamiltonian m px py p
  let D := schwingerDiracSpinDirectSum p M
  have hM : M ^ 2 = m ^ 2 + px ^ 2 + py ^ 2 := Real.sq_sqrt (by positivity)
  have hEnergy' : 0 < p ^ 2 + M ^ 2 := by rwa [hM]
  have hE : 0 < E := Real.sqrt_pos.mpr hEnergy'
  have hESq : (E : ℂ) ^ 2 = (p : ℂ) ^ 2 + (M : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt hEnergy'.le)
  have hDSq : D * D = (E : ℂ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    (schwinger_spinHamiltonian_square p M).trans (by rw [hESq])
  obtain ⟨U, hLeft, hRight, hConj⟩ := schwinger_dirac_two_equivalent_spin_blocks m px py
  have hConj' : Uᴴ * H * U = D := hConj p
  have hForm : H = U * D * Uᴴ := by
    calc
      _ = (U * Uᴴ) * H * (U * Uᴴ) := by rw [hRight, one_mul, mul_one]
      _ = U * (Uᴴ * H * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hConj']
  have hHerm : Hᴴ = H := by
    rw [hForm, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      schwinger_spinHamiltonian_hermitian p M, Matrix.mul_assoc]
  have hSq : H * H = (E : ℂ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [hForm]
    calc
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hLeft, mul_one, ← Matrix.mul_assoc U]
      _ = _ := by rw [hDSq, Matrix.mul_smul, Matrix.smul_mul, mul_one, hRight]
  have hContract := schwinger_affine_projection H E hE.ne' hHerm hSq
  change _ ∧ _ ∧ H * schwingerDiracFourPositiveProjector m px py p =
    (Real.sqrt (p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2)) : ℂ) •
      schwingerDiracFourPositiveProjector m px py p
  have hEForm : E = Real.sqrt (p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2)) := by
    change Real.sqrt (p ^ 2 + M ^ 2) = Real.sqrt (p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2))
    rw [hM]
  rw [← hEForm]
  exact hContract

private theorem schwinger_spin_weight_nonneg (p M : ℝ) (u v : ℂ) :
    0 ≤ schwingerPositiveEnergyWeight p M u v := by
  let E := Real.sqrt (p ^ 2 + M ^ 2)
  by_cases hE : E = 0
  · unfold schwingerPositiveEnergyWeight
    change 0 ≤ ((1 + p / E) * Complex.normSq u + (1 - p / E) * Complex.normSq v) / 2 +
      (M / E) * (starRingEnd ℂ u * v).re
    rw [hE]
    simp only [div_zero, add_zero, sub_zero, one_mul, zero_mul]
    exact div_nonneg (add_nonneg (Complex.normSq_nonneg u) (Complex.normSq_nonneg v)) (by norm_num)
  · let x : Fin 4 → ℂ := ![u, v, 0, 0]
    let P := schwingerSpinPositiveOperator p M
    have hESq : (E : ℂ) ^ 2 = (p : ℂ) ^ 2 + (M : ℂ) ^ 2 := by
      exact_mod_cast (show E ^ 2 = p ^ 2 + M ^ 2 from Real.sq_sqrt (by positivity))
    have hDSq : schwingerDiracSpinDirectSum p M * schwingerDiracSpinDirectSum p M =
        (E : ℂ) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
      (schwinger_spinHamiltonian_square p M).trans (by rw [hESq])
    have hProj : Pᴴ = P ∧ P * P = P := by
      have h := schwinger_affine_projection _ E hE (schwinger_spinHamiltonian_hermitian p M) hDSq
      exact ⟨h.1, h.2.1⟩
    have hPos : 0 ≤ (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re := by
      rw [schwinger_star_dot_self]
      exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h := schwinger_quadratic_change P (1 : Matrix (Fin 4) (Fin 4) ℂ) x
    rw [one_mulVec, mul_one, hProj.1, hProj.2] at h
    rw [h] at hPos
    change 0 ≤ (star x ⬝ᵥ (schwingerSpinPositiveOperator p M *ᵥ x)).re at hPos
    simpa [schwinger_spin_weight_split, x, Matrix.cons_val_two, Matrix.cons_val_three,
      schwingerPositiveEnergyWeight] using hPos

private theorem schwinger_spin_weight_scale (p M r : ℝ) (u v : ℂ) :
    schwingerPositiveEnergyWeight p M ((r : ℂ) * u) ((r : ℂ) * v) =
      r ^ 2 * schwingerPositiveEnergyWeight p M u v := by
  simp [schwingerPositiveEnergyWeight, Complex.normSq_mul, Complex.normSq_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem schwinger_spin_block_norm_conserved (b k M : ℝ) (hb : 0 < b) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v) (t : ℝ) :
    Complex.normSq (u t) + Complex.normSq (v t) =
      Complex.normSq (u 0) + Complex.normSq (v 0) := by
  have hSol : IsLandauZenerSolution 1 (2 * b) M
      (fun t => u (t - k / b)) (fun t => v (t - k / b)) := by
    intro s
    obtain ⟨hu, hv⟩ := schwinger_centered_spinor_system b k M hb u v
      (fun q => (hMode q).1) (fun q => (hMode q).2) s
    constructor
    · exact hu.congr_deriv (by push_cast; ring)
    · exact hv.congr_deriv (by push_cast; ring)
  simpa only [add_sub_cancel_right, sub_self, Complex.sq_norm] using
    landauZener_norm_conserved hSol (k / b) (t + k / b)

private theorem schwinger_spin_block_weighted_scattering (b k M : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hIn : Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
      atBot (𝓝 0)) :
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t))
      atTop (𝓝 ((Complex.normSq (u 0) + Complex.normSq (v 0)) *
        Real.exp (-Real.pi * M ^ 2 / b))) := by
  let c := Complex.normSq (u 0) + Complex.normSq (v 0)
  change Tendsto _ atTop (𝓝 (c * Real.exp (-Real.pi * M ^ 2 / b)))
  by_cases hc : c = 0
  · have hZero (t : ℝ) : u t = 0 ∧ v t = 0 := by
      have hNorm := (schwinger_spin_block_norm_conserved b k M hb u v hMode t).trans hc
      have hu : Complex.normSq (u t) = 0 := by
        linarith only [hNorm, Complex.normSq_nonneg (u t), Complex.normSq_nonneg (v t)]
      have hv : Complex.normSq (v t) = 0 := by
        linarith only [hNorm, Complex.normSq_nonneg (u t), Complex.normSq_nonneg (v t)]
      exact ⟨Complex.normSq_eq_zero.mp hu, Complex.normSq_eq_zero.mp hv⟩
    have hWeight : (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u t) (v t)) =
        fun _ : ℝ => 0 := by
      funext t
      simp [schwingerPositiveEnergyWeight, (hZero t).1, (hZero t).2]
    rw [hWeight, hc, zero_mul]
    exact tendsto_const_nhds
  · have hcPos : 0 < c := lt_of_le_of_ne
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Ne.symm hc)
    let r := (Real.sqrt c)⁻¹
    have hr : r ^ 2 * c = 1 := by
      change (Real.sqrt c)⁻¹ ^ 2 * c = 1
      rw [inv_pow, Real.sq_sqrt hcPos.le, inv_mul_cancel₀ hc]
    let u' (t : ℝ) := (r : ℂ) * u t
    let v' (t : ℝ) := (r : ℂ) * v t
    have hMode' : IsSchwingerDiracMode b k M u' v' := by
      intro t
      constructor
      · exact ((hMode t).1.const_mul (r : ℂ)).congr_deriv (by dsimp [u', v']; ring)
      · exact ((hMode t).2.const_mul (r : ℂ)).congr_deriv (by dsimp [u', v']; ring)
    have hNorm' : Complex.normSq (u' 0) + Complex.normSq (v' 0) = 1 := by
      simpa only [c, u', v', Complex.normSq_mul, Complex.normSq_ofReal, pow_two, mul_add] using hr
    have hIn' : Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u' t) (v' t))
        atBot (𝓝 0) := by
      simpa only [u', v', schwinger_spin_weight_scale, mul_zero] using hIn.const_mul (r ^ 2)
    have hOut := (schwinger_dirac_scattering_occupation b k M hb u' v' hMode' hNorm' hIn').const_mul c
    have hCr : c * r ^ 2 = 1 := by rwa [mul_comm]
    simpa only [u', v', schwinger_spin_weight_scale, ← mul_assoc, hCr, one_mul] using hOut

/-- The full positive-energy outgoing probability is the Schwinger
occupation for every normalized incoming four-spinor solution. -/
theorem schwinger_dirac_four_scattering_occupation (b k m px py : ℝ) (hb : 0 < b)
    (ψ : ℝ → Fin 4 → ℂ) (hMode : IsSchwingerDiracFourMode b k m px py ψ)
    (hNorm : schwingerDiracFourNormSq (ψ 0) = 1)
    (hIncoming : Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t))
      atBot (𝓝 0)) :
    Tendsto (fun t => schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t))
      atTop (𝓝 (Real.exp (-Real.pi * (m ^ 2 + px ^ 2 + py ^ 2) / b))) := by
  obtain ⟨U, hLeft, hRight, hConj⟩ := schwinger_dirac_two_equivalent_spin_blocks m px py
  let M := Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)
  let x (t : ℝ) := Uᴴ *ᵥ ψ t
  obtain ⟨hFirst, hSecond⟩ := schwinger_dirac_four_mode_blocks b k m px py ψ U hRight hConj hMode
  have hSplit (t : ℝ) :=
    schwinger_dirac_four_norm_weight_split m px py (k + b * t) (ψ t) U hLeft hRight (hConj _)
  let w₀ (t : ℝ) := schwingerPositiveEnergyWeight (k + b * t) M (x t 0) (x t 1)
  let w₁ (t : ℝ) := schwingerPositiveEnergyWeight (k + b * t) M (x t 2) (x t 3)
  have hWeight (t : ℝ) :
      schwingerDiracFourPositiveWeight m px py (k + b * t) (ψ t) = w₀ t + w₁ t := (hSplit t).2
  have hTotal : Tendsto (fun t => w₀ t + w₁ t) atBot (𝓝 0) := by simpa only [hWeight] using hIncoming
  have hPos₀ (t : ℝ) : 0 ≤ w₀ t := schwinger_spin_weight_nonneg _ _ _ _
  have hPos₁ (t : ℝ) : 0 ≤ w₁ t := schwinger_spin_weight_nonneg _ _ _ _
  have hIn₀ : Tendsto w₀ atBot (𝓝 0) :=
    squeeze_zero hPos₀ (fun t => le_add_of_nonneg_right (hPos₁ t)) hTotal
  have hIn₁ : Tendsto w₁ atBot (𝓝 0) :=
    squeeze_zero hPos₁ (fun t => le_add_of_nonneg_left (hPos₀ t)) hTotal
  have hOut₀ := schwinger_spin_block_weighted_scattering b k M hb
    (fun t => x t 0) (fun t => x t 1) hFirst hIn₀
  have hOut₁ := schwinger_spin_block_weighted_scattering b k M hb
    (fun t => x t 2) (fun t => x t 3) hSecond hIn₁
  have hNorm' : (Complex.normSq (x 0 0) + Complex.normSq (x 0 1)) +
      (Complex.normSq (x 0 2) + Complex.normSq (x 0 3)) = 1 := (hSplit 0).1.symm.trans hNorm
  have hM : M ^ 2 = m ^ 2 + px ^ 2 + py ^ 2 := Real.sq_sqrt (by positivity)
  have hOut := hOut₀.add hOut₁
  rw [← add_mul, hNorm', one_mul, hM] at hOut
  simpa only [hWeight] using hOut

end Coelestis.QuantumFieldTheory
