import PhyslibAlpha.QuantumMechanics.Hydrogen.Degeneracy
import Mathlib.Tactic

/-!
# AM-05 · The position operator realizes the dipole channels `l → l ± 1`

The dipole selection rule assumes an odd rank-one tensor operator. On harmonic polynomials the
multiplication by a coordinate provides it: for `P` harmonic and homogeneous of degree `l` in `d`
variables with `a (2l + d − 2) = 1`,
`x_i P = (x_i P − a r² ∂_i P) + a r² ∂_i P`,
where the first bracket is harmonic of degree `l + 1` and `∂_i P` is harmonic of degree `l − 1`.
On the unit sphere (`r² = 1`) this is the decomposition of `x_i Y_l` into degrees `l ± 1` only.

Setting and assumptions: real polynomials in finitely many variables. Radial matrix elements and
the electromagnetic transition rate are not covered.

Proof sketch: `Δ(x_i P) = 2 ∂_i P` and `Δ(r² Q) = (2d + 4m) Q` for harmonic `Q` of degree `m`,
by the product rule and Euler's identity; take `Q = ∂_i P`, `m = l − 1`.

Catalogue id: AM-05. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open MvPolynomial PhyslibAlpha.Hydrogen

variable {d : ℕ}

private theorem polyLaplacian_mul (A B : MvPolynomial (Fin d) ℝ) :
    polyLaplacian d (A * B) = polyLaplacian d A * B + 2 * ∑ k, pderiv k A * pderiv k B +
      A * polyLaplacian d B := by
  simp only [polyLaplacian_apply, pderiv_mul, map_add]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem pderiv_coordinate (k i : Fin d) :
    pderiv k (X i : MvPolynomial (Fin d) ℝ) = if k = i then 1 else 0 := by
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, pderiv_X_self]
  · rw [if_neg hki, pderiv_X_of_ne (Ne.symm hki)]

private theorem polyLaplacian_coordinate (i : Fin d) :
    polyLaplacian d (X i : MvPolynomial (Fin d) ℝ) = 0 := by
  rw [polyLaplacian_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [pderiv_coordinate]
  split_ifs
  · exact pderiv_one
  · exact map_zero _

private theorem pderiv_rSq (k : Fin d) : pderiv k (rSq d) = 2 * X k := by
  unfold rSq
  rw [map_sum, Finset.sum_eq_single k]
  · rw [pderiv_mul, pderiv_X_self]
    ring
  · intro b _ hbk
    rw [pderiv_mul, pderiv_X_of_ne hbk]
    ring
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private theorem polyLaplacian_rSq :
    polyLaplacian d (rSq d) = 2 * (d : MvPolynomial (Fin d) ℝ) := by
  rw [polyLaplacian_apply]
  have hSecond : ∀ k : Fin d, pderiv k (pderiv k (rSq d)) = 2 := by
    intro k
    rw [pderiv_rSq, two_mul, map_add, pderiv_X_self]
    norm_num
  simp only [hSecond, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `Δ(x_i P) = 2 ∂_i P` for harmonic `P`. -/
theorem polyLaplacian_coordinate_mul (i : Fin d) {P : MvPolynomial (Fin d) ℝ}
    (hP : polyLaplacian d P = 0) : polyLaplacian d (X i * P) = 2 * pderiv i P := by
  have hSum : ∑ k, pderiv k (X i : MvPolynomial (Fin d) ℝ) * pderiv k P = pderiv i P := by
    rw [Finset.sum_eq_single i]
    · rw [pderiv_X_self, one_mul]
    · intro b _ hbi
      rw [pderiv_X_of_ne (Ne.symm hbi), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [polyLaplacian_mul, polyLaplacian_coordinate, hP, hSum]
  ring

/-- `Δ(r² Q) = (2d + 4m) Q` for a harmonic homogeneous `Q` of degree `m`. -/
theorem polyLaplacian_rSq_mul {m : ℕ} {Q : MvPolynomial (Fin d) ℝ} (hHom : Q.IsHomogeneous m)
    (hQ : polyLaplacian d Q = 0) :
    polyLaplacian d (rSq d * Q) =
      (2 * (d : MvPolynomial (Fin d) ℝ) + 4 * (m : MvPolynomial (Fin d) ℝ)) * Q := by
  have hEuler : ∑ k, X k * pderiv k Q = m • Q := hHom.sum_X_mul_pderiv
  have hSum : ∑ k, pderiv k (rSq d) * pderiv k Q = 2 * (m • Q) := by
    rw [← hEuler, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pderiv_rSq]
    ring
  rw [polyLaplacian_mul, polyLaplacian_rSq, hQ, hSum, nsmul_eq_mul]
  ring

/-- Derivatives of harmonic polynomials are harmonic, one degree lower. -/
theorem pderiv_mem_harmonicSubmodule {l : ℕ} (i : Fin d) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ harmonicSubmodule d l) : pderiv i P ∈ harmonicSubmodule d (l - 1) := by
  obtain ⟨hHom, hKer⟩ := Submodule.mem_inf.mp hP
  have hLaplace : polyLaplacian d P = 0 := LinearMap.mem_ker.mp hKer
  refine Submodule.mem_inf.mpr ⟨?_, LinearMap.mem_ker.mpr ?_⟩
  · exact (mem_homogeneousSubmodule _ _).mpr
      (((mem_homogeneousSubmodule _ _).mp hHom).pderiv (i := i))
  · have hCommute : polyLaplacian d (pderiv i P) = pderiv i (polyLaplacian d P) := by
      rw [polyLaplacian_apply, polyLaplacian_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pderiv_comm k i P, pderiv_comm k i (pderiv k P)]
    rw [hCommute, hLaplace, map_zero]

/-- The degree-raising part of `x_i P` is harmonic of degree `l + 1`. -/
theorem dipole_raising_mem_harmonicSubmodule {l : ℕ} (i : Fin d) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ harmonicSubmodule d l) (a : ℝ) (ha : a * (2 * (l : ℝ) + (d : ℝ) - 2) = 1) :
    X i * P - C a * (rSq d * pderiv i P) ∈ harmonicSubmodule d (l + 1) := by
  obtain ⟨hHomP, hKer⟩ := Submodule.mem_inf.mp hP
  have hHom : P.IsHomogeneous l := (mem_homogeneousSubmodule _ _).mp hHomP
  have hLaplace : polyLaplacian d P = 0 := LinearMap.mem_ker.mp hKer
  obtain ⟨hHomDer, hKerDer⟩ := Submodule.mem_inf.mp (pderiv_mem_harmonicSubmodule i hP)
  have hDer : (pderiv i P).IsHomogeneous (l - 1) := (mem_homogeneousSubmodule _ _).mp hHomDer
  have hLaplaceDer : polyLaplacian d (pderiv i P) = 0 := LinearMap.mem_ker.mp hKerDer
  have hFirst : (X i * P).IsHomogeneous (l + 1) := by
    rw [add_comm l 1]
    exact (isHomogeneous_X ℝ i).mul hHom
  have hSmul : C a * (rSq d * pderiv i P) = a • (rSq d * pderiv i P) := by rw [smul_eq_C_mul]
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    have hZero : pderiv i P = 0 := pderiv_eq_zero_of_isHomogeneous_zero hHom i
    rw [hZero, mul_zero, mul_zero, sub_zero]
    refine Submodule.mem_inf.mpr
      ⟨(mem_homogeneousSubmodule _ _).mpr hFirst, LinearMap.mem_ker.mpr ?_⟩
    rw [polyLaplacian_coordinate_mul i hLaplace, hZero, mul_zero]
  · refine Submodule.mem_inf.mpr ⟨?_, LinearMap.mem_ker.mpr ?_⟩
    · have hSecond : (rSq d * pderiv i P).IsHomogeneous (l + 1) := by
        have h := (rSq_isHomogeneous d).mul hDer
        rwa [show 2 + (l - 1) = l + 1 by omega] at h
      rw [hSmul]
      exact Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr hFirst)
        (Submodule.smul_mem _ a ((mem_homogeneousSubmodule _ _).mpr hSecond))
    · have hCast : ((l - 1 : ℕ) : MvPolynomial (Fin d) ℝ) = (l : MvPolynomial (Fin d) ℝ) - 1 := by
        rw [Nat.cast_sub hl, Nat.cast_one]
      have hCoefficient : (C a : MvPolynomial (Fin d) ℝ) *
          (2 * (l : MvPolynomial (Fin d) ℝ) + (d : MvPolynomial (Fin d) ℝ) - 2) = 1 := by
        have h := congrArg (C : ℝ → MvPolynomial (Fin d) ℝ) ha
        simpa only [map_mul, map_sub, map_add, map_natCast, map_ofNat, map_one] using h
      rw [hSmul, map_sub, map_smul, polyLaplacian_coordinate_mul i hLaplace,
        polyLaplacian_rSq_mul hDer hLaplaceDer, hCast, smul_eq_C_mul]
      linear_combination (-2 * pderiv i P) * hCoefficient

/-- Multiplication by a coordinate maps degree-`l` harmonics into `H_{l+1} ⊕ r² H_{l−1}`. -/
theorem coordinate_mul_harmonic_decomposition {l : ℕ} (i : Fin d) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ harmonicSubmodule d l) (hDegree : 2 * (l : ℝ) + (d : ℝ) - 2 ≠ 0) :
    ∃ Qup ∈ harmonicSubmodule d (l + 1), ∃ Qdown ∈ harmonicSubmodule d (l - 1),
      X i * P = Qup + rSq d * Qdown := by
  let a := (2 * (l : ℝ) + (d : ℝ) - 2)⁻¹
  refine ⟨X i * P - C a * (rSq d * pderiv i P),
    dipole_raising_mem_harmonicSubmodule i hP a (inv_mul_cancel₀ hDegree),
    a • pderiv i P, Submodule.smul_mem _ a (pderiv_mem_harmonicSubmodule i hP), ?_⟩
  rw [smul_eq_C_mul]
  ring

end Coelestis.AMOPhysics
