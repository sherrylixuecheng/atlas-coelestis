import DFT.Lattice.TDDFT.Frozen
import Mathlib

/-!
# Complete spectrum of the half-filled Hubbard dimer sector (CD-10)

Theory: the two-electron, zero-magnetization sector of the two-site Hubbard model in the
vendored up-first ordering.
Setting: real hopping and interaction, four-dimensional sector matrix `hubD`.
Proved: a real number is an eigenvalue exactly when it is `0`, `U`, or a root of
`x² - U x - 4 t²`; every eigenvector outside the first two eigenvalues is symmetric under the
exchange of the two sites and orthogonal to the triplet; at zero hopping the value `0` is
doubly degenerate, so the ground state is not unique.
Proof sketch: subtract the paired component equations.
Not covered: the other particle-number sectors (listed on paper), longer chains, dynamics.
Catalogue id: CD-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix DFT.Lattice.TDDFT

/-- Component form of the eigenvalue equation. -/
theorem hubD_eigen_iff (t U x : ℝ) (v : Fin 4 → ℝ) :
    hubD t U *ᵥ v = x • v ↔
      U * v 0 - t * (v 1 + v 2) = x * v 0 ∧ -t * (v 0 + v 3) = x * v 1 ∧
        -t * (v 0 + v 3) = x * v 2 ∧ U * v 3 - t * (v 1 + v 2) = x * v 3 := by
  have hRow (i : Fin 4) : (hubD t U *ᵥ v) i = hubD t U i 0 * v 0 + hubD t U i 1 * v 1 +
      hubD t U i 2 * v 2 + hubD t U i 3 * v 3 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    rw [hRow] at h0 h1 h2 h3
    simp [hubD] at h0 h1 h2 h3
    exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2,
      by linear_combination h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    rw [hRow]
    fin_cases i
    · simp [hubD]
      linear_combination h0
    · simp [hubD]
      linear_combination h1
    · simp [hubD]
      linear_combination h2
    · simp [hubD]
      linear_combination h3

/-- Away from the eigenvalues `0` and `U`, eigenvectors are symmetric in both pairs. -/
theorem hubD_eigenvector_symmetric {t U x : ℝ} {v : Fin 4 → ℝ} (hx : x ≠ 0) (hxU : x ≠ U)
    (hEigen : hubD t U *ᵥ v = x • v) : v 1 = v 2 ∧ v 0 = v 3 ∧ v ⬝ᵥ tripD = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := (hubD_eigen_iff t U x v).mp hEigen
  have hInner : v 1 = v 2 := mul_left_cancel₀ hx (h1.symm.trans h2)
  have hOuter : v 0 = v 3 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr hxU.symm) ?_
    linear_combination h0 - h3
  refine ⟨hInner, hOuter, ?_⟩
  simp only [dotProduct, Fin.sum_univ_four, tripD]
  simp [hInner]

/-- The complete list of eigenvalues of the sector. -/
theorem hubD_eigenvalue_iff (t U x : ℝ) :
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ hubD t U *ᵥ v = x • v) ↔
      x = 0 ∨ x = U ∨ x ^ 2 - U * x - 4 * t ^ 2 = 0 := by
  have hTriplet : tripD ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    norm_num [tripD] at h1
  constructor
  · rintro ⟨v, hv, hEigen⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    by_cases hxU : x = U
    · exact Or.inr (Or.inl hxU)
    refine Or.inr (Or.inr ?_)
    by_contra hRoot
    obtain ⟨hInner, hOuter, _⟩ := hubD_eigenvector_symmetric hx hxU hEigen
    obtain ⟨h0, h1, _, _⟩ := (hubD_eigen_iff t U x v).mp hEigen
    rw [← hInner] at h0
    rw [← hOuter] at h1
    have hZero : v 0 = 0 := by
      refine (mul_eq_zero.mp (?_ : (x ^ 2 - U * x - 4 * t ^ 2) * v 0 = 0)).resolve_left hRoot
      linear_combination -x * h0 + 2 * t * h1
    have hOne : v 1 = 0 := by
      rw [hZero] at h1
      refine (mul_eq_zero.mp (?_ : x * v 1 = 0)).resolve_left hx
      linear_combination -h1
    apply hv
    funext i
    fin_cases i
    · exact hZero
    · exact hOne
    · exact hInner.symm.trans hOne
    · exact hOuter.symm.trans hZero
  · rintro (rfl | rfl | hRoot)
    · exact ⟨tripD, hTriplet, hubD_triplet t U⟩
    · refine ⟨![1, 0, 0, -1], fun h => ?_, (hubD_eigen_iff _ _ _ _).mpr ?_⟩
      · have h0 := congrFun h 0
        norm_num at h0
      · simp
    · by_cases hx : x = 0
      · subst hx
        exact ⟨tripD, hTriplet, hubD_triplet t U⟩
      · refine ⟨![x, -2 * t, -2 * t, x], fun h => hx ?_, (hubD_eigen_iff _ _ _ _).mpr ?_⟩
        · simpa using congrFun h 0
        · simp
          refine ⟨by linear_combination -hRoot, by ring, by ring, by linear_combination -hRoot⟩

/-- Without hopping the sector has two independent zero-energy vectors: uniqueness of the
repulsive ground state needs `t ≠ 0`. -/
theorem hubD_zero_hopping_degenerate (U : ℝ) :
    hubD 0 U *ᵥ ![0, 1, 0, 0] = (0 : ℝ) • ![0, 1, 0, 0] ∧
      hubD 0 U *ᵥ ![0, 0, 1, 0] = (0 : ℝ) • ![0, 0, 1, 0] := by
  constructor <;> rw [hubD_eigen_iff] <;> simp

end Coelestis.CondensedMatter
