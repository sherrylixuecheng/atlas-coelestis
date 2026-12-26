import DFT.Lattice.TDDFT.Dynamics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# DF-15 · Two potentials, one time-dependent density

One particle on two sites with hopping entry `4`, started on the first site. The static
potentials `(3,-3)` and `(-3,3)` differ by a nonconstant function and produce the same site
densities at all times: `n₀(t) = cos²(5t) + (9/25) sin²(5t)`, `n₁(t) = (16/25) sin²(5t)`.
Thus the uniqueness statement of DF-15.2 fails when the condition that `K(ψ) + 11ᵀ` is
invertible at the initial state is dropped, with symmetric `H0`, a common initial state and
time-independent (hence analytic) potentials kept.

Mechanism: complex conjugation combined with a sign change on one sublattice maps the evolution
in `v` to the evolution in `-v` for nearest-neighbour hopping on a bipartite graph. Only the
two-site instance is formalized. The continuum Runge–Gross theorem is not affected.
Catalogue id: DF-15. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open DFT.Lattice.TDDFT DFT.Lattice.HK Matrix

/-- Hopping matrix of the dimer. -/
def dimerHopping : Matrix (Fin 2) (Fin 2) ℝ := !![0, 4; 4, 0]

/-- Site occupations of the two one-particle configurations. -/
def dimerOcc (j c : Fin 2) : ℝ := if j = c then 1 else 0

/-- Real and imaginary parts of the evolved state in the potential `(3s,-3s)`, `s² = 1`. -/
noncomputable def dimerPath (s t : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![Real.cos (5 * t), 0],
    ![-(3 * s / 5) * Real.sin (5 * t), -(4 / 5) * Real.sin (5 * t)])

private theorem dimer_field (s t : ℝ) (hs : s ^ 2 = 1) :
    schr dimerHopping dimerOcc ![3 * s, -(3 * s)] (dimerPath s t) =
      (![-(5 * Real.sin (5 * t)), 0], ![-(3 * s * Real.cos (5 * t)), -(4 * Real.cos (5 * t))]) := by
  refine Prod.ext ?_ ?_
  · funext i
    fin_cases i
    · simp [schr, hamN, dimerHopping, dimerOcc, dimerPath, mulVec, dotProduct,
        Fin.sum_univ_two, diagonal_apply]
      linear_combination (-(9 / 5) * Real.sin (5 * t)) * hs
    · simp [schr, hamN, dimerHopping, dimerOcc, dimerPath, mulVec, dotProduct,
        Fin.sum_univ_two, diagonal_apply] <;> ring
  · funext i
    fin_cases i
    · simp [schr, hamN, dimerHopping, dimerOcc, dimerPath, mulVec, dotProduct,
        Fin.sum_univ_two, diagonal_apply] <;> ring
    · simp [schr, hamN, dimerHopping, dimerOcc, dimerPath, mulVec, dotProduct,
        Fin.sum_univ_two, diagonal_apply] <;> ring

/-- The explicit path solves the lattice Schrödinger equation. -/
theorem dimerPath_hasDerivAt (s t : ℝ) (hs : s ^ 2 = 1) :
    HasDerivAt (dimerPath s)
      (schr dimerHopping dimerOcc ![3 * s, -(3 * s)] (dimerPath s t)) t := by
  have hInner : HasDerivAt (fun x : ℝ => 5 * x) 5 t := by
    simpa using (hasDerivAt_id t).const_mul (5 : ℝ)
  have hSin : HasDerivAt (fun x : ℝ => Real.sin (5 * x)) (Real.cos (5 * t) * 5) t := hInner.sin
  have hCos : HasDerivAt (fun x : ℝ => Real.cos (5 * x)) (-Real.sin (5 * t) * 5) t := hInner.cos
  rw [dimer_field s t hs]
  refine HasDerivAt.prodMk ?_ ?_
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun x : ℝ => Real.cos (5 * x)) (-(5 * Real.sin (5 * t))) t
      exact hCos.congr_deriv (by ring)
    · change HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t
      exact hasDerivAt_const t 0
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun x : ℝ => -(3 * s / 5) * Real.sin (5 * x))
        (-(3 * s * Real.cos (5 * t))) t
      exact (hSin.const_mul (-(3 * s / 5))).congr_deriv (by ring)
    · change HasDerivAt (fun x : ℝ => -(4 / 5 : ℝ) * Real.sin (5 * x))
        (-(4 * Real.cos (5 * t))) t
      exact (hSin.const_mul (-(4 / 5 : ℝ))).congr_deriv (by ring)

/-- Same initial state and same density at all times for two potentials that do not differ by
a constant. -/
theorem td_density_does_not_determine_potential :
    ∃ (v v' : Fin 2 → ℝ) (ψ ψ' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      ψ 0 = ψ' 0 ∧
      (∀ t, HasDerivAt ψ (schr dimerHopping dimerOcc v (ψ t)) t) ∧
      (∀ t, HasDerivAt ψ' (schr dimerHopping dimerOcc v' (ψ' t)) t) ∧
      (∀ t i, tdens dimerOcc (ψ t) i = tdens dimerOcc (ψ' t) i) ∧
      ¬ ∃ c : ℝ, ∀ i, v i - v' i = c := by
  refine ⟨![3 * 1, -(3 * 1)], ![3 * (-1), -(3 * (-1))], dimerPath 1, dimerPath (-1), ?_,
    fun t => dimerPath_hasDerivAt 1 t (by norm_num),
    fun t => dimerPath_hasDerivAt (-1) t (by norm_num), ?_, ?_⟩
  · simp [dimerPath]
  · intro t i
    fin_cases i <;>
      simp [tdens, Qf, Nmat, dimerOcc, dimerPath, mulVec, dotProduct, Fin.sum_univ_two,
        diagonal_apply] <;> ring
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    norm_num at h0 h1
    linarith

end Coelestis.DFT
