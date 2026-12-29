import Coelestis.Plasma.WoltjerTorusL2InverseCurl

/-!
# Inverse curl for a nonzero transverse cosine mode

An axis wavevector of unit length preserves the squared amplitude of the
unit transverse mode. On the unit torus that mode gives input data with a
nonzero first coefficient and finite magnetic squared-amplitude sum.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.Plasma

private def frequencies (n : ℕ) : Fin 3 → ℤ := ![(n : ℤ) + 1, 0, 0]

private def coefficients (n : ℕ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  if n = 0 then (![0, 1, 0], 0) else 0

example :
    let k : Fin 3 → ℝ := ![1, 0, 0]
    let p : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![0, 1, 0], 0)
    let a := woltjerModePotential k p
    woltjerModeInner a a = 1 := by
  simpa [woltjerModeInner, dotProduct, Fin.sum_univ_three] using
    woltjer_mode_potential_sq_eq ![1, 0, 0] (![0, 1, 0], 0)
      (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three]) (by simp)

example :
    ∃ A B : (Fin 3 → ℝ) → Fin 3 → ℝ,
      (∀ C : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 1 C → TorusPeriodic C →
        torusIntegral (fun x => B x ⬝ᵥ C x) =
          torusIntegral (fun x => A x ⬝ᵥ torusCurl C x)) ∧
      (2 * Real.pi) * |torusIntegral (fun x => A x ⬝ᵥ B x)| ≤
        torusIntegral (fun x => B x ⬝ᵥ B x) := by
  have hInj : Function.Injective frequencies := by
    intro j l h
    have h0 : (j : ℤ) + 1 = (l : ℤ) + 1 := congrFun h 0
    omega
  have hOpp (j l : ℕ) : frequencies j ≠ -frequencies l := by
    intro h
    have h0 : (j : ℤ) + 1 = -((l : ℤ) + 1) := congrFun h 0
    omega
  have hCos (j : ℕ) : woltjerWaveVector (frequencies j) ⬝ᵥ (coefficients j).1 = 0 := by
    by_cases hj : j = 0 <;>
      simp [hj, coefficients, frequencies, woltjerWaveVector, dotProduct, Fin.sum_univ_three]
  have hSin (j : ℕ) : woltjerWaveVector (frequencies j) ⬝ᵥ (coefficients j).2 = 0 := by
    by_cases hj : j = 0 <;> simp [hj, coefficients]
  have hB : Summable (fun j => woltjerModeInner (coefficients j) (coefficients j)) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    simp [coefficients, Finset.mem_singleton.not.mp hj, woltjerModeInner]
  obtain ⟨A, B, _, _, _, _, _, _, hCurl, hBound⟩ :=
    woltjer_torus_l2_reconstruct_of_summable_magnetic_modes
      frequencies hInj hOpp coefficients hCos hSin hB
  exact ⟨A, B, hCurl, hBound⟩

end Coelestis.Plasma
