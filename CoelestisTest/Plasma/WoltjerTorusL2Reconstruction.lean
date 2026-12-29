import Coelestis.Plasma.WoltjerTorusL2Reconstruction

/-!
# Unit transverse first-frequency witness for L² reconstruction

The nonzero first coefficient is a unit cosine along the second axis.
All subsequent coefficients vanish. The first cutoff at the origin
therefore has second component one.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.Plasma

private def frequencies (n : ℕ) : Fin 3 → ℤ := ![(n : ℤ) + 1, 0, 0]

private def coefficients (n : ℕ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  if n = 0 then (![0, 1, 0], 0) else 0

example :
    woltjerSynthesis (fun j : Fin 1 => woltjerWaveVector (frequencies j))
      (fun j => coefficients j) 0 1 = 1 := by
  simp [woltjerSynthesis, Fin.sum_univ_one, coefficients]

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
  have hA : Summable (fun j =>
      let a := woltjerModePotential (woltjerWaveVector (frequencies j)) (coefficients j)
      woltjerModeInner a a) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    simp [coefficients, Finset.mem_singleton.not.mp hj, woltjerModePotential, woltjerModeInner]
  obtain ⟨A, B, _, _, _, _, _, _, hCurl, hBound⟩ :=
    woltjer_torus_l2_reconstruct frequencies hInj hOpp coefficients hCos hSin hB hA
  exact ⟨A, B, hCurl, hBound⟩

end Coelestis.Plasma
