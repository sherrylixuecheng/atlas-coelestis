import Coelestis.SolidState.LatticeDynamicalMatrix

/-!
# Tests for the lattice dynamical matrix and the Cartesian acoustic sum rule

1. **The hypotheses can hold together**: the monatomic nearest-neighbour chain (`d = n = 1`, one
   atom, spring `C`) has force constants `Φ(0) = 2C`, `Φ(±1) = -C`; they satisfy the pair
   symmetry and the acoustic sum rule, the mass is positive, and the rigid translation is a
   nonzero zero mode of `D(0)`.
2. **Known answer**: for this chain `D(q) = (4C/M) sin²(q/2)`, the SS-30 dispersion
   `monatomicOmegaSq C M q 1`.
-/

namespace Coelestis.SolidState.LatticeTest

open Coelestis.SolidState Matrix Complex

/-- Non-vacuity: all hypotheses of the headline theorems hold together for the chain with
`C = 1`, `M = 1`, and the conclusions follow; the rigid translation is a nonzero zero mode. -/
example :
    (dynamicalMatrix (chainΦ 1) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))).IsHermitian ∧
      dynamicalMatrix (chainΦ 1) (fun _ => (1 : ℝ)) 0 *ᵥ rigidTranslation (fun _ => 1) 0 = 0 ∧
      rigidTranslation (fun _ : Unit => (1 : ℝ)) (0 : Fin 1) ≠ 0 := by
  refine ⟨dynamicalMatrix_isHermitian _ _ (chainΦ_symm 1) _,
    (acoustic_sum_rule_iff_translation_zero_modes _ _ (fun _ => one_pos)).mp
      (chainΦ_acoustic 1) 0, ?_⟩
  intro h
  have := congrFun h ((), 0)
  simp [rigidTranslation] at this

/-- The monatomic chain has a zero eigenvalue at zero wave number. -/
example (C M : ℝ) (hMass : 0 < M) :
    dynamicalMatrix (chainΦ C) (fun _ => M) (fun _ => 0) ((), 0) ((), 0) = 0 := by
  simpa [monatomicOmegaSq_zone_centre] using chain_dynamicalMatrix C M 0 hMass ((), 0) ((), 0)

/-- Known answer at the zone boundary: for `C = 3`, `M = 2`, `q = π` the dynamical matrix
is `(4·3/2) sin²(π/2) = 6`. -/
example : dynamicalMatrix (chainΦ 3) (fun _ => (2 : ℝ)) (fun _ => Real.pi) ((), 0) ((), 0) = 6 := by
  rw [chain_dynamicalMatrix 3 2 Real.pi (by norm_num), monatomicOmegaSq]
  rw [show Real.pi * 1 / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

end Coelestis.SolidState.LatticeTest
