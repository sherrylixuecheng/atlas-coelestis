import Coelestis.CondensedMatter.BetheOneMagnon

/-! The alternating plane wave on a four-site ring has shifted energy −2 for J = 1. -/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example : xxxOneMagnon 1 (fun x : ℤ => (-1 : ℂ) ^ x) 0 = -2 := by
  have h := (xxxOneMagnon_periodic_eigenpair 4 (by decide) 1 (-1) (by norm_num)).2.2 0
  norm_num at h
  exact h


/-! CD-44 restore: spin eigenvectors and the discrete Fourier basis. -/

-- Known answer: the `z = i` plane-wave state is `i` at the spin flip on site 1 of four sites.
example : xxxOneMagnonState 4 Complex.I (xxxSingleFlip (1 : Fin 4)) = Complex.I := by
  rw [xxxOneMagnonState_singleFlip]
  simp

-- Non-vacuity: `z = i`, `i⁴ = 1`, is a spin eigenvector with energy `-J` for `J = 1`.
example (s : Fin 4 → Bool) :
    xxxPeriodicExchange (finRotate 4) 1 (xxxOneMagnonState 4 Complex.I) s =
      -1 * xxxOneMagnonState 4 Complex.I s := by
  rw [(xxxOneMagnon_spin_eigenvector 4 (by norm_num) 1 Complex.I (by norm_num)).1 s]
  congr 1
  simp [Complex.inv_I]

-- Completeness applied to the uniform one-magnon state.
example : xxxOneMagnonState 4 1 = ∑ k : Fin 4, ((4 : ℂ)⁻¹ * ∑ y : Fin 4,
    xxxOneMagnonState 4 1 (xxxSingleFlip y) * ((xxxRingRoot 4 ^ (k : ℕ)) ^ (y : ℕ))⁻¹) •
      xxxOneMagnonState 4 (xxxRingRoot 4 ^ (k : ℕ)) := by
  have h := xxxOneMagnon_fourier_complete 4 (by norm_num) (xxxOneMagnonState 4 1)
    (fun s hs => xxxOneMagnonState_off_sector 1 s hs)
  exact h

example : LinearIndependent ℂ (fun k : Fin 4 => xxxOneMagnonState 4 (xxxRingRoot 4 ^ (k : ℕ))) :=
  xxxOneMagnon_fourier_linearIndependent 4 (by norm_num)

end Coelestis.CondensedMatter
