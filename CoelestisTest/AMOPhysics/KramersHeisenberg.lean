import Coelestis.AMOPhysics.KramersHeisenberg

/-!
# Tests for AM-23 · Kramers–Heisenberg dispersion formula

1. **The hypotheses can hold together.** For the two-level atom `E = (0, 1)` with off-diagonal
   dipole `D = [[0, 1], [1, 0]]` (Hermitian, level `0` non-degenerate), the non-resonance hypotheses of
   AM-23.2 hold at `ω = ω' = 1/2`, those of AM-23.7 hold for every `ω² ≠ 1`, and those of AM-23.11
   hold.
2. **Known answers.** For that atom `α(ω) = 2 / (1 − ω²)`, so `α(1/2) = 8/3`, the resolvent matrix
   element of AM-23.2 equals `−8/3`, `α(0) = 2` and the RS-02 static polarizability (one field
   direction) is `2`. For a three-level ladder `E = (0, 2, 1)` with dipole couplings `0 ↔ 1` and
   `1 ↔ 2` equal to `1`, the Raman amplitude `0 → 2` on shell is `1/(2 − ω) + 1/(1 + ω)`, i.e.
   `12/5` at `ω = 3/2` and `ω' = 1/2`.
-/

namespace Coelestis.AMOPhysics.Test

open Matrix Filter Topology Coelestis.AMOPhysics

/-- Two-level energies `E₀ = 0`, `E₁ = 1`. -/
def twoE : Fin 2 → ℝ := ![0, 1]

/-- Off-diagonal two-level dipole matrix. -/
def twoD : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem twoD_isHermitian : twoD.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoD, Matrix.conjTranspose_apply]

theorem twoE_nondeg : ∀ n : Fin 2, n ≠ 0 → twoE n ≠ twoE 0 := by
  intro n hn; fin_cases n
  · exact absurd rfl hn
  · simp [twoE]

/-- Known answer: `α(ω) = 2 / (1 − ω²)` for `ω² ≠ 1`. -/
theorem two_level_polarizability (ω : ℝ) (hω : ω ^ 2 ≠ 1) :
    khPolarizability twoE twoD twoD 0 ω = ((2 / (1 - ω ^ 2) : ℝ) : ℂ) := by
  rw [khPolarizability_eq_real twoE twoD 0 ω twoD_isHermitian]
  · congr 1
    simp [Fin.sum_univ_two, twoE, twoD, Complex.normSq]
  · intro n hn; fin_cases n
    · exact absurd rfl hn
    · simpa [twoE] using Ne.symm hω

theorem two_level_polarizability_half : khPolarizability twoE twoD twoD 0 (1 / 2) = 8 / 3 := by
  rw [two_level_polarizability _ (by norm_num)]; push_cast; norm_num

/-- AM-23.2's hypotheses hold at `ω = ω' = 1/2`, and the resolvent matrix element is `−8/3`. -/
theorem two_level_resolvent :
    -((twoD * khResolvent twoE ((twoE 0 + 1 / 2 : ℝ) : ℂ) * twoD +
        twoD * khResolvent twoE ((twoE 0 - 1 / 2 : ℝ) : ℂ) * twoD) 0 0) = 8 / 3 := by
  rw [← kramersHeisenberg_eq_resolvent twoE twoD twoD 0 0 (1 / 2) (1 / 2)]
  · exact two_level_polarizability_half
  · intro n; fin_cases n <;> norm_num [twoE]
  · intro n; fin_cases n <;> norm_num [twoE]

theorem two_level_static : khPolarizability twoE twoD twoD 0 0 = 2 := by
  rw [two_level_polarizability _ (by norm_num)]; norm_num

/-- RS-02's static polarizability for one field direction is `2`, the `ω → 0` limit of `α(ω)`. -/
theorem two_level_sos :
    Response.sosPolarizability twoE (fun _ : Unit => twoD) 0 () () = 2 := by
  have h := khPolarizability_zero_eq_sosPolarizability twoE (fun _ : Unit => twoD) 0
    (fun _ => twoD_isHermitian) () ()
  rw [two_level_static] at h
  exact_mod_cast h.symm

theorem two_level_static_limit :
    Tendsto (khPolarizability twoE twoD twoD 0) (𝓝 0) (𝓝 2) := by
  have h := tendsto_khPolarizability_static twoE (fun _ : Unit => twoD) 0
    (fun _ => twoD_isHermitian) twoE_nondeg () ()
  rwa [two_level_sos, Complex.ofReal_ofNat] at h

/-- Three-level ladder energies `E = (0, 2, 1)`. -/
def ladderE : Fin 3 → ℝ := ![0, 2, 1]

/-- Dipole couplings `0 ↔ 1` and `1 ↔ 2`. -/
def ladderD : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

/-- Known Raman answer: on shell (`ω' = ω + E₀ − E₂ = 1/2` at `ω = 3/2`) the amplitude `0 → 2`
is `1/(2 − ω) + 1/(1 + ω) = 12/5`. -/
theorem ladder_raman :
    kramersHeisenberg ladderE ladderD ladderD 0 2 (3 / 2) (1 / 2) = 12 / 5 := by
  rw [kramersHeisenberg_onShell _ _ _ _ _ _ _ (by norm_num [ladderE])]
  simp [Fin.sum_univ_three, ladderE, ladderD]
  norm_num

end Coelestis.AMOPhysics.Test
