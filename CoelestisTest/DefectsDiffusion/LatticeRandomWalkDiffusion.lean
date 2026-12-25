import Coelestis.DefectsDiffusion.LatticeRandomWalkDiffusion

/-!
# Tests for DD-11 · Vacancy self-diffusion from a nearest-neighbour random walk

1. **Non-vacuity.** For every cubic lattice, any jump length `a`, any number of jumps `n ≥ 1`,
   correlation factor `f > 0`, attempt frequency `ν > 0`, Boltzmann constant `k`, temperature `T`,
   entropies and enthalpies, choosing `c_v`, `w` by their Arrhenius forms, `Γ = f c_v z w` and
   `t = n/Γ` satisfies all hypotheses of `vacancyDiffusivity_log_affine` at once.
2. **Hand computations from the definitions** (not via the headline theorems): the `xx` and
   `xy` entries of the simple cubic second moment are `2a²` and `0`; the one-step mean-square
   displacement of the simple cubic walk with `a = 1` is `(6 · 1)/6 = 1`.
3. **Known answers.** sc, `a = 2`, `n = 5`: `⟨r²⟩ = 20`. bcc trace of `∑ vᵢ vᵢᵀ` with `a = 1`:
   `3 · 8/3 = 8 = z a²`. fcc, `a = 1`, `Γ = 12`, `t = 1/2` (so `n = 6`): `D = 2 = z w a²/6` with
   `w = 1`. Vacancy case on fcc with `f = 1/2`, `ν = 1`, zero entropies and enthalpies, `a = 1`:
   `Γ = 6`, `t = 1`, `n = 6`, `D = 1`, `ln D = 0`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-! ### 1. Non-vacuity -/

/-- All hypotheses of the Arrhenius-plot theorem hold together for arbitrary physical inputs. -/
example (L : CubicLattice) (a : ℝ) (ha : a ≠ 0) (n : ℕ) (hn : 0 < n) (f ν kB T Sf Hf Sm Hm : ℝ)
    (hf : 0 < f) (hν : 0 < ν) :
    let cv := Real.exp (Sf / kB) * Real.exp (-Hf / (kB * T))
    let w := ν * Real.exp (Sm / kB) * Real.exp (-Hm / (kB * T))
    let Γ := f * cv * L.coordination * w
    Real.log (einsteinDiffusivity (meanSqDisplacement (L.jumps a) n) (n / Γ)) =
      Real.log ((1 / 6) * f * a ^ 2 * L.coordination * ν * Real.exp ((Sf + Sm) / kB)) -
        ((Hf + Hm) / kB) * T⁻¹ := by
  intro cv w Γ
  have hz : (0 : ℝ) < L.coordination := by cases L <;> norm_num [CubicLattice.coordination]
  have hΓ : 0 < Γ := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  exact vacancyDiffusivity_log_affine L (by positivity)
    (by rw [mul_div_assoc', mul_div_cancel_left₀ _ hΓ.ne']) rfl rfl rfl hf hν ha

/-! ### 2. Hand computations from the definitions -/

example (a : ℝ) : secondMoment (scJumps a) 0 0 = 2 * a ^ 2 := by
  simp [secondMoment, scJumps, Fin.sum_univ_succ]
  ring

example (a : ℝ) : secondMoment (scJumps a) 0 1 = 0 := by
  simp [secondMoment, scJumps, Fin.sum_univ_succ]

example : meanSqDisplacement (scJumps 1) 1 = 1 := by
  rw [meanSqDisplacement, ← (Equiv.funUnique (Fin 1) (Fin 6)).symm.sum_comp]
  simp [scJumps, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
  norm_num

/-! ### 3. Known answers via the theorems -/

example : meanSqDisplacement (CubicLattice.sc.jumps 2) 5 = 20 := by
  rw [meanSqDisplacement_jumps]
  norm_num

example : meanDisplacement (CubicLattice.bcc.jumps 3) 4 = 0 :=
  meanDisplacement_jumps _ _ _

example : Matrix.trace (secondMoment (CubicLattice.bcc.jumps 1)) = 8 := by
  rw [secondMoment_jumps]
  simp [Matrix.trace, CubicLattice.coordination]
  norm_num

example : einsteinDiffusivity (meanSqDisplacement (CubicLattice.fcc.jumps 1) 6) (1 / 2) = 2 := by
  rw [einsteinDiffusivity_perNeighbour CubicLattice.fcc 1 (Γ := 12) (w := 1) (by norm_num)
    (by norm_num) (by norm_num [CubicLattice.coordination])]
  norm_num [CubicLattice.coordination]

example : einsteinDiffusivity (meanSqDisplacement (CubicLattice.fcc.jumps 1) 6) 1 = 1 := by
  rw [vacancyDiffusivity_arrhenius CubicLattice.fcc 1 (Γ := 6) (f := 1 / 2) (cv := 1) (w := 1)
    (ν := 1) (kB := 1) (T := 1) (Sf := 0) (Hf := 0) (Sm := 0) (Hm := 0) (by norm_num)
    (by norm_num) (by norm_num [CubicLattice.coordination]) (by simp) (by simp)]
  norm_num [CubicLattice.coordination]

example : Real.log (einsteinDiffusivity (meanSqDisplacement (CubicLattice.fcc.jumps 1) 6) 1) =
    0 := by
  rw [vacancyDiffusivity_log_affine CubicLattice.fcc (Γ := 6) (f := 1 / 2) (cv := 1) (w := 1)
    (ν := 1) (kB := 1) (T := 1) (Sf := 0) (Hf := 0) (Sm := 0) (Hm := 0) (by norm_num)
    (by norm_num) (by norm_num [CubicLattice.coordination]) (by simp) (by simp) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num [CubicLattice.coordination]

end Coelestis.DefectsDiffusion.Test
