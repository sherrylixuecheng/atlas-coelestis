import Coelestis.SolidState.SuttonChen
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for SS-27 · Fixed-shell Sutton–Chen equilibrium

An equal-radius shell reduces to the neighbor count times one contribution. A shell of four
unit radii with `ε = a = 1`, `c = 4`, `n = 4` and `m = 2` satisfies all hypotheses.
It has coefficients `A = 2` and `B = 8`, and equilibrium dilation `1` with energy `-6`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.Test

/-- The sum for an equal-radius shell is one neighbor contribution times the shell size. -/
example {ι : Type*} [Fintype ι] (r a p s : ℝ) :
    suttonChenShellSum (fun _ : ι => r) a p s =
      (Fintype.card ι : ℝ) * (a / (s * r)) ^ p := by
  simp only [suttonChenShellSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private def unitShell : Fin 4 → ℝ := fun _ => 1

private theorem unitShell_sum (p : ℝ) : suttonChenShellSum unitShell 1 p 1 = 4 := by
  norm_num [suttonChenShellSum, unitShell, Real.one_rpow, Finset.sum_const,
    Fintype.card_fin, nsmul_eq_mul]

/-- Known per-site energy at the undilated shell. -/
example : suttonChenEnergy unitShell 1 1 4 4 2 1 = -6 := by
  norm_num [suttonChenEnergy, unitShell_sum]

/-- All positivity and exponent hypotheses are witnessed, and dilation one is the strict minimum. -/
private theorem unitShell_strict_min (s : ℝ) (hs : 0 < s) (hne : s ≠ 1) :
    suttonChenEnergy unitShell 1 1 4 4 2 1 < suttonChenEnergy unitShell 1 1 4 4 2 s := by
  obtain ⟨s₀, hs₀, hRoot, hMin⟩ :=
    (suttonChen_equilibrium_dilation (r := unitShell) (ε := 1) (a := 1) (c := 4)
      (n := 4) (m := 2) (fun _ => by norm_num [unitShell]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).exists
  have hPower : s₀ ^ (3 : ℝ) = 1 := by
    norm_num [suttonChenPairCoeff, suttonChenEmbeddingCoeff, unitShell_sum] at hRoot ⊢
    exact hRoot
  have hUnit : s₀ = 1 := by
    apply (Real.rpow_left_inj hs₀.le zero_le_one (by norm_num : (3 : ℝ) ≠ 0)).mp
    simpa only [Real.one_rpow] using hPower
  subst s₀
  exact hMin s hs hne

/-- At the concrete dilation `s = 2` the energy exceeds the equilibrium value `-6`. -/
example : (-6 : ℝ) < suttonChenEnergy unitShell 1 1 4 4 2 2 := by
  have h := unitShell_strict_min 2 (by norm_num) (by norm_num)
  rwa [show suttonChenEnergy unitShell 1 1 4 4 2 1 = -6 by
    norm_num [suttonChenEnergy, unitShell_sum]] at h

end Coelestis.SolidState.Test
