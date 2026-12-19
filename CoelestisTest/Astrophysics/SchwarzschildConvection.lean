import Coelestis.Astrophysics.SchwarzschildConvection

/-!
# Tests for AC-28 · Schwarzschild criterion

Known answers for the gradients and `N²`, and a witness that all hypotheses of the
stable case hold together: an isothermal layer with linear profiles
`ρ = P = 1 − z`, `T = 1`, `Rs = g = 1`, `γ = 5/3`, at `z0 = 0`.
-/

open Filter Topology Coelestis.Astrophysics

-- Monatomic ideal gas: ∇_ad = 2/5.
example : nablaAd (5 / 3) = 2 / 5 := by
  norm_num [nablaAd]

-- Isothermal layer: ∇ = 0.
example : logTempGradient 1 0 1 (-1) = 0 := by
  norm_num [logTempGradient]

-- N² = g (P'/(γP) − ρ'/ρ) = −3/5 + 1 = 2/5, matching (g²ρ/P)(∇_ad − ∇) = 2/5.
example : bruntVaisalaSq 1 (5 / 3) 1 (-1) 1 (-1) = 2 / 5 := by
  norm_num [bruntVaisalaSq]

-- At its starting height the parcel has the ambient density.
example : parcelDensity (5 / 3) (fun z => 1 - z) (fun z => 2 - z) 0 0 = 2 := by
  norm_num [parcelDensity]

-- Witness: the hypotheses of the stable case are jointly satisfiable, and the
-- conclusion follows.
example : ∀ᶠ z in 𝓝[≠] (0 : ℝ),
    buoyancyAccel 1 (5 / 3) (fun z => 1 - z) (fun z => 1 - z) 0 z * (z - 0) < 0 :=
  convective_stable_restoring (g := 1) (γ := 5 / 3) (Rs := 1)
    (P := fun z => 1 - z) (ρ := fun z => 1 - z) (T := fun _ => 1)
    (z0 := 0) (P' := -1) (ρ' := -1) (T' := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro z; norm_num)
    ((hasDerivAt_id (0 : ℝ)).const_sub 1) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
    (hasDerivAt_const 0 1)
    (by norm_num)
    (by norm_num [logTempGradient, nablaAd])
