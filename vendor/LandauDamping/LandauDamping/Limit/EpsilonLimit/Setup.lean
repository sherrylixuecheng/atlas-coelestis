import LandauDamping.Limit.EpsilonLimit.Moments

/-!
# P15 Layer E — bundled epsilon-limit data

The stability hypotheses are shared by every construction in the epsilon-limit layer.  This
bundle records them once; it adds no analytic assumption and merely shortens downstream theorem
statements.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MultiIndex PeriodicBox
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- The complete collection of already-landed hypotheses used to construct the epsilon limit. -/
structure EpsilonLimitSetup (P : LDParameters d) where
  q0 : ℝ
  T : ℝ
  M : ℝ
  C_W : ℝ
  gamma : ℝ
  CRem : ℝ
  N : ℕ
  W : LatticeVec d → ℂ
  S : ∀ eps : ℝ, RegProfileSolution P eps W
  C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps)
  L : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
    RegDiffLicense P W q0 T (S eps) (S eps')
  hf0 : ∀ eps eps' : ℝ, (S eps).f0 = (S eps').f0
  henergy : ∀ eps eps' : ℝ, 0 < eps → 0 < eps' →
    RegEnergyInput P W q0 T (S eps) (S eps')
  hT0 : 0 ≤ T
  hconst : regRemConst d P q0 M C_W gamma N ≤ CRem
  hdata : Tendsto
    (fun p : ℝ × ℝ => xlowNorm P q0
      (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
    (𝓝[positiveScalePairs] (0, 0)) (𝓝 0)

/-- The canonical carrier-valued limit curve attached to bundled epsilon-limit data. -/
noncomputable def EpsilonLimitSetup.limitCurve {P : LDParameters d} (D : EpsilonLimitSetup P) :
    Set.Icc (0 : ℝ) D.T → XlowLp P :=
  limitXlowPoint P D.S D.C D.L D.hf0 D.henergy D.hT0 D.hconst D.hdata

/-- The regularized carrier curves converge to the bundled canonical limit, uniformly in time. -/
theorem EpsilonLimitSetup.tendstoUniformly_limitCurve {P : LDParameters d}
    (D : EpsilonLimitSetup P) :
    TendstoUniformly
      (fun eps (t : Set.Icc (0 : ℝ) D.T) => regXlowPoint P D.S D.C t t.property eps)
      D.limitCurve (𝓝[Set.Ioi 0] 0) :=
  regXlowCurve_tendstoUniformly P D.S D.C D.L D.hf0 D.henergy D.hT0 D.hconst D.hdata

end

end Limit

end LandauDamping
