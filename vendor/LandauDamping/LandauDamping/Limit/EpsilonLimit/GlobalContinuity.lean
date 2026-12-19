import LandauDamping.Limit.EpsilonLimit.GlobalMomentData
import LandauDamping.Limit.EpsilonLimit.HkmClass.ContinuityEquation

/-!
# R10 item 11 — the continuity equation at the global carrier

`Limit.EpsilonLimitEquationSetup.hasDerivAt_bareTrace_limitMomentRep` is `lem:P15-continuity` at
a fixed horizon: it produces the time derivative of the density trace `ρ̂(s,k) = â₀(s,k,sk)`
together with its value `+i∑_j k_j â_{e_j}(t,k,tk)`, at every *interior* time of that horizon.

Every positive time is interior to the horizon `⌈t⌉ + 1`, and on a neighbourhood of it the
global zeroth coefficient is that horizon's own representative
(`Limit.GlobalEquationFamily.globalCoeff_eq_horizon`), so the derivative transfers with no
horizon binder.

## What is and is not proved at `t = 0`

The fixed-horizon statement excludes both endpoints of `[0,T]`; the global family removes the
right one entirely. No horizon has `0` in its interior, and the `ε` limit carries no data at
negative times. `GlobalTraceEndpoint.lean` later proves the required right derivative at zero;
this module retains the interior two-sided statement.

## Interval and regime

Every `t > 0`; every lattice mode; the moment budget `d < 2q` and `1 + q ≤ ⌊m⌋`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-- **`eq:P15-continuity`'s right-hand side at the global carrier** — the named time derivative
of the density trace, `+i ∑_j k_j (v_j f)^(t, k, tk)`.

The sign is `+i` because the stored moments satisfy the `+i` velocity-frequency naming identity;
see `Limit/EpsilonLimit/HkmClass/ContinuityEquation.lean` and
`MATH-R10-continuity-sign-convention`. -/
def globalDtTrace (H : GlobalEquationFamily P) (t : ℝ) (k : LatticeVec d) : ℂ :=
  Complex.I * ∑ j : Fin d, ((k j : ℤ) : ℂ)
    * bareTrace (H.globalMomentRep (Pi.single j (1 : ℕ)) t) t k

/-- **R10 item 11 — `lem:P15-continuity` at the global carrier.**

    d/ds [ ρ̂(s,k) ] |_{s=t}  =  i · Σ_j k_j · (v_j f)^(t, k, tk) ,

at **every** positive time and every lattice mode — no horizon binder.

Interval and regime: `t > 0`; every lattice mode; `d < 2q`, `1 + q ≤ ⌊m⌋`.

Faithfulness: exact on positive time; the forward endpoint at `t = 0` is a separately reviewable
obligation and is not asserted. -/
theorem hasDerivAt_globalTrace (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq1 : 1 + q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 < t) (k : LatticeVec d) :
    HasDerivAt (fun s : ℝ => bareTrace (H.globalCoeff s) s k) (H.globalDtTrace t k) t := by
  set n : ℕ := Nat.ceil t + 1 with hn
  have htn : t ∈ Set.Ioo (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T :=
    H.mem_Ioo_horizonCeil ht
  have hbase := (H.horizon n).hasDerivAt_bareTrace_limitMomentRep hq hq1 htn k
  have hval : (Complex.I * ∑ j : Fin d, ((k j : ℤ) : ℂ)
      * bareTrace ((H.horizon n).toEpsilonLimitSetup.limitMomentRep
          (Pi.single j (1 : ℕ)) t) t k) = H.globalDtTrace t k := by
    rw [globalDtTrace]
    refine congrArg (fun z : ℂ => Complex.I * z) (Finset.sum_congr rfl ?_)
    intro j _
    rw [H.globalMomentRep_eq_horizon (Pi.single j (1 : ℕ)) ht.le n]
  rw [hval] at hbase
  refine hbase.congr_of_eventuallyEq ?_
  have hopen : IsOpen (Set.Ioo (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T) := isOpen_Ioo
  filter_upwards [hopen.mem_nhds htn] with s hs
  rw [H.globalCoeff_eq_horizon hs.1.le n]

/-- **`eq:P15-continuity` in `deriv` form**, the shape `ScatteringData.continuity_equation`
re-exports. -/
theorem deriv_globalTrace (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq1 : 1 + q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 < t) (k : LatticeVec d) :
    deriv (fun s : ℝ => bareTrace (H.globalCoeff s) s k) t
      = Complex.I * ∑ j : Fin d, ((k j : ℤ) : ℂ)
          * bareTrace (H.globalMomentRep (Pi.single j (1 : ℕ)) t) t k :=
  (H.hasDerivAt_globalTrace hq hq1 ht k).deriv

end GlobalEquationFamily

end

end Limit

end LandauDamping
