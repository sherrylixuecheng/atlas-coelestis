import LandauDamping.Limit.EpsilonLimit.GlobalInstance
import LandauDamping.Limit.EpsilonLimit.UniquenessTransfer
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Equation
import LandauDamping.Limit.EpsilonLimit.MeanZero

/-!
# R10 item 15 — one global classical solution

`Limit.EpsilonLimitEquationSetup.classicalSolution` reads exactly two things: the equilibrium's
zeroth moment and the canonical continuous representative `limitCoeffRep t`.  Both are
horizon-independent at a `Limit.GlobalEquationFamily`
(`Limit.GlobalEquationFamily.limitCoeffRep_eq_horizon`), so reading the reconstruction at the
horizon `⌈t⌉ + 1` defines **one** function on all of `[0,∞) × 𝕋^d × ℝ^d` which restricts to every
horizon's reconstruction.

That is what closes the horizon half of `MATH-R10-single-horizon`: the initial trace holds at
`t = 0` and the everywhere physical Vlasov equation holds at **every** `t > 0`, of one and the
same `F`, rather than on a single `Set.Ioo 0 T`.

## Interval and regime

`t ≥ 0` throughout; the Vlasov equation at every `t > 0` (no horizon), at every point of
`𝕋^d × ℝ^d`; the moment budget is `d < 2q` and `q ≤ ⌊m⌋`, which the public regime `m > d+4`
supplies.

## Main declarations

* `Limit.EpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit_on`
* `Limit.GlobalEquationFamily.globalClassicalSolution` — the one function on `[0,∞) × 𝕋^d × ℝ^d`.
* `Limit.GlobalEquationFamily.globalClassicalSolution_zero` — the initial trace.
* `Limit.GlobalEquationFamily.globalClassicalSolution_vlasov` — the PDE at every `t > 0`.
* `Limit.GlobalEquationFamily.globalClassicalSolution_eq_of_ae_eq` — coefficient-level a.e.
  agreement is equality of the two physical solutions, on the whole forward half-line.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open PeriodicSynthesis Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## The initial datum, pinned on a window only -/

/-- **`Limit.EpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit` with the pinning asked on a
punctured scale window only.**

The landed form asks the regularized initial pinning at *every* positive scale; the limit is
taken along `𝓝[>] 0`, so pinning on `(0, εmax]` is already more than enough.  This is the form a
padded family satisfies — padding changes the initial datum outside the window and nothing on
this filter sees it.

Faithfulness: exact (hypothesis weakening of a landed helper; no source label). -/
theorem EpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit_on {P : LDParameters d}
    (D : EpsilonLimitSetup P) {epsMax : ℝ} (hepsMax : 0 < epsMax)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) {c : ℂ}
    (hinit : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax, (D.S eps).a 0 0 k eta = c) :
    D.limitCoeffRep 0 k eta = c := by
  refine tendsto_nhds_unique
    (D.regZeroMoment_tendsto_limitCoeffRep ⟨le_rfl, D.hT0⟩ k eta) ?_
  refine Tendsto.congr' ?_ (tendsto_const_nhds (x := c)
    (f := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hepsMax)] with eps heps hle
  exact (hinit eps ⟨heps, hle.le⟩).symm

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-! ## The zeroth-moment profile equation, at one global representative -/

/-- **`eq:unreg-profile` at the zeroth velocity moment, at *one* global representative and every
positive time.**

`Limit.EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep` is the literal pointwise form of the
limiting profile equation on the *open* horizon of a single bundle.  Every positive time is
interior to the horizon `⌈t⌉ + 1`, and on a neighbourhood of it
`Limit.GlobalEquationFamily.globalCoeff` **is** that horizon's representative, so the equation
transfers with no horizon binder and — this is the point — at one and the same function of `t`.

`Limit.GlobalFiniteMomentGevreyLimit.hasDerivAt_limitCoeffRep_horizonCeil` states the same
conclusion at the representative *belonging to the chosen horizon*, and the missing step was
cross-horizon agreement of those representatives
(`MATH-P15E-global-pointwise-representative`).  At this carrier that agreement is a theorem
(`Limit.GlobalEquationFamily.limitMomentRep_eq_horizon`), so the representative is global.

Interval and regime: every `t > 0` — no horizon — every lattice mode and every velocity
frequency; `d < 2q` and `q ≤ ⌊m⌋`.

Faithfulness: exact on positive time; `t = 0` is not asserted, the `ε` limit carrying no data at
negative times. -/
theorem hasDerivAt_globalCoeff (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 < t) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ => H.globalCoeff s k eta)
      (-(shearDot t (bareFieldCoeff H.kernel (H.globalCoeff t) t)
            (gradVCoeff H.equilibrium 0)) k eta
        - unregQuad H.kernel t (fun _ => H.globalCoeff t) 0 k eta) t := by
  set n : ℕ := Nat.ceil t + 1 with hn
  have htn : t ∈ Set.Ioo (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T :=
    H.mem_Ioo_horizonCeil ht
  have hrep : (H.horizon n).toEpsilonLimitSetup.limitCoeffRep t = H.globalCoeff t :=
    (H.globalCoeff_eq_limitCoeffRep hq hq0 n ht.le ⟨ht.le, htn.2.le⟩).symm
  have hbase := (H.horizon n).hasDerivAt_limitCoeffRep htn k eta
  rw [H.kernel_eq n, H.equilibrium_eq n, hrep] at hbase
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds htn] with s hs
  exact congrFun (congrFun
    (H.globalCoeff_eq_limitCoeffRep hq hq0 n hs.1.le ⟨hs.1.le, hs.2.le⟩) k) eta

/-! ## The global reconstruction -/

/-- **R10 item 15 — the global classical solution.**

The reconstruction of the horizon `⌈t⌉ + 1`.  By `globalClassicalSolution_eq_horizon` this is the
reconstruction of *every* horizon that reaches the time, so the choice is immaterial and the
object is one function of `(t, x, v)`.

Faithfulness: exact at the repository's already disclosed coefficient-datum and parameter
narrowing (`thm:MV`). -/
def globalClassicalSolution (H : GlobalEquationFamily P) (t : ℝ) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (H.horizon (Nat.ceil t + 1)).classicalSolution t x v

/-- **The global classical solution restricts to every horizon's reconstruction.** -/
theorem globalClassicalSolution_eq_horizon (H : GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (htn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    H.globalClassicalSolution t x v = (H.horizon n).classicalSolution t x v :=
  EpsilonLimitEquationSetup.classicalSolution_eq_of_limitCoeffRep_eq _ _
    (H.hf0 (Nat.ceil t + 1) n)
    (H.limitCoeffRep_eq_horizon hq hq0 (Nat.ceil t + 1) n ht (H.mem_Icc_horizonCeil ht) htn) x v

/-- On the interior of a horizon the global solution agrees with that horizon's reconstruction in
a whole neighbourhood — the horizon condition `t ∈ (0,T)` is an open condition on the first
coordinate, and the identification above holds throughout it. -/
theorem globalClassicalSolution_eventuallyEq (H : GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        H.globalClassicalSolution p.1 p.2.1 p.2.2)
      =ᶠ[𝓝 (t, x, v)]
        fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          (H.horizon n).classicalSolution p.1 p.2.1 p.2.2 := by
  have hopen : IsOpen {p : ℝ × X d × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ Set.Ioo (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T} :=
    isOpen_Ioo.preimage continuous_fst
  have hmem : (t, x, v) ∈ {p : ℝ × X d × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ Set.Ioo (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T} := ht
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact H.globalClassicalSolution_eq_horizon hq hq0 n hp.1.le
    ⟨hp.1.le, hp.2.le⟩ p.2.1 p.2.2

/-! ## The initial trace -/

/-- **R10 item 15, the initial-trace clause — `F(0,x,v) = f⁰(v) + h_in(x,v)`.**

Verbatim `Limit.classicalSolution_zero_of_regInit` at the global solution, with the regularized
initial pinning asked on the scale window only.

Interval and regime: `t = 0`; every point of `𝕋^d × ℝ^d`.

Faithfulness: exact (the initial-datum clause of `thm:MV`, at the coefficient data's own
physical representatives). -/
theorem globalClassicalSolution_zero (H : GlobalEquationFamily P) {epsMax : ℝ}
    (hepsMax : 0 < epsMax) {b_in : MixedCoeffField d d}
    (hinit : ∀ eps ∈ Set.Ioc (0 : ℝ) epsMax,
      ((H.horizon 1).toEpsilonLimitSetup.S eps).a 0 0 = b_in)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    H.globalClassicalSolution 0 x v
      = (fourierModeNormalization d : ℂ)⁻¹
          * profileReconstruction (H.equilibrium 0) (0 : X d) v
        + (fourierModeNormalization d : ℂ)⁻¹ * profileReconstruction b_in x v := by
  have hceil : Nat.ceil (0 : ℝ) + 1 = 1 := by simp
  have hrep : (H.horizon 1).toEpsilonLimitSetup.limitCoeffRep 0 = b_in := by
    funext k eta
    refine (H.horizon 1).toEpsilonLimitSetup.limitCoeffRep_zero_eq_of_regInit_on
      hepsMax k eta ?_
    intro eps heps
    rw [hinit eps heps]
  have hshift : (x - (0 : ℝ) • euclideanToX v) = x := by simp
  have hf0 : (H.horizon 1).toEpsilonLimitSetup.f0 = H.equilibrium := H.equilibrium_eq 1
  rw [globalClassicalSolution, hceil, EpsilonLimitEquationSetup.classicalSolution, hshift,
    hrep, hf0]
  ring

/-! ## The physical Vlasov equation, at every positive time -/

/-- **R10 item 15, the PDE clause — the everywhere physical Vlasov equation at every `t > 0`.**

`Limit.EpsilonLimitEquationSetup.vlasov_everywhere` holds on the *open* horizon of each bundle;
every positive time is interior to the horizon `⌈t⌉ + 1`, and the global solution agrees with
that horizon's reconstruction on a whole neighbourhood, so the derivative and the equation
transfer without a horizon binder.

Interval and regime: every `t > 0` — no horizon — and every point of `𝕋^d × ℝ^d`.

Faithfulness: exact (the PDE clause of `thm:MV`); it is the horizon half of
`MATH-R10-single-horizon`. -/
theorem globalClassicalSolution_vlasov (H : GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 < t) (x : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃ L : (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ,
      HasFDerivAt (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          H.globalClassicalSolution p.1 p.2.1 p.2.2) L (t, x, v)
        ∧ L ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))
          + ∑ j : Fin d,
              physicalField H.kernel (H.globalCoeff t) t x j
                * L ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ)) = 0 := by
  set n : ℕ := Nat.ceil t + 1 with hn
  have htn : t ∈ Set.Ioo (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T :=
    H.mem_Ioo_horizonCeil ht
  have hLh := (H.horizon n).hasFDerivAt_classicalSolution (p := (t, x, v)) htn
  refine ⟨(H.horizon n).classicalSolutionFDeriv (t, x, v), ?_, ?_⟩
  · exact hLh.congr_of_eventuallyEq
      (H.globalClassicalSolution_eventuallyEq hq hq0 n htn x v)
  · have hvl := (H.horizon n).vlasov_everywhere htn x v hLh
    have hW : (H.horizon n).toEpsilonLimitSetup.W = H.kernel := H.kernel_eq n
    have hrep : (H.horizon n).toEpsilonLimitSetup.limitCoeffRep t = H.globalCoeff t :=
      (H.globalCoeff_eq_limitCoeffRep hq hq0 n ht.le ⟨ht.le, htn.2.le⟩).symm
    rw [hW, hrep] at hvl
    exact hvl

/-! ## Coefficient-level a.e. agreement is equality of the physical solutions -/

/-- **The global analogue of `Limit.EpsilonLimitEquationSetup.classicalSolution_eq_of_ae_eq`.**

Two global carriers over the *same* equilibrium whose zeroth coefficient fields agree
`coeffMeasure`-a.e. at every `t ≥ 0` have the **same classical solution**, at every `t ≥ 0` and
every `(x,v)` — on the whole forward half-line, with no horizon binder.

This is what turns coefficient-level uniqueness into `thm:MV`'s "there exists a **unique** function
`F`". Without it a uniqueness clause says only that two coefficient *representatives* agree a.e.,
which is a statement about an intermediate object and not about the physical solution the theorem
is about; the fixed-horizon headline `Limit.thm_MV_public` has carried the horizon version of this
step since R9, and this is the same step at the global carrier.

No analysis is added. Every positive time is inside horizon `⌈t⌉ + 1` of both families; there the
global coefficient *is* that horizon's `limitCoeffRep` (`globalCoeff_eq_limitCoeffRep`) and the
global solution *is* that horizon's reconstruction (definitionally), so the landed horizon transfer
applies verbatim and the a.e.-to-everywhere upgrade is R9's
`EpsilonLimitSetup.limitCoeffRep_eq_of_ae_eq`.

Interval and regime: every `t ≥ 0`; every point of `𝕋^d × ℝ^d`.

Faithfulness: exact (helper; the physical-uniqueness half of `thm:MV`'s uniqueness clause, given
the coefficient-level hypothesis). -/
theorem globalClassicalSolution_eq_of_ae_eq (H H' : GlobalEquationFamily P) {q : ℕ}
    (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m)
    (hf0 : H.equilibrium = H'.equilibrium)
    (hae : ∀ t : ℝ, 0 ≤ t →
      mixedCoeffUncurry (H.globalCoeff t)
        =ᵐ[coeffMeasure d d] mixedCoeffUncurry (H'.globalCoeff t))
    {t : ℝ} (ht : 0 ≤ t) (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    H.globalClassicalSolution t x v = H'.globalClassicalSolution t x v := by
  have htn : t ∈ Set.Icc (0 : ℝ) (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.T :=
    H.mem_Icc_horizonCeil ht
  have htn' : t ∈ Set.Icc (0 : ℝ) (H'.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.T :=
    H'.mem_Icc_horizonCeil ht
  have hf0n : (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.f0
      = (H'.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.f0 := by
    rw [H.equilibrium_eq (Nat.ceil t + 1), H'.equilibrium_eq (Nat.ceil t + 1), hf0]
  have haen : mixedCoeffUncurry
        ((H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep t)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry
        ((H'.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitCoeffRep t) := by
    rw [← H.globalCoeff_eq_limitCoeffRep hq hq0 (Nat.ceil t + 1) ht htn,
      ← H'.globalCoeff_eq_limitCoeffRep hq hq0 (Nat.ceil t + 1) ht htn']
    exact hae t ht
  exact EpsilonLimitEquationSetup.classicalSolution_eq_of_ae_eq
    (H.horizon (Nat.ceil t + 1)) (H'.horizon (Nat.ceil t + 1)) htn htn' hf0n haen x v

end GlobalEquationFamily

end

end Limit

end LandauDamping
