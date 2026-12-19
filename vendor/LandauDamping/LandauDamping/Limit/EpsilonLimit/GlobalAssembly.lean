import LandauDamping.Limit.EpsilonLimit.GlobalMoments
import LandauDamping.Limit.EpsilonLimit.LocalScaleInstance

/-!
# R10 items 4, 6–8 — one global coefficient carrier from a coherent horizon family

`Limit.GlobalEpsilonLimitSetup` (`Limit/EpsilonLimit/Main.lean`) stores cross-horizon
compatibility **as an assumption**, and only in the `L²` carrier `XlowLp P`: that gives
almost-everywhere agreement of the horizons' coefficient classes and says nothing about their
*pointwise* representatives.  `MATH-P15E-global-pointwise-representative` is exactly that gap, and
it is what stops the horizon family from carrying one global solution.

`Limit.GlobalEquationFamily` closes it by recording the one thing the construction actually
supplies and the landed bundle throws away: **every horizon is the `ε → 0` limit of one and the
same regularized scale family.**  Cross-horizon agreement is then not an axiom and not an
almost-everywhere statement — `Limit.EpsilonLimitSetup.limitMomentRep` is `limUnder` of that net,
so two horizons' representatives are *equal*, at every velocity-moment index, every time and
every frequency, with no budget and no horizon hypothesis
(`Limit.GlobalEquationFamily.limitMomentRep_eq_horizon`).

## Deviation from the R10 blueprint, and why

The blueprint's item 4 asks for a carrier of *independently constructed* horizons whose overlap is
supplied by `Limit.EpsilonLimitEquationSetup.limitCoeff_eq_on_overlap`.  That theorem lives in
`Limit/EpsilonLimit/HkmClass/HorizonOverlap.lean`, which imports the known-broken orphan
`HkmClass/MomentWeakNaming.lean` and is unreachable from `LandauDamping/All.lean`; it is therefore
not available.  The route taken here needs no uniqueness theorem at all, because
`Limit.exists_localScaleEpsilonLimitSetup_of_classes` returns every horizon from one scale family
— and it delivers a **stronger** conclusion than the blueprint asked for: equality of the
pointwise zeroth representatives *and* of every retained canonical moment, in place of pointwise
equality at order `0` plus almost-everywhere equality above it.

## Interval and regime

Horizons are indexed by `ℕ`, the `n`-th reaching time `n`; the global objects are supported on
`[0, ∞)` and vanish at negative times.  The retained velocity-moment range is `|α| ≤ ⌊m⌋`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-! ## The carrier -/

/-- **R10 item 4 — a coherent family of finite-horizon epsilon-limit bundles.**

`horizon n` reaches time `n`; all horizons share the interaction multiplier, the equilibrium, the
Sobolev order, the potential constant, the decay exponent, the integer commutator order, and —
this is the field that does the work — one regularized scale family.

The last two fields record what the construction pins on the window: order-`0` conjugate symmetry
and the low-order initial datum.  Both are stated at every positive scale, which the padded
family of `Limit/EpsilonLimit/LocalScaleSetup.lean` satisfies.

Faithfulness: exact helper (no source label). -/
structure GlobalEquationFamily (P : LDParameters d) where
  /-- The horizon-indexed bundles. -/
  horizon : ℕ → EpsilonLimitEquationSetup P
  /-- The `n`-th horizon reaches time `n`. -/
  cover : ∀ n : ℕ, (n : ℝ) ≤ (horizon n).toEpsilonLimitSetup.T
  /-- One interaction multiplier. -/
  hW : ∀ m n : ℕ,
    (horizon m).toEpsilonLimitSetup.W = (horizon n).toEpsilonLimitSetup.W
  /-- One low Sobolev order. -/
  hq0 : ∀ m n : ℕ,
    (horizon m).toEpsilonLimitSetup.q0 = (horizon n).toEpsilonLimitSetup.q0
  /-- One potential constant. -/
  hC_W : ∀ m n : ℕ,
    (horizon m).toEpsilonLimitSetup.C_W = (horizon n).toEpsilonLimitSetup.C_W
  /-- One potential decay exponent. -/
  hgamma : ∀ m n : ℕ,
    (horizon m).toEpsilonLimitSetup.gamma = (horizon n).toEpsilonLimitSetup.gamma
  /-- One integer commutator order. -/
  hN : ∀ m n : ℕ,
    (horizon m).toEpsilonLimitSetup.N = (horizon n).toEpsilonLimitSetup.N
  /-- One class constant. -/
  hM : ∀ m n : ℕ,
    (horizon m).toEpsilonLimitSetup.M = (horizon n).toEpsilonLimitSetup.M
  /-- One regularized scale family: the coefficient families agree at every scale, time and
  velocity-moment index.  This is what makes cross-horizon agreement of the limiting
  representatives a theorem. -/
  hS : ∀ (m n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
    ((horizon m).toEpsilonLimitSetup.S eps).a t alpha =
      ((horizon n).toEpsilonLimitSetup.S eps).a t alpha
  /-- One equilibrium. -/
  hf0 : ∀ m n : ℕ,
    (horizon m).toEpsilonLimitSetup.f0 = (horizon n).toEpsilonLimitSetup.f0
  /-- Order-`0` conjugate symmetry at every positive scale. -/
  hconj : ∀ (n : ℕ) (eps : ℝ), 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)),
      ((horizon n).toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
        conj (((horizon n).toEpsilonLimitSetup.S eps).a t 0 k eta)

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-! ## Covering -/

/-- Every time is **strictly** below the horizon `⌈t⌉ + 1`. -/
theorem lt_horizonCeil (H : GlobalEquationFamily P) (t : ℝ) :
    t < (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.T := by
  have h1 : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
  have h2 : ((Nat.ceil t + 1 : ℕ) : ℝ) ≤ (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.T :=
    H.cover (Nat.ceil t + 1)
  have h3 : ((Nat.ceil t + 1 : ℕ) : ℝ) = (Nat.ceil t : ℝ) + 1 := by push_cast; ring
  rw [h3] at h2
  linarith

/-- Every nonnegative time lies in the closed horizon `⌈t⌉ + 1`. -/
theorem mem_Icc_horizonCeil (H : GlobalEquationFamily P) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Set.Icc (0 : ℝ) (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.T :=
  ⟨ht, (H.lt_horizonCeil t).le⟩

/-- Every positive time is interior to the horizon `⌈t⌉ + 1`. -/
theorem mem_Ioo_horizonCeil (H : GlobalEquationFamily P) {t : ℝ} (ht : 0 < t) :
    t ∈ Set.Ioo (0 : ℝ) (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.T :=
  ⟨ht, H.lt_horizonCeil t⟩

/-! ## The shared data, named -/

/-- The interaction multiplier shared by every horizon. -/
def kernel (H : GlobalEquationFamily P) : LatticeVec d → ℂ :=
  (H.horizon 0).toEpsilonLimitSetup.W

theorem kernel_eq (H : GlobalEquationFamily P) (n : ℕ) :
    (H.horizon n).toEpsilonLimitSetup.W = H.kernel := H.hW n 0

/-- The equilibrium shared by every horizon. -/
def equilibrium (H : GlobalEquationFamily P) : (Fin d → ℕ) → MixedCoeffField d d :=
  (H.horizon 0).toEpsilonLimitSetup.f0

theorem equilibrium_eq (H : GlobalEquationFamily P) (n : ℕ) :
    (H.horizon n).toEpsilonLimitSetup.f0 = H.equilibrium := H.hf0 n 0

/-- The potential constant shared by every horizon. -/
def potentialConst (H : GlobalEquationFamily P) : ℝ :=
  (H.horizon 0).toEpsilonLimitSetup.C_W

theorem potentialConst_eq (H : GlobalEquationFamily P) (n : ℕ) :
    (H.horizon n).toEpsilonLimitSetup.C_W = H.potentialConst := H.hC_W n 0

/-- The class constant shared by every horizon. -/
def classConst (H : GlobalEquationFamily P) : ℝ :=
  (H.horizon 0).toEpsilonLimitSetup.M

theorem classConst_eq (H : GlobalEquationFamily P) (n : ℕ) :
    (H.horizon n).toEpsilonLimitSetup.M = H.classConst := H.hM n 0

/-! ## R10 item 6 — the overlap theorems -/

/-- **R10 item 6, pointwise half — the limiting representatives do not depend on the horizon.**

`Limit.EpsilonLimitSetup.limitMomentRep` is the pointwise limit of the regularized coefficients
along the positive-scale filter, so two horizons built from one scale family produce literally the
same function.  No budget, no horizon membership and no velocity-moment restriction is needed.

Interval and regime: every real time, every velocity-moment index, every frequency.

Faithfulness: exact helper (strictly stronger than the blueprint's almost-everywhere form). -/
theorem limitMomentRep_eq_horizon (H : GlobalEquationFamily P) (m n : ℕ)
    (alpha : Fin d → ℕ) (t : ℝ) :
    (H.horizon m).toEpsilonLimitSetup.limitMomentRep alpha t =
      (H.horizon n).toEpsilonLimitSetup.limitMomentRep alpha t :=
  EpsilonLimitSetup.limitMomentRep_eq_of_same_regFamily _ _
    (fun eps _ => funext fun s => funext fun beta => H.hS m n eps s beta) alpha t

/-- The horizons' carrier curves agree wherever both are defined. -/
theorem limitCurve_eq_horizon (H : GlobalEquationFamily P) (m n : ℕ) {t : ℝ}
    (hm : t ∈ Set.Icc (0 : ℝ) (H.horizon m).toEpsilonLimitSetup.T)
    (hn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T) :
    (H.horizon m).toEpsilonLimitSetup.limitCurve ⟨t, hm⟩ =
      (H.horizon n).toEpsilonLimitSetup.limitCurve ⟨t, hn⟩ :=
  limitCurve_eq_of_common_regFamily
    (S := (H.horizon m).toEpsilonLimitSetup.S) (H.horizon m) (H.horizon n) (H.hq0 m n)
    (fun _ _ _ => rfl) (fun eps s beta => H.hS n m eps s beta) hm hn

/-- **R10 item 6, canonical half — the canonical retained moments do not depend on the
horizon**, wherever both horizons reach the time.

The blueprint asks only for almost-everywhere equality here; the common scale family gives
equality of the chosen representatives.

Interval and regime: `t` in both horizons; every velocity-moment index.

Faithfulness: exact helper (strictly stronger than the blueprint's almost-everywhere form). -/
theorem limitMoment_eq_horizon (H : GlobalEquationFamily P) (m n : ℕ) {t : ℝ}
    (hm : t ∈ Set.Icc (0 : ℝ) (H.horizon m).toEpsilonLimitSetup.T)
    (hn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T)
    (alpha : Fin d → ℕ) :
    (H.horizon m).toEpsilonLimitSetup.limitMoment ⟨t, hm⟩ alpha =
      (H.horizon n).toEpsilonLimitSetup.limitMoment ⟨t, hn⟩ alpha := by
  by_cases halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)
  · rw [EpsilonLimitSetup.limitMoment_of_mem _ _ halpha,
      EpsilonLimitSetup.limitMoment_of_mem _ _ halpha,
      H.limitCurve_eq_horizon m n hm hn, H.hq0 m n]
  · rw [EpsilonLimitSetup.limitMoment, EpsilonLimitSetup.limitMoment,
      dif_neg halpha, dif_neg halpha]

/-- The real-time totalizations agree on the common horizon. -/
theorem limitMomentReal_eq_horizon (H : GlobalEquationFamily P) (m n : ℕ) {t : ℝ}
    (hm : t ∈ Set.Icc (0 : ℝ) (H.horizon m).toEpsilonLimitSetup.T)
    (hn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T)
    (alpha : Fin d → ℕ) :
    (H.horizon m).toEpsilonLimitSetup.limitMomentReal t alpha =
      (H.horizon n).toEpsilonLimitSetup.limitMomentReal t alpha := by
  rw [EpsilonLimitSetup.limitMomentReal_of_mem _ hm,
    EpsilonLimitSetup.limitMomentReal_of_mem _ hn]
  exact H.limitMoment_eq_horizon m n hm hn alpha

/-! ## R10 item 7 — the global pointwise moment family and its zeroth coefficient -/

/-- **The global pointwise velocity-moment representative.**

At a nonnegative time it is the limiting representative of the horizon `⌈t⌉ + 1`; at a negative
time it is zero, since the `ε` limit carries no data there.  By
`Limit.GlobalEquationFamily.limitMomentRep_eq_horizon` the choice of horizon is immaterial.

Faithfulness: exact helper; every mathematical claim below retains `0 ≤ t`. -/
def globalMomentRep (H : GlobalEquationFamily P) (alpha : Fin d → ℕ) (t : ℝ) :
    MixedCoeffField d d :=
  if 0 ≤ t then (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitMomentRep alpha t
  else fun _ _ => 0

/-- **The global pointwise moment is that of *every* horizon.** -/
theorem globalMomentRep_eq_horizon (H : GlobalEquationFamily P) (alpha : Fin d → ℕ)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    H.globalMomentRep alpha t =
      (H.horizon n).toEpsilonLimitSetup.limitMomentRep alpha t := by
  rw [globalMomentRep, if_pos ht]
  exact H.limitMomentRep_eq_horizon _ n alpha t

@[simp] theorem globalMomentRep_of_neg (H : GlobalEquationFamily P) (alpha : Fin d → ℕ)
    {t : ℝ} (ht : ¬ 0 ≤ t) : H.globalMomentRep alpha t = fun _ _ => 0 := by
  rw [globalMomentRep, if_neg ht]

/-- **R10 item 7 — the global zeroth coefficient field**, the `α = 0` slice of the global
pointwise moment family. -/
def globalCoeff (H : GlobalEquationFamily P) (t : ℝ) : MixedCoeffField d d :=
  H.globalMomentRep 0 t

theorem globalCoeff_eq_globalMomentRep (H : GlobalEquationFamily P) (t : ℝ) :
    H.globalCoeff t = H.globalMomentRep 0 t := rfl

/-- **The global zeroth coefficient is the zeroth representative of *every* horizon.** -/
theorem globalCoeff_eq_horizon (H : GlobalEquationFamily P) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    H.globalCoeff t = (H.horizon n).toEpsilonLimitSetup.limitMomentRep 0 t :=
  H.globalMomentRep_eq_horizon 0 ht n

/-- At a nonnegative time inside a horizon, the global zeroth coefficient is that horizon's
canonical continuous representative `Limit.EpsilonLimitSetup.limitCoeffRep`. -/
theorem globalCoeff_eq_limitCoeffRep (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (htn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T) :
    H.globalCoeff t = (H.horizon n).toEpsilonLimitSetup.limitCoeffRep t := by
  rw [H.globalCoeff_eq_horizon ht n]
  exact (H.horizon n).toEpsilonLimitSetup.limitMomentRep_zero hq hq0 htn

/-- The horizons' canonical continuous zeroth representatives agree wherever both are defined. -/
theorem limitCoeffRep_eq_horizon (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) (m n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hm : t ∈ Set.Icc (0 : ℝ) (H.horizon m).toEpsilonLimitSetup.T)
    (hn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T) :
    (H.horizon m).toEpsilonLimitSetup.limitCoeffRep t =
      (H.horizon n).toEpsilonLimitSetup.limitCoeffRep t := by
  rw [← H.globalCoeff_eq_limitCoeffRep hq hq0 m ht hm,
    ← H.globalCoeff_eq_limitCoeffRep hq hq0 n ht hn]

/-! ## R10 item 8 — the global retained moment family -/

/-- **R10 item 8 — the global canonical retained moment family.**

At a nonnegative time it is the canonical `L²`-selected moment of the horizon `⌈t⌉ + 1`; at a
negative time it is zero.

The blueprint types this as `MixedCoeffL2 d d`; that name is a *predicate* on one coefficient
field (`FieldTrace.MixedCoeffL2`), not a type, so the carrier used here is the same
`MixedCoeffField d d` that `Limit.EpsilonLimitSetup.limitMoment` already selects out of the `L²`
class.  Membership in `L²` is recorded separately by
`Limit.GlobalEquationFamily.globalMoment_weightedCoeffSq_ne_top`.

Faithfulness: exact helper; this is the global carrier for the retained moments. -/
def globalMoment (H : GlobalEquationFamily P) (t : ℝ) (alpha : Fin d → ℕ) :
    MixedCoeffField d d :=
  if 0 ≤ t then (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitMomentReal t alpha
  else fun _ _ => 0

/-- **The global retained moment is that of every covering horizon.** -/
theorem globalMoment_eq_horizon (H : GlobalEquationFamily P) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (htn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T) (alpha : Fin d → ℕ) :
    H.globalMoment t alpha =
      (H.horizon n).toEpsilonLimitSetup.limitMomentReal t alpha := by
  rw [globalMoment, if_pos ht]
  exact H.limitMomentReal_eq_horizon _ n (H.mem_Icc_horizonCeil ht) htn alpha

/-- The global retained moment vanishes at negative times. -/
@[simp] theorem globalMoment_of_neg (H : GlobalEquationFamily P) {t : ℝ} (ht : ¬ 0 ≤ t)
    (alpha : Fin d → ℕ) : H.globalMoment t alpha = fun _ _ => 0 := by
  rw [globalMoment, if_neg ht]

/-- The global zeroth coefficient vanishes at negative times. -/
@[simp] theorem globalCoeff_of_neg (H : GlobalEquationFamily P) {t : ℝ} (ht : ¬ 0 ≤ t) :
    H.globalCoeff t = fun _ _ => 0 :=
  H.globalMomentRep_of_neg 0 ht

/-- Every global retained moment is measurable. -/
theorem globalMoment_aestronglyMeasurable (H : GlobalEquationFamily P) (t : ℝ)
    (alpha : Fin d → ℕ) :
    AEStronglyMeasurable (mixedCoeffUncurry (H.globalMoment t alpha)) (coeffMeasure d d) := by
  by_cases ht : 0 ≤ t
  · rw [H.globalMoment_eq_horizon ht (Nat.ceil t + 1) (H.mem_Icc_horizonCeil ht) alpha,
      EpsilonLimitSetup.limitMomentReal_of_mem _ (H.mem_Icc_horizonCeil ht)]
    exact (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitMoment_aestronglyMeasurable _ _
  · rw [H.globalMoment_of_neg ht, mixedCoeffUncurry_zero_fun]
    exact aestronglyMeasurable_const

/-- Every global retained moment has finite weighted coefficient square at the carrier's own
Sobolev order. -/
theorem globalMoment_weightedCoeffSq_ne_top (H : GlobalEquationFamily P) (t : ℝ)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) (n : ℕ) :
    weightedCoeffSq (sobolevWeight (H.horizon n).toEpsilonLimitSetup.q0)
      (mixedCoeffUncurry (H.globalMoment t alpha)) ≠ ⊤ := by
  by_cases ht : 0 ≤ t
  · rw [H.globalMoment_eq_horizon ht (Nat.ceil t + 1) (H.mem_Icc_horizonCeil ht) alpha,
      EpsilonLimitSetup.limitMomentReal_of_mem _ (H.mem_Icc_horizonCeil ht),
      H.hq0 n (Nat.ceil t + 1)]
    exact (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.limitMoment_weightedCoeffSq_ne_top
      _ halpha
  · rw [H.globalMoment_of_neg ht, mixedCoeffUncurry_zero_fun, weightedCoeffSq_zero]
    exact ENNReal.zero_ne_top

/-- **R10 item 8, the order-`0` identification.**  The global retained moment at `α = 0` is the
global zeroth coefficient almost everywhere.

The two are different selections from the same `L²` class — one is the pointwise limit of the
regularized coefficients, the other the class representative of the carrier point — so the
identification is almost-everywhere and not pointwise, exactly as at a fixed horizon
(`Limit.EpsilonLimitSetup.limitCoeffRep_ae_eq_xlowCoeffRep`). -/
theorem globalMoment_zero_ae (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 ≤ t) :
    mixedCoeffUncurry (H.globalCoeff t)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (H.globalMoment t 0) := by
  set n := Nat.ceil t + 1 with hn
  have htn : t ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T :=
    H.mem_Icc_horizonCeil ht
  rw [H.globalCoeff_eq_limitCoeffRep hq hq0 n ht htn,
    H.globalMoment_eq_horizon ht n htn 0,
    EpsilonLimitSetup.limitMomentReal_of_mem _ htn,
    EpsilonLimitSetup.limitMoment_of_mem _ _ (zero_mem_multiIndexLeDeg d (Nat.floor P.m))]
  exact (H.horizon n).toEpsilonLimitSetup.limitCoeffRep_ae_eq_xlowCoeffRep htn

end GlobalEquationFamily

end

end Limit

end LandauDamping
