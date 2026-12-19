import LandauDamping.Limit.EpsilonLimit.HkmClass.LimitEquation

/-!
# R9 item (c) — `UnregProfileSolution.heqn` at the `ε` limit, at every truncated retained moment

`MATH-R9-limit-class-membership` item (c), the entry's own "still the hardest".  Everything the
proof needs is assembled in `HkmClass/LimitEquation.lean` and
`HkmClass/EquationDeriv.lean`; this module is the instantiation and the shape check.

## The statement, and its two disclosed restrictions

The conclusion is `UnregProfileSolution.heqn`'s body at the `ε`-limit moment family, at every
retained `γ` with `|γ| + 1 ≤ N`.  Two restrictions travel with it, **both already recorded**:

* the **open** horizon `(0, T)` rather than `0 ≤ t`, inherited verbatim from the `α = 0` equation —
  `MATH-P15E-pointwise-equation-endpoints`, and `PointwiseEquation.lean`'s "The interval,
  disclosed";
* the **truncated** moment range rather than `⌊P.m⌋` — item (b) of the same register entry, whose
  sharp value `q_trace = ⌊d/2⌋ + 1` is `Limit.momentTraceOrder`.

One thing is genuinely new: the equilibrium's higher velocity moments are hypotheses
(`hf0bd`, `hf0line`), because `Limit.EquilibriumClass` supplies `f̂⁰` and its first derivative only.
See the docstring of `HkmClass/LimitEquation.lean` and `MATH-R9-equilibrium-higher-moments`.

Interval and regime: `t ∈ (0, T)`, every lattice mode, every velocity frequency, every retained
`γ` with `|γ| + 1 ≤ N` and `N + q ≤ ⌊P.m⌋`, `d < 2q`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox Set

open scoped Topology

noncomputable section

variable {d : ℕ}

/-! ## The truncated moment order -/

/-- **`q_trace = ⌊d/2⌋ + 1`** — the smallest Sobolev trace order the field step admits, and by the
sixth R9 attempt's arithmetic the whole moment range the truncated energy argument reads. -/
def momentTraceOrder (d : ℕ) : ℕ := d / 2 + 1

/-- `d < 2·q_trace`: the trace order really is admissible, in every dimension. -/
theorem lt_two_mul_momentTraceOrder (d : ℕ) : d < 2 * momentTraceOrder d := by
  rw [momentTraceOrder]
  omega

/-! ## The per-moment equation -/

/-- **R9 item (c).**  `eq:unreg-profile` at the `ε` limit, at every retained moment up to the
truncation order.

    ∂_t â_γ(t, k, η) = −(𝓕[â₀(t)]·(∇_v f̂⁰)_γ)(k, η) − unregQuad W t â γ (k, η) ,
    |γ| + 1 ≤ N ,  N + q ≤ ⌊P.m⌋ ,  d < 2q ,  t ∈ (0, T) .

Only `γ = 0` was landed before (`EpsilonLimitEquationSetup.hasDerivAt_limitCoeffRep`); the register
entry records the general case as the hardest of the three remaining obstacles to R9.

faithfulness: **weaker** — the equation is obtained on the open horizon interval `t ∈ (0,T)` rather
than at every `0 ≤ t`, at the truncated moment range `|γ| + 1 ≤ N` with `N + q ≤ ⌊P.m⌋` rather than
at every multi-index, and under two hypotheses on the equilibrium's higher velocity moments
(`hf0bd`, `hf0line`) that `Limit.EquilibriumClass` does not supply. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q N : ℕ} (hq : d < 2 * q)
    (hbudget : N + q ≤ Nat.floor P.m) {Cf0 : ℝ}
    (hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ N →
      ∀ zeta : EuclideanSpace ℝ (Fin d), ‖D.toEpsilonLimitSetup.f0 gam 0 zeta‖ ≤ Cf0)
    (hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < N → ∀ (i : Fin d) (mm : LatticeVec d)
      (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.f0 gam mm
          (xi + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * D.toEpsilonLimitSetup.f0 (gam + Pi.single i 1) mm
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    {gamma : Fin d → ℕ} (hgamma : (∑ x, gamma x) + 1 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.limitMomentRep gamma r k eta)
      (unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
        (fun beta => D.toEpsilonLimitSetup.limitMomentRep beta t) gamma k eta) t := by
  refine hasDerivAt_moment_of_zeroth (N := N) (T := D.toEpsilonLimitSetup.T)
    (CA := gevreyMomentSupConst d P q 0 D.toEpsilonLimitSetup.M) (Cf0 := Cf0)
    (Ksum := limitFieldMass D.toEpsilonLimitSetup)
    (W := D.toEpsilonLimitSetup.W) (f0 := D.toEpsilonLimitSetup.f0)
    (A := D.toEpsilonLimitSetup.limitMomentRep)
    D.toEpsilonLimitSetup.hT0
    (gevreyMomentSupConst_nonneg d P hq 0 D.toEpsilonLimitSetup.M_nonneg)
    ?_ ?_ ?_ ?_ ?_ hf0bd hf0line ?_ hgamma ht k eta
  · intro s hs gam hgam mm zz
    exact D.toEpsilonLimitSetup.norm_limitMomentRep_le_horizon hs hq (by omega) mm zz
  · intro s hs gam hgam i mm xi tau
    exact D.toEpsilonLimitSetup.hasDerivAt_limitMomentRep_line hq hs (by omega) i mm xi tau
  · intro s hs
    rw [D.toEpsilonLimitSetup.limitMomentRep_zero hq (by omega) hs]
    exact D.toEpsilonLimitSetup.summable_bareFieldCoeff_limitCoeffRep hs
  · intro s hs
    rw [D.toEpsilonLimitSetup.limitMomentRep_zero hq (by omega) hs]
    exact D.toEpsilonLimitSetup.tsum_bareFieldCoeff_limitCoeffRep_le hs
  · intro gam mm hmm zz
    exact D.toEpsilonLimitSetup.f0_eq_zero_of_ne gam hmm zz
  · intro s hs mm xi
    exact D.hasDerivAt_limitMomentRep_zero hq (by omega) hs mm xi

/-- **The shape match against `UnregProfileSolution.heqn`, mechanically checked.**

`UnregProfileSolution.heqn`'s body transcribed verbatim at a retained `γ`, at *any* family equal to
the `ε` limit's moment family, is discharged by a direct application of the previous theorem — no
rewriting, no `convert`, no sign adjustment.  It is the exact analogue of
`EpsilonLimitSetup.hasDerivAt_limitCoeffRep_heqn_shape` at `α ≠ 0`, and it exists for the same
reason: so that a later assembly stage cannot mistake a near-miss for a match.

The only differences from `heqn` remain in the **binders** — `t` on the open horizon interval, `γ`
on the truncated retained range. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_heqn_shape {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q N : ℕ} (hq : d < 2 * q)
    (hbudget : N + q ≤ Nat.floor P.m) {Cf0 : ℝ}
    (hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ N →
      ∀ zeta : EuclideanSpace ℝ (Fin d), ‖D.toEpsilonLimitSetup.f0 gam 0 zeta‖ ≤ Cf0)
    (hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < N → ∀ (i : Fin d) (mm : LatticeVec d)
      (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.f0 gam mm
          (xi + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * D.toEpsilonLimitSetup.f0 (gam + Pi.single i 1) mm
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    (a : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (ha : a = fun s beta => D.toEpsilonLimitSetup.limitMomentRep beta s)
    {gamma : Fin d → ℕ} (hgamma : (∑ x, gamma x) + 1 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => a s gamma k eta)
      (-(shearDot t (bareFieldCoeff D.toEpsilonLimitSetup.W (a t 0) t)
            (gradVCoeff D.toEpsilonLimitSetup.f0 gamma)) k eta
        - unregQuad D.toEpsilonLimitSetup.W t (a t) gamma k eta) t := by
  subst ha
  exact D.hasDerivAt_limitMomentRep hq hbudget hf0bd hf0line hgamma ht k eta

/-! ## The truncated range the energy argument reads -/

/-- **R9 item (c) at the truncation order `q_trace = ⌊d/2⌋ + 1`.**

The register's sixth-attempt arithmetic shows the truncated energy argument reads the moments only
up to `q_trace`; this is the previous theorem read at `N = q_trace + 1`, so its hypothesis on the
parameters is exactly the budget `q_trace + 1 + q ≤ ⌊P.m⌋` that entry already records.

faithfulness: **weaker** — as `hasDerivAt_limitMomentRep`, with the moment range fixed at
`|γ| ≤ ⌊d/2⌋ + 1`. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_trace {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q : ℕ} (hq : d < 2 * q)
    (hbudget : momentTraceOrder d + 1 + q ≤ Nat.floor P.m) {Cf0 : ℝ}
    (hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ momentTraceOrder d + 1 →
      ∀ zeta : EuclideanSpace ℝ (Fin d), ‖D.toEpsilonLimitSetup.f0 gam 0 zeta‖ ≤ Cf0)
    (hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < momentTraceOrder d + 1 →
      ∀ (i : Fin d) (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.f0 gam mm
          (xi + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * D.toEpsilonLimitSetup.f0 (gam + Pi.single i 1) mm
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    {gamma : Fin d → ℕ} (hgamma : (∑ x, gamma x) ≤ momentTraceOrder d) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.limitMomentRep gamma r k eta)
      (unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
        (fun beta => D.toEpsilonLimitSetup.limitMomentRep beta t) gamma k eta) t :=
  D.hasDerivAt_limitMomentRep (N := momentTraceOrder d + 1) hq (by omega) hf0bd hf0line
    (by omega) ht k eta

/-- **R9 item (c), quantified over the retained `Finset` the energy argument reads.**

`Limit.unreg_cauchy_stability`'s `henergy` slot quantifies over `multiIndexLeDeg d ⌊P.m⌋`; the
truncated argument reads `multiIndexLeDeg d mtr` instead, and this is the same statement in that
shape.  `mtr = Limit.momentTraceOrder d` is the intended reading.

faithfulness: **weaker** — as `hasDerivAt_limitMomentRep`, with the retained set truncated to
`multiIndexLeDeg d mtr` and the parameter budget `mtr + 1 + q ≤ ⌊P.m⌋`. -/
theorem EpsilonLimitEquationSetup.hasDerivAt_limitMomentRep_on {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {q mtr : ℕ} (hq : d < 2 * q)
    (hbudget : mtr + 1 + q ≤ Nat.floor P.m) {Cf0 : ℝ}
    (hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ mtr + 1 →
      ∀ zeta : EuclideanSpace ℝ (Fin d), ‖D.toEpsilonLimitSetup.f0 gam 0 zeta‖ ≤ Cf0)
    (hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < mtr + 1 →
      ∀ (i : Fin d) (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.f0 gam mm
          (xi + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * D.toEpsilonLimitSetup.f0 (gam + Pi.single i 1) mm
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) D.toEpsilonLimitSetup.T) :
    ∀ gamma ∈ multiIndexLeDeg d mtr, ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.limitMomentRep gamma r k eta)
        (unregProfileRhs D.toEpsilonLimitSetup.W D.toEpsilonLimitSetup.f0 t
          (fun beta => D.toEpsilonLimitSetup.limitMomentRep beta t) gamma k eta) t := by
  intro gamma hgamma k eta
  rw [mem_multiIndexLeDeg] at hgamma
  exact D.hasDerivAt_limitMomentRep (N := mtr + 1) hq (by omega) hf0bd hf0line (by omega) ht k eta

end

end Limit

end LandauDamping
