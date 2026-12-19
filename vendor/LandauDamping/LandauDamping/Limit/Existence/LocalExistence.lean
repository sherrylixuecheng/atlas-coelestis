import LandauDamping.Limit.Existence.Local

/-!
# P20 Layer F — the fixed point, and local existence for `eq:reg-profile` at `α = 0`

Blueprint items 27–30 and 37, at `α = 0`. The geometric telescope of `Limit/Existence/Local.lean`
makes the iterates Cauchy **at every frequency**, so the limit exists pointwise; the class fields
pass to the limit; the Duhamel identity passes to the limit through the Lipschitz estimate; and the
fundamental theorem of calculus turns the Duhamel identity into `RegProfileSolution.heqn` at
`α = 0`.

## Why the limit is taken pointwise and not in an `L²` norm

`DEC-GB-xlow-space` branch **(B1)**. `heqn` is a pointwise `HasDerivAt` in `(k, η)`, so the
iteration must converge pointwise in `(k, η)`; the envelope makes that convergence *uniform* in
`(k, η)`, which is what carries `hfib` (continuity of the velocity fibres) to the limit —
`TendstoUniformly.continuous`. An `xlowNorm` contraction gives neither.

## The nondegeneracy conclusion

`run_acceleration.md` §7: *"A witness without a nondegeneracy conclusion closes nothing."*
`Limit.exists_regProfileRhsZeroSolution_nondegenerate` records that the constructed solution agrees
with the datum at `t = 0`, hence is **not** the zero solution whenever the datum is nonzero, and —
at a datum with a nonzero mode `k ≠ 0` — is not the spatially homogeneous family of
`Limit.regProfileSolution_of_zeroMode` either. Those are exactly the two degeneracies the landed
witnesses exhibit.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every real base time `t0`, every `(r, T)` satisfying
`Limit.PicardSetup`, every `W` with `C_W > 0`, `γ ≥ 1`. The equation holds on the **open** window
`(t0 − r, t0 + r)`; the two-sided derivative at the base time `t0` is available because the whole
construction runs on the symmetric `[t0 − r, t0 + r]`.

⚠ **Base-time generalization (P20a Part A), disclosed.** Every declaration here was stated at base
time `0` on `[−T, T]`; each is now stated at an arbitrary base time `t0` on `[t0 − r, t0 + r]`, with
`r` the elapsed radius and `T` the absolute horizon of `Limit.PicardSetup`. `picardLimitZero` gains
a base-time argument, and `picardLimitZero_zero_time` is renamed `picardLimitZero_base_time`. Every
landed statement is the present one at `(t0, r, T) := (0, T, T)`, so no fidelity verdict changes.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:reg-profile` / `def:P15-eqn`
(`:257–279`), at `α = 0`. `IntakeTex/P10_density_volterra_reduction_pedantic.tex`:
`eq:P10-D-duhamel` (`:1694`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 27 — the iterates are Cauchy at every frequency -/

variable {ε q0 t0 r T Sin Sf0 S C_W gamma : ℝ} {W : LatticeVec d → ℂ}
  {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}

/-- The unweighted increment bound, which is what the geometric Cauchy criterion consumes. -/
theorem picardIterZero_dist_succ_le
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    dist (picardIterZero ε W f0 t0 c_in n t k η) (picardIterZero ε W f0 t0 c_in (n + 1) t k η)
      ≤ P.ballConst * r * P.theta ^ n := by
  have h := (picardIterZero_diff_env P n ht).norm_le P.hq0 k η
  rw [dist_eq_norm, norm_sub_rev]
  exact h

/-- **Blueprint item 27.** `Limit.cauchySeq_of_le_geometric` at ratio `θ ≤ 1/2`. -/
theorem picardIterZero_cauchySeq (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    CauchySeq (fun n => picardIterZero ε W f0 t0 c_in n t k η) :=
  cauchySeq_of_le_geometric (r := P.theta) (C := P.ballConst * r) P.theta_lt_one
    (fun n => picardIterZero_dist_succ_le P n ht k η)

/-! ## Item 28 — the limit -/

/-- **Blueprint item 28 — the Picard limit at `α = 0`**, taken pointwise in `(k, η)` at each time.

Total in `t`: off the window `[t0 − r, t0 + r]` the value is Mathlib's junk limit, which is harmless
because every statement below carries `t ∈ [t0 − r, t0 + r]`. -/
def picardLimitZero (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (t0 : ℝ) (c_in : MixedCoeffField d d) :
    ℝ → MixedCoeffField d d :=
  fun t k η => Filter.limUnder Filter.atTop (fun n => picardIterZero ε W f0 t0 c_in n t k η)

/-- **Blueprint item 28's convergence statement.** -/
theorem tendsto_picardIterZero (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun n => picardIterZero ε W f0 t0 c_in n t k η) Filter.atTop
      (nhds (picardLimitZero ε W f0 t0 c_in t k η)) :=
  (picardIterZero_cauchySeq P ht k η).tendsto_limUnder

/-- The geometric tail bound, in the **envelope**: the weighted sequence
`⟨k,η⟩^{q0}·a^{(n)}` obeys the same geometric increment bound, so the same tail estimate applies to
it. This is the quantitative form of "the convergence is uniform in `(k, η)`". -/
theorem envBound_picardIterZero_sub_limit
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) :
    EnvBound q0 (P.ballConst * r * P.theta ^ n / (1 - P.theta))
      (fun k η => picardIterZero ε W f0 t0 c_in n t k η
        - picardLimitZero ε W f0 t0 c_in t k η) := by
  intro k η
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hwn : ‖((mixedBracket k η ^ q0 : ℝ) : ℂ)‖ = mixedBracket k η ^ q0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
  have hu : ∀ m : ℕ,
      dist (((mixedBracket k η ^ q0 : ℝ) : ℂ) * picardIterZero ε W f0 t0 c_in m t k η)
          (((mixedBracket k η ^ q0 : ℝ) : ℂ) * picardIterZero ε W f0 t0 c_in (m + 1) t k η)
        ≤ P.ballConst * r * P.theta ^ m := by
    intro m
    rw [dist_eq_norm, ← mul_sub, norm_mul, hwn, norm_sub_rev]
    exact picardIterZero_diff_env P m ht k η
  have ha : Filter.Tendsto
      (fun m => ((mixedBracket k η ^ q0 : ℝ) : ℂ) * picardIterZero ε W f0 t0 c_in m t k η)
      Filter.atTop
      (nhds (((mixedBracket k η ^ q0 : ℝ) : ℂ) * picardLimitZero ε W f0 t0 c_in t k η)) :=
    (tendsto_picardIterZero P ht k η).const_mul _
  have hkey := dist_le_of_le_geometric_of_tendsto (r := P.theta) (C := P.ballConst * r)
    P.theta_lt_one hu ha n
  rw [dist_eq_norm, ← mul_sub, norm_mul, hwn] at hkey
  exact hkey

/-! ## The limit inherits the class -/

/-- A uniform limit of continuous functions is continuous, in the shape the limit presents. -/
theorem continuous_of_uniform_geometric {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → ℂ} {g : X → ℂ} {D : ℕ → ℝ}
    (hD : Filter.Tendsto D Filter.atTop (nhds 0))
    (hb : ∀ (n : ℕ) (x : X), dist (g x) (f n x) ≤ D n) (hc : ∀ n : ℕ, Continuous (f n)) :
    Continuous g := by
  refine TendstoUniformly.continuous (F := f) (p := Filter.atTop) ?_
    (Filter.Frequently.of_forall hc)
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  have hev : ∀ᶠ n in Filter.atTop, D n < δ := by
    have := hD.eventually (gt_mem_nhds hδ)
    exact this
  filter_upwards [hev] with n hn x
  exact lt_of_le_of_lt (hb n x) hn

/-- **Blueprint item 28's class membership.** `henv` and `hlip` pass to the limit as inequalities
(`le_of_tendsto'`); `hfib` passes because the convergence is **uniform** in the velocity frequency,
which is exactly what the envelope provides. -/
theorem regIterZero_picardLimitZero
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    RegIterZero q0 S P.ballConst t0 r (picardLimitZero ε W f0 t0 c_in) := by
  have hθ0 : (0 : ℝ) ≤ P.theta := P.theta_nonneg
  have hθ1 : P.theta < 1 := P.theta_lt_one
  have hpow : Filter.Tendsto (fun n : ℕ => P.theta ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
  refine ⟨?_, ?_, ?_⟩
  · -- `henv`
    intro t ht k η
    have hlim : Filter.Tendsto
        (fun n => mixedBracket k η ^ q0 * ‖picardIterZero ε W f0 t0 c_in n t k η‖)
        Filter.atTop
        (nhds (mixedBracket k η ^ q0 * ‖picardLimitZero ε W f0 t0 c_in t k η‖)) :=
      ((tendsto_picardIterZero P ht k η).norm).const_mul _
    exact le_of_tendsto' hlim (fun n => (picardIterZero_mem_class P n).henv t ht k η)
  · -- `hlip`
    intro t ht t' ht' k η
    have hval : ∀ n : ℕ,
        mixedBracket k η ^ q0
            * ‖picardIterZero ε W f0 t0 c_in n t k η - picardIterZero ε W f0 t0 c_in n t' k η‖
          ≤ P.ballConst * |t - t'| := fun n =>
      (picardIterZero_mem_class P n).hlip t ht t' ht' k η
    have hlim : Filter.Tendsto
        (fun n => mixedBracket k η ^ q0
          * ‖picardIterZero ε W f0 t0 c_in n t k η - picardIterZero ε W f0 t0 c_in n t' k η‖)
        Filter.atTop
        (nhds (mixedBracket k η ^ q0
          * ‖picardLimitZero ε W f0 t0 c_in t k η - picardLimitZero ε W f0 t0 c_in t' k η‖)) :=
      (((tendsto_picardIterZero P ht k η).sub
        (tendsto_picardIterZero P ht' k η)).norm).const_mul _
    have hgoal : mixedBracket k η ^ q0
          * ‖picardLimitZero ε W f0 t0 c_in t k η - picardLimitZero ε W f0 t0 c_in t' k η‖
        ≤ P.ballConst * |t - t'| := le_of_tendsto' hlim hval
    exact hgoal
  · -- `hfib`
    intro t ht k
    refine continuous_of_uniform_geometric
      (f := fun n => picardIterZero ε W f0 t0 c_in n t k)
      (g := picardLimitZero ε W f0 t0 c_in t k)
      (D := fun n => P.ballConst * r * P.theta ^ n / (1 - P.theta)) ?_ ?_ ?_
    · have hc : Filter.Tendsto
          (fun n : ℕ => P.ballConst * r * P.theta ^ n / (1 - P.theta)) Filter.atTop
          (nhds (P.ballConst * r * 0 / (1 - P.theta))) := by
        refine Filter.Tendsto.div_const ?_ _
        exact (hpow.const_mul (P.ballConst * r))
      simpa using hc
    · intro n η
      have h := (envBound_picardIterZero_sub_limit P n ht).norm_le P.hq0 k η
      rw [dist_eq_norm, norm_sub_rev]
      exact h
    · intro n
      exact (picardIterZero_mem_class P n).hfib t ht k

/-! ## Item 29 — the fixed-point identity -/

/-- The limit at the **base time** is the datum: every iterate is. Replaces the landed
the landed `picardLimitZero_zero_time`, which is this at `t0 = 0`. -/
theorem picardLimitZero_base_time
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    picardLimitZero ε W f0 t0 c_in t0 = c_in := by
  funext k η
  have hconst : ∀ n : ℕ, picardIterZero ε W f0 t0 c_in n t0 k η = c_in k η := by
    intro n
    induction n with
    | zero => rfl
    | succ n _ =>
        rw [picardIterZero_succ, duhamelMapZero_base_time]
  have h := tendsto_picardIterZero P P.base_mem k η
  rw [Filter.tendsto_congr hconst] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- **Blueprint item 29 at `α = 0`: the limit solves the Duhamel equation.**

Both sides of `a^{(n+1)} = f̂^in_0 + ∫_{t0}^t R_ε(s, a^{(n)}(s)) ds` converge: the left by item 28,
the right because the Lipschitz estimate turns the envelope tail bound into a bound on the
integral's increment. No dominated convergence is needed — the convergence is uniform.

The landed hypothesis `|t| ≤ T` becomes membership of the window, which is a simplification: the
landed proof only ever used the absolute bound to re-derive interval membership. -/
theorem picardLimitZero_duhamel
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    picardLimitZero ε W f0 t0 c_in t k η
      = c_in k η
        + ∫ s in t0..t,
            regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η := by
  have helap : |t - t0| ≤ r := abs_sub_base_le_of_mem_window ht
  have hlim := regIterZero_picardLimitZero P
  have hθ0 : (0 : ℝ) ≤ P.theta := P.theta_nonneg
  have hpow : Filter.Tendsto (fun n : ℕ => P.theta ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 P.theta_lt_one
  set D : ℕ → ℝ := fun n => P.ballConst * r * P.theta ^ n / (1 - P.theta) with hD
  -- the integral of the iterate converges to the integral of the limit
  have hIb : ∀ n : ℕ,
      ‖(∫ s in t0..t,
            regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η)
          - ∫ s in t0..t,
              regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η‖
        ≤ P.lipConst * D n * r := by
    intro n
    have hcls := picardIterZero_mem_class P n
    have hi1 := intervalIntegrable_regProfileRhsZero P.hε P.hq0 P.hr W hcls P.hf0cont k η ht
    have hi2 := intervalIntegrable_regProfileRhsZero P.hε P.hq0 P.hr W hlim P.hf0cont k η ht
    have hGb : ∀ s ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 (P.lipConst * D n)
        (fun m ξ => regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) m ξ
          - regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) m ξ) := by
      intro s hs m ξ
      rw [PicardSetup.lipConst]
      exact envBound_regProfileRhsZero_sub P.hε P.hq0 (P.abs_le_of_mem hs) P.hSf0 P.hCW
        P.hgam W P.hW P.hf0 (hcls.henv s hs) (hlim.henv s hs)
        (envBound_picardIterZero_sub_limit P n hs) (fun m' => hcls.aemeas hs m')
        (fun m' => hlim.aemeas hs m') m ξ
    have hsub : (∫ s in t0..t,
            regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η)
          - ∫ s in t0..t,
              regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η
        = ∫ s in t0..t,
            (regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η
              - regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η) :=
      (intervalIntegral.integral_sub hi1 hi2).symm
    have henv := envBound_intervalIntegral
      (F := fun s => fun m ξ =>
        regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) m ξ
          - regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) m ξ)
      (fun s hs => hGb s (uIoc_subset_window P.hr ht hs)) k η
    have hD0 : (0 : ℝ) ≤ P.lipConst * D n := by
      have h1 := P.lipConst_nonneg
      have h2 : (0 : ℝ) ≤ D n := by
        rw [hD]
        have h3 : (0 : ℝ) ≤ P.theta ^ n := pow_nonneg hθ0 n
        have h4 := P.ballConst_nonneg
        have h5 := P.hr
        have h6 := P.one_sub_theta_pos
        positivity
      positivity
    have hnorm : ‖∫ s in t0..t,
          (regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η
            - regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η)‖
        ≤ P.lipConst * D n * |t - t0| := by
      have hwge : (1 : ℝ) ≤ mixedBracket k η ^ q0 := one_le_mixedBracket_rpow P.hq0 k η
      nlinarith [henv, norm_nonneg (∫ s in t0..t,
        (regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η
          - regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η))]
    rw [hsub]
    exact le_trans hnorm (mul_le_mul_of_nonneg_left helap hD0)
  have hDtend : Filter.Tendsto (fun n => P.lipConst * D n * r) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto D Filter.atTop (nhds 0) := by
      rw [hD]
      have hc : Filter.Tendsto
          (fun n : ℕ => P.ballConst * r * P.theta ^ n / (1 - P.theta)) Filter.atTop
          (nhds (P.ballConst * r * 0 / (1 - P.theta))) :=
        Filter.Tendsto.div_const (hpow.const_mul (P.ballConst * r)) _
      simpa using hc
    simpa using (h1.const_mul P.lipConst).mul_const r
  have hItend : Filter.Tendsto
      (fun n => ∫ s in t0..t,
        regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η) Filter.atTop
      (nhds (∫ s in t0..t,
        regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm hIb hDtend
  -- the shifted iterates converge to the same limit
  have hshift : Filter.Tendsto
      (fun n => picardIterZero ε W f0 t0 c_in (n + 1) t k η) Filter.atTop
      (nhds (picardLimitZero ε W f0 t0 c_in t k η)) :=
    (tendsto_picardIterZero P ht k η).comp (Filter.tendsto_add_atTop_nat 1)
  have hrw : ∀ n : ℕ, picardIterZero ε W f0 t0 c_in (n + 1) t k η
      = c_in k η
        + ∫ s in t0..t,
            regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η := fun n => rfl
  rw [Filter.tendsto_congr hrw] at hshift
  exact tendsto_nhds_unique hshift (tendsto_const_nhds.add hItend)

/-! ## Item 30 — the equation, by the fundamental theorem of calculus -/

/-- **Blueprint item 30 at `α = 0`: the constructed field solves `eq:reg-profile`.**

    ∂_t â_0(t, k, η)
      = −(𝓕_ε[â_0(t)]·(∇_v f⁰)_0)(k, η) − S_ε(𝓕_ε[â_0(t)]·𝒟ₜ S_ε â_0(t))(k, η)

pointwise in `(k, η)`, as a **two-sided** `HasDerivAt`, at every `t` in the open window
`(t0 − r, t0 + r)` — in particular at the base time `t0`, which is why the whole construction runs
two-sidedly about `t0`.

`intervalIntegral.integral_hasDerivAt_right` at the Duhamel identity: the integrand is
interval-integrable (`Limit.intervalIntegrable_regProfileRhsZero`) and continuous at the endpoint
(`Limit.continuousOn_regProfileRhsZero_time`), which is exactly blueprint item 23's pair.

Faithfulness: exact — this is `Limit.RegProfileSolution.heqn` at `α = 0`, on
`(t0 − r, t0 + r)` instead of `[0, ∞)`. -/
theorem picardLimitZero_hasDerivAt
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) {t : ℝ}
    (ht : t ∈ Set.Ioo (t0 - r) (t0 + r)) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => picardLimitZero ε W f0 t0 c_in s k η)
      (regProfileRhsZero ε W f0 t (picardLimitZero ε W f0 t0 c_in t) k η) t := by
  have hlim := regIterZero_picardLimitZero P
  have htw : t ∈ Set.Icc (t0 - r) (t0 + r) := Set.Ioo_subset_Icc_self ht
  have hcontOn : ContinuousOn
      (fun s => regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η)
      (Set.Icc (t0 - r) (t0 + r)) :=
    continuousOn_regProfileRhsZero_time P.hε P.hq0 W hlim P.hf0cont k η
  have hIcc : Set.Icc (t0 - r) (t0 + r) ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hIoo : Set.Ioo (t0 - r) (t0 + r) ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
  have hcontAt : ContinuousAt
      (fun s => regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η) t :=
    hcontOn.continuousAt hIcc
  have hint : IntervalIntegrable
      (fun s => regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η) volume t0 t :=
    intervalIntegrable_regProfileRhsZero P.hε P.hq0 P.hr W hlim P.hf0cont k η htw
  have hmeas : StronglyMeasurableAtFilter
      (fun s => regProfileRhsZero ε W f0 s (picardLimitZero ε W f0 t0 c_in s) k η)
      (nhds t) volume :=
    ⟨Set.Ioo (t0 - r) (t0 + r), hIoo,
      (hcontOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hadd := hFTC.const_add (c_in k η)
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [hIoo] with u hu
  exact picardLimitZero_duhamel P (Set.Ioo_subset_Icc_self hu) k η

/-! ## Item 37 — local existence, and its nondegeneracy -/

/-- **Blueprint item 37 at `α = 0`: unconditional local existence for `eq:reg-profile`.**

For every admissible setup there is a coefficient field on the window `[t0 − r, t0 + r]` that

1. equals the datum at the base time `t0`,
2. stays in the envelope ball of radius `S`,
3. has continuous velocity fibres at every time (hence measurable ones), and
4. **solves `eq:reg-profile` at `α = 0`**, pointwise in `(k, η)`, at every `t ∈ (t0 − r, t0 + r)`.

Unconditional in the sense that matters: no a-priori bound on the solution is assumed, only the
smallness of the window radius relative to the datum, which is what `Limit.PicardSetup` records.

Faithfulness: weaker: the equation is delivered at the multi-index `α = 0` only, and on the
bounded two-sided window `(t0 − r, t0 + r)` rather than on `[0, ∞)`; `eq:reg-profile` at `α ≠ 0`
needs the moment family of the constructed field, i.e. `∂_η^α` of the Duhamel formula, which is
blueprint item 35's open interchange (register entry `DEC-P20-moment-construction`). -/
theorem exists_regProfileRhsZeroSolution
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    ∃ c : ℝ → MixedCoeffField d d,
      c t0 = c_in
        ∧ (∀ t ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 S (c t))
        ∧ (∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ k : LatticeVec d, Continuous (c t k))
        ∧ ∀ t ∈ Set.Ioo (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => c s k η) (regProfileRhsZero ε W f0 t (c t) k η) t := by
  have hlim := regIterZero_picardLimitZero P
  exact ⟨picardLimitZero ε W f0 t0 c_in, picardLimitZero_base_time P, hlim.henv, hlim.hfib,
    fun t ht k η => picardLimitZero_hasDerivAt P ht k η⟩

/-- **The nondegeneracy conclusion `run_acceleration.md` §7 requires.**

The two landed witnesses of `Limit.RegProfileSolution` are degenerate in exactly two ways: the zero
family, and a family supported on the zero mode `k = 0` (which generates no field, so the equation
collapses to `∂_t a = 0`). The constructed field denies both, at any datum that does:

* it is **nonzero** wherever the datum is, because it *is* the datum at `t = t0`;
* it is **not supported on the zero mode** whenever the datum has a nonzero mode.

Faithfulness: exact (a nondegeneracy statement; no source label). -/
theorem exists_regProfileRhsZeroSolution_nondegenerate
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    ∃ c : ℝ → MixedCoeffField d d,
      c t0 = c_in
        ∧ (∀ t ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 S (c t))
        ∧ (∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ k : LatticeVec d, Continuous (c t k))
        ∧ (∀ t ∈ Set.Ioo (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => c s k η) (regProfileRhsZero ε W f0 t (c t) k η) t)
        ∧ (∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c_in k η ≠ 0 → c t0 k η ≠ 0)
        ∧ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), k ≠ 0 → c_in k η ≠ 0 →
            ¬ ∀ (m : LatticeVec d), m ≠ 0 → ∀ ξ : EuclideanSpace ℝ (Fin d), c t0 m ξ = 0 := by
  obtain ⟨c, hc0, henv, hfib, heqn⟩ := exists_regProfileRhsZeroSolution P
  refine ⟨c, hc0, henv, hfib, heqn, ?_, ?_⟩
  · intro k η hne
    rw [hc0]
    exact hne
  · intro k η hk hne hhom
    rw [hc0] at hhom
    exact hne (hhom k hk η)

end

end Limit

end LandauDamping
