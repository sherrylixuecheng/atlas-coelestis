import LandauDamping.Limit.Existence.Rhs

/-!
# P20 Layer D — the iterate class of the `α = 0` Picard iteration

Blueprint item 19, at `α = 0`, and the three fields it needs. `run_acceleration.md` §1.1: *"what
class of data is closed under every operation?"* — written down **before** the estimates that use
it.

## The three fields, and the operation that forces each

Write `I(t0, r) := [t0 − r, t0 + r]` for the **window** of radius `r` about the base time `t0`.

* `henv` — `∀ t ∈ I(t0, r), EnvBound q0 S (c t)`. Forced by the ball estimate, and by blueprint
  §0.5's pointwise limit.
* `hlip` — `∀ t t' ∈ I(t0, r), EnvBound q0 (L·|t − t'|) (c t − c t')`. Forced by continuity of the
  Duhamel integrand in **time** at a frozen frequency, which `heqn`'s `HasDerivAt` needs.
* `hfib` — `∀ t ∈ I(t0, r), ∀ k, Continuous (c t k)`. Forced by continuity of the integrand in the
  **velocity frequency**, and by `RegProfileSolution.hmeas`.

`hlip` and `hfib` together give exactly the *joint* continuity the Duhamel integrand needs, without
ever asserting joint continuity as a field:

    c_s(k, φ(s)) − c_{s₀}(k, φ(s₀))
      = [c_s − c_{s₀}](k, φ(s)) + [c_{s₀}(k, φ(s)) − c_{s₀}(k, φ(s₀))] ,

the first bracket `≤ L|s − s₀|` by `hlip` and the second `→ 0` by `hfib`
(`Limit.RegIterZero.continuousOn_comp`). That decomposition is why the class needs no
equicontinuity-in-`η` field, which is the expensive thing a joint-continuity field would cost.

**No `L²` field, no measurability field, no `S3RegX` bundle.** `hfib` gives measurability for free
(continuous ⇒ a.e.-strongly measurable), and the envelope calculus of
`Limit/Existence/Envelope*.lean` needs nothing else.

## Why the interval is two-sided, and why it is centred on the base time

`RegProfileSolution.heqn` asks for a **two-sided** `HasDerivAt` at every point of the *open* window,
so a class supported on a one-sided interval `[t0, t0 + r]` cannot supply the left derivative at its
left endpoint. The class is therefore stated on the **symmetric window** `[t0 − r, t0 + r]` centred
on the base time `t0`, and the two-sided requirement descends from `heqn` at every point of
`(t0 − r, t0 + r)`, not only at `0`.

⚠ **Base-time generalization (P20a Part A, GATE P20a-A branch (A-i)), disclosed.** The landed class
was `RegIterZero q0 S L T c` on the interval `[-T, T]`; it is now `RegIterZero q0 S L t0 r c` on
`Set.Icc (t0 - r) (t0 + r)`. Every landed statement is the present one at `(t0, r) := (0, T)`, so
this is a conservative generalization and no fidelity verdict changes. The **elapsed** parameter `r`
is deliberately separate from the **absolute** horizon `T` that the shear's envelope constants are
stated at (`Limit.rhsEnvConst … T …`); `Limit.abs_le_of_mem_window` is the only bridge between them.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every real base time `t0`, every `0 ≤ r`. No
`LDParameters`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` (`:257–279`) — the class
is a construct of the existence proof and carries no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The window `[t0 − r, t0 + r]`, and its four elementary facts

These four helpers are what keep the base-time generalization from leaking arithmetic into every
downstream proof. `Limit.abs_le_of_mem_window` is the **only** place where the elapsed radius `r` is
converted into the absolute bound `|t| ≤ T` that the shear constants of
`Limit/Existence/Envelope*.lean` are stated at. -/

/-- **The window-to-absolute bridge.** Every time in `[t0 − r, t0 + r]` obeys `|t| ≤ T` as soon as
`|t0| + r ≤ T`.

This is the arithmetic content of GATE P20a-A branch (A-i): the *elapsed* bound `r` and the
*absolute* bound `T` are separate parameters, tied only by `hwin`. At base time `0` they coincide
(`|0| + T ≤ T`), which is why the landed development needed a single `T`.

Faithfulness: exact (helper). -/
theorem abs_le_of_mem_window {t0 r T t : ℝ} (hwin : |t0| + r ≤ T)
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) : |t| ≤ T := by
  have h1 : -|t0| ≤ t0 := neg_abs_le t0
  have h2 : t0 ≤ |t0| := le_abs_self t0
  have h3 : t0 - r ≤ t := ht.1
  have h4 : t ≤ t0 + r := ht.2
  refine abs_le.mpr ⟨by linarith, by linarith⟩

/-- The base time lies in its own window. Faithfulness: exact (helper). -/
theorem base_mem_window {t0 r : ℝ} (hr : 0 ≤ r) : t0 ∈ Set.Icc (t0 - r) (t0 + r) :=
  ⟨by linarith, by linarith⟩

/-- **The elapsed-time bound.** Every time in the window is within `r` of the base time — the
*elapsed*-role counterpart of `Limit.abs_le_of_mem_window`, and what every Duhamel factor
`C·|t − t0|` is compared against.

Faithfulness: exact (helper). -/
theorem abs_sub_base_le_of_mem_window {t0 r t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) :
    |t - t0| ≤ r := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [ht.1]
  · linarith [ht.2]

/-- `[[t0, t]] ⊆ [t0 − r, t0 + r]` for every `t` in the window. Both endpoints are named, so this is
`Set.uIcc_subset_Icc` directly — no case split on the sign of `t − t0` is needed, which is why this
replaces the landed `uIcc_zero_subset_Icc`'s four-way `le_total` analysis.

Faithfulness: exact (helper). -/
theorem uIcc_subset_window {t0 r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) :
    Set.uIcc t0 t ⊆ Set.Icc (t0 - r) (t0 + r) :=
  Set.uIcc_subset_Icc (base_mem_window hr) ht

/-- `Ι t0 t ⊆ [t0 − r, t0 + r]` for every `t` in the window. Faithfulness: exact (helper). -/
theorem uIoc_subset_window {t0 r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) :
    Set.uIoc t0 t ⊆ Set.Icc (t0 - r) (t0 + r) :=
  le_trans Set.Ioc_subset_Icc_self (uIcc_subset_window hr ht)

/-- **`Ι t' t ⊆ [t0 − r, t0 + r]` for *two* window times, neither of them the base time.**

The step `Limit.envBound_intervalIntegral_sub`'s asymmetric hypothesis list forces: its `hbound` is
over `Set.uIoc t' t` while its two integrability slots are over `t0..t` and `t0..t'`. The landed
`Limit.regIterZero_duhamelMapZero` builds this inline (`Picard.lean:219–220`); the graded
construction spends it at **every** order, so it is named here beside the other window helpers.

No base-time hypothesis and no `0 ≤ r`: both endpoints are named, so `Set.uIcc_subset_Icc` applies
directly.

Faithfulness: exact (helper). -/
theorem uIoc_sub_subset_window {t0 r t t' : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r))
    (ht' : t' ∈ Set.Icc (t0 - r) (t0 + r)) : Set.uIoc t' t ⊆ Set.Icc (t0 - r) (t0 + r) :=
  le_trans Set.Ioc_subset_Icc_self (Set.uIcc_subset_Icc ht' ht)

/-! ## The class -/

/-- **Blueprint item 19 at `α = 0`, on the window `[t0 − r, t0 + r]`.** See the module docstring for
the field-by-field justification, and for the disclosed base-time generalization.

Faithfulness: exact (a definition; no source label). -/
structure RegIterZero (q0 S L t0 r : ℝ) (c : ℝ → MixedCoeffField d d) : Prop where
  /-- The pointwise weighted envelope, uniform on the window. -/
  henv : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 S (c t)
  /-- Lipschitz continuity in time, uniform in the frequency — in the envelope norm. -/
  hlip : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ t' ∈ Set.Icc (t0 - r) (t0 + r),
    EnvBound q0 (L * |t - t'|) (c t - c t')
  /-- Continuity of every velocity fibre, at every time in range. -/
  hfib : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ k : LatticeVec d, Continuous (c t k)

namespace RegIterZero

variable {q0 S L t0 r : ℝ} {c : ℝ → MixedCoeffField d d}

/-- Measurability of every fibre, from continuity. This is all the measurability the envelope
calculus asks for. -/
theorem aemeas (h : RegIterZero q0 S L t0 r c) {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r))
    (k : LatticeVec d) :
    AEStronglyMeasurable (c t k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (h.hfib t ht k).aestronglyMeasurable

/-- The time-Lipschitz field, read pointwise. -/
theorem norm_sub_le (h : RegIterZero q0 S L t0 r c) (hq0 : 0 ≤ q0) {t t' : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (ht' : t' ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) : ‖c t k η - c t' k η‖ ≤ L * |t - t'| := by
  have h1 := (h.hlip t ht t' ht').norm_le hq0 k η
  have h2 : (c t - c t') k η = c t k η - c t' k η := rfl
  rwa [h2] at h1

/-- **The joint-continuity decomposition.** `hlip` plus `hfib` make `s ↦ c_s(k, φ(s))` continuous
on the time interval for **any** continuous frequency path `φ` — which is exactly the shape the
shear's shifted argument `η − s·ℓ` and the density trace's argument `s·ℓ` present. -/
theorem continuousOn_comp (h : RegIterZero q0 S L t0 r c) (hq0 : 0 ≤ q0) (k : LatticeVec d)
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} (hφ : ContinuousOn φ (Set.Icc (t0 - r) (t0 + r))) :
    ContinuousOn (fun s => c s k (φ s)) (Set.Icc (t0 - r) (t0 + r)) := by
  intro s₀ hs₀
  have hbase : Filter.Tendsto (fun s => c s₀ k (φ s)) (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r)))
      (nhds (c s₀ k (φ s₀))) :=
    ((h.hfib s₀ hs₀ k).continuousAt).tendsto.comp (hφ s₀ hs₀)
  have hdiffb : ∀ᶠ s in nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r)),
      ‖c s k (φ s) - c s₀ k (φ s)‖ ≤ L * |s - s₀| := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h.norm_sub_le hq0 hs hs₀ k (φ s)
  have hzero : Filter.Tendsto (fun s : ℝ => L * |s - s₀|)
      (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r))) (nhds 0) := by
    have hcont : Filter.Tendsto (fun s : ℝ => L * |s - s₀|) (nhds s₀) (nhds (L * |s₀ - s₀|)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs)).continuousAt
    simpa using hcont.mono_left nhdsWithin_le_nhds
  have hdiff : Filter.Tendsto (fun s => c s k (φ s) - c s₀ k (φ s))
      (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r))) (nhds 0) :=
    squeeze_zero_norm' hdiffb hzero
  have hsum := hdiff.add hbase
  rw [zero_add] at hsum
  refine (hsum.congr ?_)
  intro s
  ring

end RegIterZero

/-! ## Continuity of the regularized coefficient in the velocity frequency -/

/-- **`Ĵ_ε g(k, ·)` is continuous whenever the fibre is continuous and envelope-bounded.**

Route: the substitution `ξ = η − w` (`MeasureTheory.integral_sub_left_eq_self`) moves the whole
`η`-dependence onto the datum, after which `MeasureTheory.continuous_of_dominated` applies with the
`η`-**independent** dominator `S·Θ_ε`. That the dominator can be taken independent of `η` is exactly
what the envelope buys; without it the natural dominator `S·Θ_ε(η − ·)` moves with `η` and the
argument needs a Gaussian tail computation.

The landed `FieldTrace.densityTrace_wellDefined` proves the same conclusion from
`FieldTrace.MixedCoeffL2`, which an envelope-only class does not have. -/
theorem continuous_Jeps_fibre_of_envBound {ε q0 S : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    {g : MixedCoeffField d d} (h : EnvBound q0 S g) (k : LatticeVec d)
    (hcont : Continuous (g k)) : Continuous (fun η => Jeps ε g k η) := by
  have hth : Continuous (thetaepsHeat ε : EuclideanSpace ℝ (Fin d) → ℝ) := by
    unfold thetaepsHeat
    fun_prop
  -- the substituted form: all of the `η`-dependence sits on the datum
  have hsubst : ∀ η : EuclideanSpace ℝ (Fin d),
      (∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (η - ξ) : ℂ) * g k ξ)
        = ∫ w : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε w : ℂ) * g k (η - w) := by
    intro η
    have h1 := integral_sub_left_eq_self
      (fun ξ : EuclideanSpace ℝ (Fin d) => (thetaepsHeat ε (η - ξ) : ℂ) * g k ξ) volume η
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [sub_sub_cancel]
  have hinner : Continuous
      (fun η : EuclideanSpace ℝ (Fin d) =>
        ∫ w : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε w : ℂ) * g k (η - w)) := by
    refine continuous_of_dominated (bound := fun w : EuclideanSpace ℝ (Fin d) =>
      thetaepsHeat ε w * S) ?_ ?_ ?_ ?_
    · intro η
      exact ((Complex.continuous_ofReal.comp hth).mul
        (hcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · intro η
      filter_upwards with w
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (thetaepsHeat_nonneg hε _)]
      exact mul_le_mul_of_nonneg_left (h.norm_le hq0 k (η - w)) (thetaepsHeat_nonneg hε _)
    · exact (integrable_thetaepsHeat (n := d) hε).mul_const S
    · filter_upwards with w
      exact continuous_const.mul (hcont.comp (continuous_sub_right w))
  have heq : (fun η : EuclideanSpace ℝ (Fin d) => Jeps ε g k η)
      = fun η : EuclideanSpace ℝ (Fin d) => (Pieps ε k : ℂ)
          * ∫ w : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε w : ℂ) * g k (η - w) := by
    funext η
    rw [Jeps_apply, hsubst η]
  rw [heq]
  exact continuous_const.mul hinner

/-! ## Continuity of the regularized field in time -/

/-- **The density trace is continuous in time along the class.**

`densityTrace ε (c s) s ℓ = Ĵ_ε[c_s](ℓ, s·ℓ)` moves in `s` in *two* slots. The increment splits as

    Ĵ_ε[c_s − c_{s₀}](ℓ, s·ℓ) + [ Ĵ_ε[c_{s₀}](ℓ, s·ℓ) − Ĵ_ε[c_{s₀}](ℓ, s₀·ℓ) ] ,

the first `≤ L|s − s₀|` by `Limit.norm_Jeps_le_of_envBound` at `hlip` (which needs the additivity
of `Ĵ_ε`, i.e. `Limit.Jeps_sub_of_envBound`), the second `→ 0` by
`Limit.continuous_Jeps_fibre_of_envBound`. -/
theorem continuousOn_densityTrace_time {ε q0 S L t0 r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    {c : ℝ → MixedCoeffField d d} (hc : RegIterZero q0 S L t0 r c) (l : LatticeVec d) :
    ContinuousOn (fun s => densityTrace ε (c s) s l) (Set.Icc (t0 - r) (t0 + r)) := by
  intro s₀ hs₀
  have hpath : ContinuousOn (fun s : ℝ => s • latticeToEuclidean l) (Set.Icc (t0 - r) (t0 + r)) :=
    (continuous_id.smul continuous_const).continuousOn
  -- the second bracket
  have hbase : Filter.Tendsto (fun s : ℝ => Jeps ε (c s₀) l (s • latticeToEuclidean l))
      (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r)))
      (nhds (Jeps ε (c s₀) l (s₀ • latticeToEuclidean l))) :=
    ((continuous_Jeps_fibre_of_envBound hε hq0 (hc.henv s₀ hs₀) l
      (hc.hfib s₀ hs₀ l)).continuousAt).tendsto.comp (hpath s₀ hs₀)
  -- the first bracket
  have hdiffb : ∀ᶠ s in nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r)),
      ‖Jeps ε (c s) l (s • latticeToEuclidean l)
        - Jeps ε (c s₀) l (s • latticeToEuclidean l)‖ ≤ L * |s - s₀| := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsub := Jeps_sub_of_envBound hε hq0 (hc.henv s hs) (hc.henv s₀ hs₀)
      (hc.aemeas hs) (hc.aemeas hs₀) l (s • latticeToEuclidean l)
    rw [← hsub]
    exact norm_Jeps_le_of_envBound hε hq0 (hc.hlip s hs s₀ hs₀) l _
  have hzero : Filter.Tendsto (fun s : ℝ => L * |s - s₀|)
      (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r))) (nhds 0) := by
    have hcont : Filter.Tendsto (fun s : ℝ => L * |s - s₀|) (nhds s₀) (nhds (L * |s₀ - s₀|)) :=
      (continuous_const.mul ((continuous_id.sub continuous_const).abs)).continuousAt
    simpa using hcont.mono_left nhdsWithin_le_nhds
  have hdiff : Filter.Tendsto
      (fun s => Jeps ε (c s) l (s • latticeToEuclidean l)
        - Jeps ε (c s₀) l (s • latticeToEuclidean l))
      (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r))) (nhds 0) :=
    squeeze_zero_norm' hdiffb hzero
  have hsum := hdiff.add hbase
  rw [zero_add] at hsum
  have hcongr : ∀ s : ℝ, Jeps ε (c s) l (s • latticeToEuclidean l)
        - Jeps ε (c s₀) l (s • latticeToEuclidean l)
        + Jeps ε (c s₀) l (s • latticeToEuclidean l)
      = densityTrace ε (c s) s l := by
    intro s
    rw [densityTrace_def]
    ring
  have hres : Filter.Tendsto (fun s => densityTrace ε (c s) s l)
      (nhdsWithin s₀ (Set.Icc (t0 - r) (t0 + r))) (nhds (densityTrace ε (c s₀) s₀ l)) := by
    rw [densityTrace_def]
    exact hsum.congr hcongr
  exact hres

/-- **The regularized field coefficient is continuous in time along the class.** The mode and
component prefactors `−i·ℓ_j·Ŵ(ℓ)` are constants. -/
theorem continuousOn_fieldCoeff_time {ε q0 S L t0 r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (W : LatticeVec d → ℂ) {c : ℝ → MixedCoeffField d d} (hc : RegIterZero q0 S L t0 r c)
    (l : LatticeVec d) (j : Fin d) :
    ContinuousOn (fun s => fieldCoeff ε W (c s) s l j) (Set.Icc (t0 - r) (t0 + r)) := by
  have heq : (fun s => fieldCoeff ε W (c s) s l j)
      = fun s => -Complex.I * ((l j : ℤ) : ℂ) * W l * densityTrace ε (c s) s l := by
    funext s
    rw [fieldCoeff_apply]
  rw [heq]
  exact continuousOn_const.mul (continuousOn_densityTrace_time hε hq0 hc l)

end

end Limit

end LandauDamping
