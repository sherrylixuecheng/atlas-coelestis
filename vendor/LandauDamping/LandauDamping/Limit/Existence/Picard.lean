import LandauDamping.Limit.Existence.Continuity

/-!
# P20 Layer D — the Duhamel map preserves the iterate class

Blueprint items 22 and 23. The three fields of `Limit.RegIterZero` are re-established at
`Limit.duhamelMapZero`, under one smallness condition on the horizon:

* `henv` — from the ball estimate `Limit.envBound_regProfileRhsZero` and
  `intervalIntegral.norm_integral_le_of_norm_le_const`, with the bracket weight moved **inside** the
  time integral (it is a constant there), so the envelope of the integral is `|t|` times the
  envelope of the integrand;
* `hlip` — from the same bound and `intervalIntegral.integral_interval_sub_left`: the increment of a
  Duhamel integral over `[t', t]` is bounded by `C_rhs·|t − t'|`, so the **output is Lipschitz in
  time with constant `C_rhs` whatever the input's `L` was**. That is why the class's `L` can be
  chosen equal to `C_rhs` once and for all;
* `hfib` — from `MeasureTheory.continuous_of_dominated_interval` at the constant dominator `C_rhs`,
  with the fibrewise continuity of the integrand supplied by
  `Limit.continuous_regProfileRhsZero_fibre`.

The smallness condition is `S_in + r·C_rhs(T)(S) ≤ S`, i.e. the ball of radius `S` is preserved for
a short enough **elapsed** time `r`. It is a genuine restriction because `C_rhs` is **quadratic** in
`S` (`Limit/Existence/Rhs.lean`), which is the pointwise counterpart of
`Limit.xlowNorm_regProfileRhs_le`'s quadratic right-hand side.

## The two roles of a time, separated

⚠ **Base-time generalization (P20a Part A, GATE P20a-A branch (A-i)), disclosed.** The landed
statements used one parameter `T` for two roles that coincide only at base time `0`:

* **absolute** — the shear's envelope constants (`Limit.rhsEnvConst … T …`,
  `Limit.rhsLipEnvConst … T …`) grow with `|t|` because `eq:reg-profile` is non-autonomous through
  the shear `η − s·ℓ`. Those keep `T`, tied to the window by `hwin : |t0| + r ≤ T`.
* **elapsed** — the Duhamel integral contributes `C·|t − t0| ≤ C·r`. Every *factor* multiplying a
  constant becomes the window radius `r`.

Collapsing the two would make the elapsed time inside `[t0 − r, t0 + r]` as large as `2r`, forcing
the base point back near `0` and buying nothing (blueprint §0.1). Every landed statement is the
present one at `(t0, r, T) := (0, T, T)`, so no fidelity verdict changes.

The landed helpers `uIoc_zero_subset_Icc` / `uIcc_zero_subset_Icc` are **retired**: they are
`Limit.uIoc_subset_window` / `Limit.uIcc_subset_window` (in `Limit/Existence/Class.lean`) at
`(t0, r) := (0, T)`, and naming both endpoints removes their four-way `le_total` case split.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every real base time `t0`, every `0 ≤ r`, every absolute
horizon `T` with `|t0| + r ≤ T`, every `W` with `C_W > 0` and `γ ≥ 1`.

## Source

`IntakeTex/P10_density_volterra_reduction_pedantic.tex`, `eq:P10-D-duhamel` (`:1694`), and
`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` (`:257–279`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Interval integrability of the Duhamel integrand -/

/-- **Blueprint item 23, discharged.** The integrand is continuous on a compact interval, hence
interval-integrable on `t0..t` for every `t` in the window. This is `Limit.profile_duhamel`'s `hint`
slot at the constructed iterate.

No **absolute** horizon is needed here: the hypothesis is membership of the window plus `0 ≤ r`.

Faithfulness: exact. -/
theorem intervalIntegrable_regProfileRhsZero {ε q0 S L t0 r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hr : 0 ≤ r) (W : LatticeVec d → ℂ) {c : ℝ → MixedCoeffField d d}
    (hc : RegIterZero q0 S L t0 r c) {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0 : ∀ m : LatticeVec d, Continuous (f0 0 m)) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) :
    IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c s) k η) volume t0 t :=
  ((continuousOn_regProfileRhsZero_time hε hq0 W hc hf0 k η).mono
    (uIcc_subset_window hr ht)).intervalIntegrable

/-! ## The envelope of a Duhamel integral -/

/-- **The weight passes inside the time integral**, because it is a constant there. This is the step
that makes the envelope of a Duhamel integral `|t − t0|` times the envelope of its integrand — the
pointwise substitute for Minkowski's integral inequality, which the `L²`-based route would need and
which Mathlib does not have.

Stated at a general base point `t0`, which is what
`intervalIntegral.norm_integral_le_of_norm_le_const` already delivers; the landed `t0 = 0` form then
rewrote `sub_zero`, so the generalization *removes* a step.

Faithfulness: exact. -/
theorem envBound_intervalIntegral {q0 B t0 t : ℝ} {F : ℝ → MixedCoeffField d d}
    (hbound : ∀ s ∈ Set.uIoc t0 t, EnvBound q0 B (F s))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ q0 * ‖∫ s in t0..t, F s k η‖ ≤ B * |t - t0| := by
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hwc : ‖((mixedBracket k η ^ q0 : ℝ) : ℂ)‖ = mixedBracket k η ^ q0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
  have hpull : ((mixedBracket k η ^ q0 : ℝ) : ℂ) * ∫ s in t0..t, F s k η
      = ∫ s in t0..t, ((mixedBracket k η ^ q0 : ℝ) : ℂ) * F s k η :=
    (intervalIntegral.integral_const_mul _ _).symm
  have hkey : ‖∫ s in t0..t, ((mixedBracket k η ^ q0 : ℝ) : ℂ) * F s k η‖ ≤ B * |t - t0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [norm_mul, hwc]
    exact hbound s hs k η
  calc mixedBracket k η ^ q0 * ‖∫ s in t0..t, F s k η‖
      = ‖((mixedBracket k η ^ q0 : ℝ) : ℂ) * ∫ s in t0..t, F s k η‖ := by
        rw [norm_mul, hwc]
    _ = ‖∫ s in t0..t, ((mixedBracket k η ^ q0 : ℝ) : ℂ) * F s k η‖ := by rw [hpull]
    _ ≤ B * |t - t0| := hkey

/-- The same bound for an increment `∫_{t'}^{t}`, which is what `hlip` needs.

Faithfulness: exact. -/
theorem envBound_intervalIntegral_sub {q0 B t0 : ℝ}
    {F : ℝ → MixedCoeffField d d} {t t' : ℝ}
    (hbound : ∀ s ∈ Set.uIoc t' t, EnvBound q0 B (F s))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hint : IntervalIntegrable (fun s => F s k η) volume t0 t)
    (hint' : IntervalIntegrable (fun s => F s k η) volume t0 t') :
    mixedBracket k η ^ q0
        * ‖(∫ s in t0..t, F s k η) - ∫ s in t0..t', F s k η‖ ≤ B * |t - t'| := by
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hwc : ‖((mixedBracket k η ^ q0 : ℝ) : ℂ)‖ = mixedBracket k η ^ q0 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
  have hsplit : (∫ s in t0..t, F s k η) - ∫ s in t0..t', F s k η
      = ∫ s in t'..t, F s k η :=
    intervalIntegral.integral_interval_sub_left hint hint'
  have hkey : ‖∫ s in t'..t, ((mixedBracket k η ^ q0 : ℝ) : ℂ) * F s k η‖ ≤ B * |t - t'| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [norm_mul, hwc]
    exact hbound s hs k η
  have hpull : ((mixedBracket k η ^ q0 : ℝ) : ℂ) * ∫ s in t'..t, F s k η
      = ∫ s in t'..t, ((mixedBracket k η ^ q0 : ℝ) : ℂ) * F s k η :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [hsplit]
  calc mixedBracket k η ^ q0 * ‖∫ s in t'..t, F s k η‖
      = ‖((mixedBracket k η ^ q0 : ℝ) : ℂ) * ∫ s in t'..t, F s k η‖ := by rw [norm_mul, hwc]
    _ = ‖∫ s in t'..t, ((mixedBracket k η ^ q0 : ℝ) : ℂ) * F s k η‖ := by rw [hpull]
    _ ≤ B * |t - t'| := hkey

/-! ## Item 22 — the Duhamel map preserves the class -/

/-- **Blueprint item 22, at `α = 0`: `Limit.duhamelMapZero` maps the iterate class to itself**, on
the window `[t0 − r, t0 + r]` about any base time.

Three sub-obligations, one per field of `Limit.RegIterZero`, under the single smallness condition

    S_in + C_rhs(T)(S)·r ≤ S ,

an **absolute** constant times an **elapsed** factor. It is a genuine restriction on `r` because
`C_rhs` is **quadratic** in `S`. The Lipschitz constant of the output is `C_rhs` regardless of the
input's, which is why `L := C_rhs` is a fixed point of the construction and the class can be stated
with one `L`.

The absolute hypothesis `hT : 0 ≤ T` of the landed statement disappears: it is derived from
`hwin : |t0| + r ≤ T` and `hr : 0 ≤ r`.

Faithfulness: exact. -/
theorem regIterZero_duhamelMapZero {ε q0 S L t0 r T Sin Sf0 C_W gamma : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hr : 0 ≤ r) (hwin : |t0| + r ≤ T) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hSf0 : 0 ≤ Sf0) (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    {c_in : MixedCoeffField d d} (hin : EnvBound q0 Sin c_in)
    (hincont : ∀ m : LatticeVec d, Continuous (c_in m))
    {c : ℝ → MixedCoeffField d d} (hc : RegIterZero q0 S L t0 r c)
    (hball : Sin + rhsEnvConst d hε q0 T C_W Sf0 S * r ≤ S)
    (hLip : rhsEnvConst d hε q0 T C_W Sf0 S ≤ L) :
    RegIterZero q0 S L t0 r (duhamelMapZero ε W f0 t0 c_in c) := by
  have hT : (0 : ℝ) ≤ T := le_trans (by linarith [abs_nonneg t0]) hwin
  have hS0 : (0 : ℝ) ≤ S := (hc.henv t0 (base_mem_window hr)).nonneg
  have hB0 : (0 : ℝ) ≤ rhsEnvConst d hε q0 T C_W Sf0 S :=
    rhsEnvConst_nonneg d hε hT hCW.le hSf0 hS0
  -- the integrand's envelope, uniformly on the window
  have hFb : ∀ s ∈ Set.Icc (t0 - r) (t0 + r),
      EnvBound q0 (rhsEnvConst d hε q0 T C_W Sf0 S) (regProfileRhsZero ε W f0 s (c s)) := by
    intro s hs
    exact envBound_regProfileRhsZero hε hq0 (abs_le_of_mem_window hwin hs) hSf0 hCW hgam W hW hf0
      (hc.henv s hs)
  refine ⟨?_, ?_, ?_⟩
  · -- `henv`
    intro t ht k η
    have helap : |t - t0| ≤ r := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [ht.1]
      · linarith [ht.2]
    have hint := envBound_intervalIntegral
      (F := fun s => regProfileRhsZero ε W f0 s (c s))
      (fun s hs => hFb s (uIoc_subset_window hr ht hs)) k η
    have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
      Real.rpow_nonneg (mixedBracket_nonneg _ _) _
    have hval : duhamelMapZero ε W f0 t0 c_in c t k η
        = c_in k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η := rfl
    have hmono : rhsEnvConst d hε q0 T C_W Sf0 S * |t - t0|
        ≤ rhsEnvConst d hε q0 T C_W Sf0 S * r := mul_le_mul_of_nonneg_left helap hB0
    rw [hval]
    calc mixedBracket k η ^ q0
          * ‖c_in k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η‖
        ≤ mixedBracket k η ^ q0 * ‖c_in k η‖
            + mixedBracket k η ^ q0
                * ‖∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η‖ := by
          have htri := norm_add_le (c_in k η)
            (∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η)
          nlinarith [mul_le_mul_of_nonneg_left htri hw0]
      _ ≤ Sin + rhsEnvConst d hε q0 T C_W Sf0 S * |t - t0| := add_le_add (hin k η) hint
      _ ≤ Sin + rhsEnvConst d hε q0 T C_W Sf0 S * r := by linarith
      _ ≤ S := hball
  · -- `hlip`
    intro t ht t' ht' k η
    have hsub : Set.uIoc t' t ⊆ Set.Icc (t0 - r) (t0 + r) :=
      le_trans (Set.Ioc_subset_Icc_self) (Set.uIcc_subset_Icc ht' ht)
    have hint := envBound_intervalIntegral_sub
      (F := fun s => regProfileRhsZero ε W f0 s (c s))
      (fun s hs => hFb s (hsub hs)) k η
      (intervalIntegrable_regProfileRhsZero hε hq0 hr W hc hf0cont k η ht)
      (intervalIntegrable_regProfileRhsZero hε hq0 hr W hc hf0cont k η ht')
    have hval : (duhamelMapZero ε W f0 t0 c_in c t - duhamelMapZero ε W f0 t0 c_in c t') k η
        = (∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η)
          - ∫ s in t0..t', regProfileRhsZero ε W f0 s (c s) k η := by
      have h1 : (duhamelMapZero ε W f0 t0 c_in c t - duhamelMapZero ε W f0 t0 c_in c t') k η
          = duhamelMapZero ε W f0 t0 c_in c t k η - duhamelMapZero ε W f0 t0 c_in c t' k η := rfl
      rw [h1, duhamelMapZero_apply, duhamelMapZero_apply]
      ring
    rw [hval]
    refine le_trans hint ?_
    exact mul_le_mul_of_nonneg_right hLip (abs_nonneg _)
  · -- `hfib`
    intro t ht k
    have hmeasSet : MeasurableSet (Set.uIoc t0 t) := measurableSet_uIoc
    have hval : duhamelMapZero ε W f0 t0 c_in c t k
        = fun η => c_in k η
            + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η := rfl
    rw [hval]
    refine (hincont k).add ?_
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun _ : ℝ => rhsEnvConst d hε q0 T C_W Sf0 S) ?_ ?_ ?_ ?_
    · intro η
      refine ContinuousOn.aestronglyMeasurable ?_ hmeasSet
      exact (continuousOn_regProfileRhsZero_time hε hq0 W hc hf0cont k η).mono
        (uIoc_subset_window hr ht)
    · intro η
      filter_upwards with s hs
      exact (hFb s (uIoc_subset_window hr ht hs)).norm_le hq0 k η
    · exact intervalIntegrable_const
    · filter_upwards with s hs
      exact continuous_regProfileRhsZero_fibre hε W s hf0cont (c s)
        (hc.hfib s (uIoc_subset_window hr ht hs)) k

end

end Limit

end LandauDamping
