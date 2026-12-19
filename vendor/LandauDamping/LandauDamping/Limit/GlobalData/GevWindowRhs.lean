import LandauDamping.Limit.Existence.Gevrey.ClosureGlobal
import LandauDamping.Limit.GlobalData.GevWindow

/-!
# P23 Layer J — the window-uniform Gevrey envelope of `eq:reg-profile`'s **vector field**

`Limit.energy_inequality_of_solution` (`Limit/GlobalData/Energy.lean`), which is
`LandauDamping.GlobalData09.energy`'s only supplier, takes its Gevrey slot in a two-conjunct form:
**one** radius `lam'` and **one** constant `G` bounding, on a whole window `Set.Icc 0 T`, both the
solution `S.a t α` *and* the right-hand side `Limit.regProfileRhs ε W S.f0 t (S.a t) α`. P23 item
G2 (`Limit.gevWindow_of_solution`) supplies the first conjunct only, and **no declaration in the
tree supplies the second** — verified by grep: the shape occurs exactly twice, both times as a
binder of `Limit/GlobalData/Energy.lean`.

This module supplies the pair. It is the enabler P23 Layer J needs and that the blueprint's item
list does not name; without it item J3 cannot inhabit `GlobalData09` at all.

## Why it is not simply `gevBound_regProfileRhs_of_envBound` applied pointwise

`Limit.gevBound_regProfileRhs_of_envBound` produces, at one time `t` with `|t| ≤ T`, the constant
`Limit.gevRhsConst … (B 0) (gevGradConst … (∑ i, α i) Gf0) B α`, where `B` is the *horizon-graded*
budget `Limit.barrierHi … (glueIndex t) ·`. That constant moves with `t` through the covering
index and with `α` through the multi-index — so it is a `∀ t, ∃ G`, which is precisely the shape
`AGENTS.md`'s constants-uniform-by-type rule forbids and which the energy identity cannot
integrate.

Both dependencies are **finite**, which is what makes a uniform constant exist with no monotonicity
input at all:

* the covering index `Limit.glueIndex t = ⌈|t|⌉₊` ranges over `Finset.range (⌈T⌉₊ + 1)` on the
  window — the same observation `Limit.gevWindowConst` runs on;
* the multi-index ranges over the finite `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`.

So `Limit.rhsWindowConst` is a `Finset.sup'` over the product of the two, taken at the window's
right endpoint `T` in `gevRhsConst`'s own horizon slot — which is a *fixed* slot here, not a
moving one, because `gevBound_regProfileRhs_of_envBound` asks only for `|t| ≤ T`. **No
monotonicity of `Limit.barrierHi` in the horizon is used, and none is landed**
(`DEC-P22-layerA-gevrey-constant-graded`).

## The radius

`lam' := Limit.gevUpgradeRadius P (max T 0)`, chosen once for the window exactly as in
`Limit.gevWindow_of_solution`, and admissible for both conjuncts because neither `hgrad`'s
constraint `0 ≤ lam' < P.lam1` nor `gevBound_regProfileRhs_of_envBound`'s mentions the time.

## Interval and regime

Every real `T`, on `Set.Icc (0 : ℝ) T` (vacuous for `T < 0`); the truncated range
`multiIndexLeDeg d ⌊P.m⌋`; the Gevrey exponent `P.s`; `0 < ε`, `(d : ℝ) < q₀`, `0 < C_W`,
`γ ≥ 1` and `ass:P00-potential`'s decay.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:reg-profile` (`:112`), for the vector
field whose envelope this is; `IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`,
`eq:P09-E` (`:401`), for the identity that consumes it.

## Main theorems

* `rhsWindowConst`, `rhsWindowConst_nonneg`, `le_rhsWindowConst` — the window constant and its two
  facts.
* `gevWindowRhs_of_solution` — the two-conjunct window-uniform envelope,
  `Limit.energy_inequality_of_solution`'s `hgev` slot.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The truncated multi-index range is nonempty — it contains `0`. Named so that
`Limit.rhsWindowConst` can be a `Finset.sup'` over it.

Faithfulness: exact (helper; no source label). -/
theorem nonempty_multiIndexLeDeg (d : ℕ) (P : LDParameters d) :
    (multiIndexLeDeg d (Nat.floor P.m)).Nonempty :=
  ⟨0, GevData.zero_mem_range P⟩

/-! ## The window constant for the vector field -/

/-- **The window-uniform Gevrey constant of `eq:reg-profile`'s vector field**: the largest of
`Limit.gevRhsConst`'s values over the finitely many covering indices `Finset.range (⌈T⌉₊ + 1)` that
`Set.Icc 0 T` can produce and the finitely many multi-indices of the truncated range, each read at
the window's right endpoint `T` in the horizon slot.

Faithfulness: exact (a definition; no source label). -/
def rhsWindowConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (P : LDParameters d)
    (lam' q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ) (Gf0 T : ℝ) : ℝ :=
  (Finset.range (Nat.ceil T + 1)).sup' (nonempty_range_ceil_succ T)
    (fun n : ℕ => (multiIndexLeDeg d (Nat.floor P.m)).sup' (nonempty_multiIndexLeDeg d P)
      (fun α : Fin d → ℕ => gevRhsConst d hε lam' P.s T C_W
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) 0)
        (gevGradConst P.s P.lam1 lam' (∑ i, α i) Gf0)
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ)) α))

/-- **Every covering index below `⌈T⌉₊` and every multi-index of the truncated range is
dominated** — the defining property of `Limit.rhsWindowConst`.

Faithfulness: exact (helper; no source label). -/
theorem le_rhsWindowConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (P : LDParameters d)
    (lam' q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ) (Gf0 T : ℝ) {n : ℕ} (hn : n ≤ Nat.ceil T)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    gevRhsConst d hε lam' P.s T C_W
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) 0)
        (gevGradConst P.s P.lam1 lam' (∑ i, α i) Gf0)
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ)) α
      ≤ rhsWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 T := by
  rw [rhsWindowConst]
  refine le_trans ?_ (Finset.le_sup'
    (f := fun m : ℕ => (multiIndexLeDeg d (Nat.floor P.m)).sup' (nonempty_multiIndexLeDeg d P)
      (fun β : Fin d → ℕ => gevRhsConst d hε lam' P.s T C_W
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (m : ℝ) 0)
        (gevGradConst P.s P.lam1 lam' (∑ i, β i) Gf0)
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (m : ℝ)) β))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  exact Finset.le_sup'
    (f := fun β : Fin d → ℕ => gevRhsConst d hε lam' P.s T C_W
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) 0)
      (gevGradConst P.s P.lam1 lam' (∑ i, β i) Gf0)
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ)) β) hα

/-- **The window constant of the vector field is nonnegative** — the positivity lemma the house
style asks of every named constant. It is `Limit.gevRhsConst_nonneg` at the index `(0, 0)`, carried
up by `Limit.le_rhsWindowConst`.

Faithfulness: exact (helper; no source label). -/
theorem rhsWindowConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (P : LDParameters d)
    {lam' q0 C_W gamma Nin : ℝ} {Sf0 Sin : ℕ → ℝ} {Gf0 T : ℝ} (hT : 0 ≤ T) (hCW : 0 ≤ C_W)
    (hGf0 : 0 ≤ Gf0) (hs : 0 < P.s) (hlt : lam' < P.lam1) :
    0 ≤ rhsWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 T := by
  have hB : ∀ n : ℕ, (0 : ℝ) ≤ barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((0 : ℕ) : ℝ) n :=
    fun n => barrierHiConst_nonneg d hε q0 ((0 : ℕ) : ℝ) C_W _ Sf0 Sin n
  have hgrad : (0 : ℝ) ≤ gevGradConst P.s P.lam1 lam' (∑ i, (0 : Fin d → ℕ) i) Gf0 :=
    gevGradConst_nonneg hs hlt hGf0 _
  have hzero : (0 : ℝ) ≤ gevRhsConst d hε lam' P.s T C_W
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((0 : ℕ) : ℝ) 0)
      (gevGradConst P.s P.lam1 lam' (∑ i, (0 : Fin d → ℕ) i) Gf0)
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((0 : ℕ) : ℝ)) 0 :=
    gevRhsConst_nonneg d hε hT hCW (hB 0) hgrad hB 0
  exact le_trans hzero (le_rhsWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 T
    (Nat.zero_le _) (GevData.zero_mem_range P))

/-! ## The two-conjunct window-uniform envelope -/

/-- **One Gevrey radius and one Gevrey constant for the solution AND its vector field, on a whole
time window.**

This is `Limit.energy_inequality_of_solution`'s `hgev` slot, character for character, and hence
`LandauDamping.GlobalData09.energy`'s enabling hypothesis at the constructed solution.

The first conjunct is `Limit.gevWindow_of_solution`'s content, reproved here at the *named* radius
`Limit.gevWindowRadius P` because the shared constant `max` has to be built against a radius both
conjuncts are stated at — that theorem hides its radius behind an `∃`. The conclusion records the
**radius gap** `lam P 0 < lam'`, not merely `0 < lam'`: that gap is what
`Limit/GlobalData/EnergyDeriv.lean`'s majorants spend now that the envelope and the weight share
the exponent `P.s` (`MATH-MAIN-same-exponent`).

The second conjunct is `Limit.gevBound_regProfileRhs_of_envBound` at the same radius, dominated by
`Limit.rhsWindowConst`. **The solution's own Gevrey envelope is not an input to it**: the vector
field's envelope runs on the *polynomial* envelope `henv` plus the fixed equilibrium's gradient
envelope `GD.hf0gev`, which is what makes the whole Tier-3 chain affine rather than a fixed point.

⚠ `hSf0` is what lets the conclusion be stated at `S.f0`, the spelling `Energy.lean` uses, rather
than at the class's `f0`.

Interval and regime: every real `T`, on `Set.Icc (0 : ℝ) T` (vacuous for `T < 0`); the truncated
range `multiIndexLeDeg d ⌊P.m⌋`; the Gevrey exponent `P.s`.

Faithfulness: exact — the radius and the constant are bound **outside** the window quantifier
(`∃ lam' G, … ∀ t ∈ Icc 0 T`, never `∀ t, ∃ G`). -/
theorem gevWindowRhs_of_solution (P : LDParameters d) {ε q0 C_W gamma Nin Gf0 Gin : ℝ}
    {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (_D : MomentData d q0 Sf0 Sin f0 f_in)
    (GD : GevData d P Gf0 Gin f0 f_in) (S : RegProfileSolution P ε W) (hSf0 : S.f0 = f0)
    (henv : ∀ (t : ℝ) (β : Fin d → ℕ),
      EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ) (∑ i, β i))
        (S.a t β))
    (hgrad : ∀ lam' : ℝ, 0 ≤ lam' → lam' < P.lam1 → ∀ tau ∈ Set.Ici (0 : ℝ),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s
          (gevFamilyConst d hε P lam' ((glueIndex tau : ℕ) : ℝ) C_W
            (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau
            (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ))) (S.a tau α)) :
    ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)
          ∧ GevBound lam' P.s G (regProfileRhs ε W S.f0 t (S.a t) α) := by
  intro T
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hlt : gevWindowRadius P < P.lam1 := gevWindowRadius_lt_lam1 P
  have hlampos : (0 : ℝ) < gevWindowRadius P := gevWindowRadius_pos P
  set lam' : ℝ := gevWindowRadius P with hlamdef
  refine ⟨lam',
    max (gevWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 Gin T)
      (rhsWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 T),
    lam_zero_lt_gevWindowRadius P, ?_⟩
  intro t ht α hα
  have habs : |t| ≤ T := by
    rw [abs_of_nonneg ht.1]
    exact ht.2
  have hidx : glueIndex t ≤ Nat.ceil T := Nat.ceil_mono habs
  have hB : ∀ n : ℕ,
      (0 : ℝ) ≤ barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ) n :=
    fun n => barrierHiConst_nonneg d hε q0 ((glueIndex t : ℕ) : ℝ) C_W _ Sf0 Sin n
  have hBmono : Monotone (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ)) :=
    barrierHiConst_monotone d hε q0 ((glueIndex t : ℕ) : ℝ) C_W _ Sf0 Sin
  constructor
  · -- the solution's own envelope, dominated by `Limit.gevWindowConst`
    refine ((hgrad lam' hlampos.le hlt t ht.1 α hα).mono ?_).mono (le_max_left _ _)
    calc gevFamilyConst d hε P lam' ((glueIndex t : ℕ) : ℝ) C_W
          (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ) 0) Gf0 Gin t
          (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ))
        ≤ gevFamilyConst d hε P lam' ((glueIndex t : ℕ) : ℝ) C_W
          (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ) 0) Gf0 Gin T
          (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ)) :=
          gevFamilyConst_mono_time d hε P (Nat.cast_nonneg _) hCW.le (hB 0) GD.Gf0_nonneg hs0 hlt
            hB (by rw [abs_of_nonneg (le_trans ht.1 ht.2)]; exact habs)
      _ ≤ gevWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 Gin T :=
          le_gevWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 Gin T hidx
  · -- the vector field's envelope, dominated by `Limit.rhsWindowConst`
    have hrhs := gevBound_regProfileRhs_of_envBound (d := d) (ε := ε) (q0 := q0) (T := T)
      (C_W := C_W) (gamma := gamma) (B := barrierHi d hε q0 C_W gamma Nin Sf0 Sin
        ((glueIndex t : ℕ) : ℝ))
      (W := W) (f0 := f0) (Pp := P) (Gf0 := Gf0) (Gin := Gin) (f_in := f_in)
      hε hq0 hCW hgam hW GD hBmono hB hlampos.le hlt (b := S.a t) (henv t) habs hα
    rw [hSf0]
    refine (hrhs.mono ?_).mono (le_max_right _ _)
    exact le_rhsWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 T hidx hα

end

end Limit

end LandauDamping
