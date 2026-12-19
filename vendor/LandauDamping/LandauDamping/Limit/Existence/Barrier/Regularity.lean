import LandauDamping.Limit.Existence.Barrier.ClosureLow
import LandauDamping.Limit.Existence.Continuation

/-!
# P20 barrier — the regularity a barrier solution needs, from its own Duhamel identity

`_formalization/p20_apriori_barrier.blueprint.md` §6, the enabling step between items 8 and 9.

Item 8 (`Limit.sq_mixedL2Norm_hasDerivAt_of_duhamel`) takes the **pointwise** time derivative

    d/ds (w s k η) |_{s=t}  =  R_ε[f⁰](t, w t)(k, η)

as a hypothesis, because the landed lemma that produces such a fact from a Duhamel identity,
`Limit.hasDerivAt_of_duhamel`, consumes a full `Limit.RegIterZero` class. This module supplies that
class — and hence the hypothesis — from the data the barrier's quantified `w` actually carries.

## What `hasDerivAt_of_duhamel` spends, measured

Its proof is `intervalIntegral.integral_hasDerivAt_right`, which needs exactly three things at the
point of differentiation: interval-integrability of the Duhamel integrand, a
`StronglyMeasurableAtFilter` at `𝓝 t`, and **continuity of the integrand at `t`**. The first is
GATE P20-C branch (C-i)'s second slot outright. The other two both come from
`Limit.continuousOn_regProfileRhsZero_time`, and *that* is where the class is spent: through
`Limit.continuousOn_fieldCoeff_time` and `Limit.RegIterZero.continuousOn_comp`, both of which need
the class's time-Lipschitz field `hlip` in addition to its fibre continuity `hfib`.

⚠ **C-i's two slots alone do not produce `hlip`, and the reason is structural rather than
incidental.** C-i's first slot gives continuity of the *fibre* `w t k` at each frozen `t`, not
continuity of `s ↦ w s k η` in `s`; the latter does follow from the Duhamel identity and C-i's
second slot, but only at a **frozen** `(k, η)`, while `continuousOn_regQuad_time` needs the moving
argument `s ↦ w s (k − ℓ) (η − s·ℓ)`, i.e. genuine joint continuity in `(s, η)`, and
`continuousOn_fieldCoeff_time` needs a modulus uniform in the velocity fibre. Neither is available
from a pointwise-in-`(k, η)` statement.

## What does produce it, at zero extra cost once an envelope is known

**One uniform envelope bound on the window is enough, and it produces the Lipschitz field for
free.** If `EnvBound q0 S (w s)` holds at every `s ∈ [−σ, σ]`, then item 1
(`Limit.envBound_mixedCoeffL2`, at `d < q₀`) puts every `w s` in `L²` with a uniform norm bound, and
item 4 (`Limit.envBound_regProfileRhsZero_of_mixedL2`) turns that into a *uniform* envelope on the
vector field along the curve. The Duhamel identity then reads the increment as an integral of a
field with a uniform envelope, and `Limit.envBound_intervalIntegral_sub` converts it into

    EnvBound q0 (L·|t − t'|) (w t − w t') ,    L := C_lin(ε, q₀, σ, C_W, γ, S_{f⁰}, √K·S, S) ,

which is `hlip` with the *same* constant that bounds the field. So the class is not an extra
assumption on top of the envelope: **an envelope bound uniform on the window, plus C-i's two slots,
is already a `Limit.RegIterZero` membership.** That is the content of
`Limit.regIterZero_of_duhamel`, and `Limit.hasDerivAt_of_duhamel_of_envBound` is its one-line
consequence.

⚠ **This does not make the barrier's `hbarrier` slot self-sufficient**, and the module says so
rather than leaving it to be discovered. `hbarrier` as landed
(`Limit.exists_global_regProfileRhsZeroSolution_of_barrier`, GATE P20-C branch (C-i)) quantifies
over a `w` with **no** envelope bound at all, and none is derivable: the least `S` with
`EnvBound q0 S (w t)` is a supremum of continuous functions of `t`, hence lower semicontinuous and
possibly `+∞`, and nothing in C-i's slots is uniform in `(k, η)`, so it may jump to `+∞` the instant
`t` leaves any interval on which it is known finite. See
`Limit/Existence/Barrier/Main.lean` and register entry `DEC-P20-barrier-local-boundedness`.

## Interval and regime

The two-sided window `[−σ, σ]` about the base time `0`, with `0 ≤ σ`; every `d`, every `0 < ε`,
every `q₀` with `(d : ℝ) < q₀` (item 1's threshold, `MATH-P20-barrier-q0-threshold`), every `W` with
`C_W > 0` and `γ ≥ 1`. The derivative statement is on the **open** window, as
`Limit.hasDerivAt_of_duhamel`'s is.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation` — the step at
which the source passes from the integral equation to the differential one. It carries no label of
its own, so this module has no `alignment:` row.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The envelope of the vector field along a curve with a uniform envelope -/

/-- **A curve with a uniform envelope on the window has a vector field with a uniform envelope on
the window**, at the *affine* constant of item 4.

This is items 1 and 4 composed at every time of the window at once, and it is the single estimate
that both `Limit.regIterZero_of_duhamel` below and the Grönwall of items 9–10 run on. The low-norm
budget `N := √K(d,q₀)·S` is item 1's own conclusion, so no `L²` datum is assumed beyond the
envelope.

Regime: every `d`, every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every `0 ≤ σ`, every `W` with
`C_W > 0` and `γ ≥ 1`. -/
theorem envBound_regProfileRhsZero_of_envBound {ε q0 Sf0 C_W gamma S σ : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    {w : ℝ → MixedCoeffField d d}
    (hcont : ∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k))
    (henv : ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) :
    ∀ t ∈ Set.Icc (-σ) σ,
      EnvBound q0
        (rhsEnvConstLin d hε q0 σ C_W gamma Sf0 (Real.sqrt (bracketMass d q0) * S) S)
        (regProfileRhsZero ε W f0 t (w t)) := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  intro t ht
  have htT : |t| ≤ σ := abs_le.mpr ⟨ht.1, ht.2⟩
  obtain ⟨hL2, hN⟩ := envBound_mixedCoeffL2 hq0 hd (hcont t ht) (henv t ht)
  exact envBound_regProfileRhsZero_of_mixedL2 hε hq0 htT hSf0 hCW hgam W hW hf0 (henv t ht)
    (fun k => (hcont t ht k).aestronglyMeasurable) hL2 hN

/-! ## The class, from the Duhamel identity plus one envelope -/

/-- **A Duhamel-from-`0` solution with GATE C(C-i)'s two slots and one uniform envelope bound on the
window is a `Limit.RegIterZero` member**, with the Lipschitz constant equal to the vector field's
own envelope constant.

The only field that is not immediate is `hlip`, and it is exactly the Duhamel identity read as an
increment: subtracting the identity at `t'` from the identity at `t` gives
`w t k η − w t' k η = ∫_{t'}^{t} R_ε[f⁰](s, w s)(k, η) ds`, and
`Limit.envBound_intervalIntegral_sub` — the pointwise substitute for Minkowski's integral
inequality — turns the uniform envelope of the integrand into `L·|t − t'|`.

⚠ **The class radius is `S`, not `S + 1`.** The landed continuation chain runs its class at the ball
radius `B + 1` because the Picard map lands there; here the class is being *read off* a solution
already known to have envelope `S`, so no room is needed.

Regime: as the module docstring. Faithfulness: exact (a bridge; no source label). -/
theorem regIterZero_of_duhamel {ε q0 Sf0 C_W gamma S σ : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    {c_in : MixedCoeffField d d} {w : ℝ → MixedCoeffField d d}
    (hcont : ∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k))
    (hint : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t)
    (hduh : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η)
    (henv : ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) :
    RegIterZero q0 S
      (rhsEnvConstLin d hε q0 σ C_W gamma Sf0 (Real.sqrt (bracketMass d q0) * S) S) 0 σ w := by
  have hrhs := envBound_regProfileRhsZero_of_envBound hε hd hSf0 hCW hgam W hW hf0 hcont henv
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact henv t (by rwa [window_zero] at ht)
  · intro t ht t' ht'
    rw [window_zero] at ht ht'
    intro k η
    have hsub : (w t - w t') k η
        = (∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η)
          - ∫ s in (0 : ℝ)..t', regProfileRhsZero ε W f0 s (w s) k η := by
      have hpt : (w t - w t') k η = w t k η - w t' k η := rfl
      rw [hpt, hduh t ht k η, hduh t' ht' k η]
      ring
    rw [hsub]
    refine envBound_intervalIntegral_sub (t0 := (0 : ℝ)) (fun s hs => hrhs s ?_) k η
      (hint t ht k η) (hint t' ht' k η)
    have hwin : Set.uIoc t' t ⊆ Set.Icc (0 - σ) (0 + σ) :=
      uIoc_sub_subset_window (by rw [window_zero]; exact ht) (by rw [window_zero]; exact ht')
    have := hwin hs
    rwa [window_zero] at this
  · intro t ht
    exact hcont t (by rwa [window_zero] at ht)

/-! ## The pointwise derivative item 8 asks for -/

/-- **Item 8's `hderiv` hypothesis, produced from GATE C(C-i)'s two slots plus one uniform envelope
bound.**

    d/ds (w s k η) |_{s=t}  =  R_ε[f⁰](t, w t)(k, η) ,    t ∈ (−σ, σ) .

`Limit.regIterZero_of_duhamel` followed by the landed `Limit.hasDerivAt_of_duhamel`. Nothing is
re-proved: the fundamental-theorem-of-calculus step and its two side conditions are the landed
lemma's, and what this adds is the observation that the class it consumes is *derivable* from the
solution's own envelope rather than having to be carried alongside it.

Interval and regime: the **open** window `(−σ, σ)`, as the landed lemma's; every `d`, every
`0 < ε`, every `q₀` with `(d : ℝ) < q₀`.

Faithfulness: exact — `Limit.RegProfileSolution.heqn` at `α = 0` on `(−σ, σ)`, exactly as
`Limit.hasDerivAt_of_duhamel`. -/
theorem hasDerivAt_of_duhamel_of_envBound {ε q0 Sf0 C_W gamma S σ : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (hσ : 0 ≤ σ) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    {c_in : MixedCoeffField d d} {w : ℝ → MixedCoeffField d d}
    (hcont : ∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k))
    (hint : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t)
    (hduh : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η)
    (henv : ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) :
    ∀ t ∈ Set.Ioo (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => w s k η) (regProfileRhsZero ε W f0 t (w t) k η) t := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hclass :=
    regIterZero_of_duhamel hε hd hSf0 hCW hgam W hW hf0 hcont hint hduh henv
  intro t ht k η
  exact hasDerivAt_of_duhamel hε hq0 hσ W hf0cont hclass hduh ht k η

/-! ## The uniform time modulus, and the endpoints of the window

A time-Lipschitz field, uniform in the frequency — the class's `hlip` field, taken as a bare
hypothesis rather than through the class (GATE P20-F branch (F-i); see the theorem's own
docstring) — is what carries an envelope bound proved on the **open** window across to its
endpoints, which is where the barrier's `Set.Icc (-σ) σ` conclusion needs it. -/

/-- **A bound valid at every interior time of the window is valid at every time of it.**

The barrier's differential machinery lives on the open window — item 8's `HasDerivAt` and the
Grönwall of items 9–10 both do — while `prop:P00-continuation`'s conclusion is on the closed one.
The gap is closed by a *uniform* time modulus: `⟨k,η⟩^{q₀}‖w t − w t'‖ ≤ L·|t − t'|` with `L`
independent of `(k, η)`, so a bound `C` holding on `(−σ, σ)` holds at `±σ` up to `L·δ` for every
`δ > 0`, hence holds.

The bound is taken at *every* interior time (not as a limit along a sequence), which is what makes
the proof `le_of_forall_pos_le_add` and nothing else.

⚠ **This statement was generalized in place at the graded layer (blueprint §10 item 20, GATE P20-F
branch (F-i), 2026-08-29), and the edit is disclosed here rather than only in the commit.** As
landed it took a whole `Limit.RegIterZero q0 S L 0 σ w` and spent **exactly one** of its three
fields — `hlip`, at a single line — so the class is replaced by that one hypothesis and the unused
implicit `{S}` disappears. The proof body is unchanged apart from the two window rewrites the class
spelling forced. The result is strictly more general: the graded barrier quantifies over an
arbitrary `w` carrying only the four `hbarrierHi` conjuncts and can build no class at all, while its
own graded modulus (`Limit.envBound_momentOf_sub_of_duhamel`) is exactly this hypothesis at a fixed
multi-index. The one landed call site
(`Limit.envBound_le_of_duhamel`, `Limit/Existence/Barrier/EnvGrowth.lean`) now passes
`hclass.hlip` through the `Limit.window_zero` rewrite it previously performed internally; nothing
else in either repository referenced this theorem.

Regime: every `0 < σ` (at `σ = 0` the open window is empty and there is nothing to extend from —
the hypothesis is then vacuous and the statement false in general, which is why `0 < σ` and not
`0 ≤ σ`). Faithfulness: exact (helper; no source label). -/
theorem envBound_of_envBound_interior {q0 L σ C : ℝ} {w : ℝ → MixedCoeffField d d}
    (hσ : 0 < σ) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Icc (-σ) σ, ∀ t' ∈ Set.Icc (-σ) σ,
      EnvBound q0 (L * |t - t'|) (w t - w t'))
    (hopen : ∀ t ∈ Set.Ioo (-σ) σ, EnvBound q0 C (w t)) :
    ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 C (w t) := by
  intro t ht k η
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- a nearby interior time, at distance at most `δ / (L + 1)`
  set r : ℝ := min (σ / 2) (δ / (L + 1)) with hrdef
  have hL1 : (0 : ℝ) < L + 1 := by linarith
  have hr0 : 0 < r := lt_min (by linarith) (by positivity)
  have hrσ : r ≤ σ / 2 := min_le_left _ _
  have hrδ : L * r ≤ δ := by
    have h1 : r ≤ δ / (L + 1) := min_le_right _ _
    have h2 : L * r ≤ L * (δ / (L + 1)) := mul_le_mul_of_nonneg_left h1 hL
    have h3 : L * (δ / (L + 1)) ≤ δ := by
      have hrw : L * (δ / (L + 1)) = L * δ / (L + 1) := by ring
      rw [hrw, div_le_iff₀ hL1]
      nlinarith
    linarith
  -- pick `t'` interior and within `r` of `t`
  obtain ⟨t', ht'I, ht'd⟩ : ∃ t' : ℝ, t' ∈ Set.Ioo (-σ) σ ∧ |t - t'| ≤ r := by
    rcases le_or_gt t 0 with hts | hts
    · refine ⟨t + r, ⟨by linarith [ht.1], by linarith [ht.2, hrσ]⟩, ?_⟩
      rw [show t - (t + r) = -r by ring, abs_neg, abs_of_pos hr0]
    · refine ⟨t - r, ⟨by linarith [ht.1, hrσ], by linarith [ht.2]⟩, ?_⟩
      rw [show t - (t - r) = r by ring, abs_of_pos hr0]
  have hlipt := hlip t ht t' (Set.Ioo_subset_Icc_self ht'I) k η
  have hsub : (w t - w t') k η = w t k η - w t' k η := rfl
  rw [hsub] at hlipt
  have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hbase := hopen t' ht'I k η
  have htri : mixedBracket k η ^ q0 * ‖w t k η‖
      ≤ mixedBracket k η ^ q0 * ‖w t' k η‖
        + mixedBracket k η ^ q0 * ‖w t k η - w t' k η‖ := by
    have hn : ‖w t k η‖ ≤ ‖w t' k η‖ + ‖w t k η - w t' k η‖ := by
      have hadd := norm_add_le (w t' k η) (w t k η - w t' k η)
      simpa using hadd
    have h4 := mul_le_mul_of_nonneg_left hn hw0
    rw [mul_add] at h4
    exact h4
  have hLr : L * |t - t'| ≤ L * r := mul_le_mul_of_nonneg_left ht'd hL
  linarith

end

end Limit

end LandauDamping
