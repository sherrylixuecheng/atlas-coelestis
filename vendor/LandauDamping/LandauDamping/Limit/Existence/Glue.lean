import LandauDamping.Limit.Existence.Uniqueness

/-!
# P20 Layer H — gluing an exhausting family of local solutions into a global one

Blueprint item 48's second half. A coherent family of solutions on the intervals `[−n, n]`, `n : ℕ`,
is glued into a **single** field solving `eq:reg-profile` at `α = 0` on all of `ℝ`.

## What this does and does not supply

This is the *assembly* half of continuation. It takes the family as a hypothesis and produces the
global object; it does not produce the family.

⚠ **The family is no longer a debt of the repository.** P20a Part C
(`Limit/Existence/Extend.lean`, `Limit/Existence/Continuation.lean`) constructs it —
`Limit.exists_family_regProfileRhsZeroSolution` — running the now base-time-general Picard
machinery (`Limit.duhamelMapZero ε W f0 t0 c_in`, `Limit.PicardSetup d ε q0 t0 r T …`) at base
times `±ρ` and stitching. `MATH-P20-basetime-picard` closed there. Consequently
`Limit.exists_global_regProfileRhsZeroSolution` below is the **assembly step**, not the packet's
headline; the headline is `Limit.exists_global_regProfileRhsZeroSolution_of_barrier`, which calls
it and carries only the barrier.

**No change of variables would have removed the need for that.** `eq:reg-profile` is non-autonomous
through the shear `η − t·l`, and `l` ranges over the summation, so no single translation of `η`
absorbs a translation of `t`; the equilibrium `f⁰` carries no time dependence to absorb it
either. Base-time generality had to be threaded through the definitions, and P20a Part A did that.

The global statement below is therefore **conditional on the family** — that is what makes it the
assembly step. GATE P20-A branch (A-i)'s a-priori bound stays hypothesized here and in
`Limit/Existence/Continuation.lean` alike (`MATH-P20-apriori-barrier`); the *family* half is
discharged one module downstream.

## Why gluing needs uniqueness

Coherence — that two members of the family agree where both are defined — is not automatic; it
is exactly what `Limit.duhamel_unique_long` supplies. `Limit.glue_coherent_of_unique` does that
derivation, so a caller with a family of Duhamel solutions gets the hypothesis for free. The
*long*-interval form is essential: `Limit.duhamel_unique` alone would restrict the comparison to
`θ = L(T)·T ≤ 1/2`, which is the restriction the first section below shows to be fatal.

## ⚠ The barrier is horizon-graded (GATE P20-A branch (A-i), 2026-08-28)

`Limit.glue_solves` always allowed the envelope constant to grow with the horizon
(`Sn : ℕ → ℝ`), and both of its call sites used to defeat that with `(Sn := fun _ => B)`. They no
longer do. `prop:P00-continuation` proves a bound whose constant **grows with the horizon** — the
`(1 + T)^N` in `lem:P00-field-bound`'s constant, and again through `∫_0^T b ≤ b̄T` — so a single
real `B` serving every horizon is a strictly stronger statement than the source's, and nothing in
the tree discharges it away from `W = 0`. The barrier is therefore a **monotone function**
`B : ℝ → ℝ` read at the horizon, and the glued field's conclusion is
`EnvBound q0 (B (glueIndex t)) (C t)` — graded through the covering horizon, exactly as `Ĝ` is in
`Limit/Existence/Gevrey/ClosureGlobalHi.lean`. See `MATH-P20-apriori-barrier` and
`DEC-P20-barrier-horizon-uniform`.

`Limit.glue_coherent_of_unique_graded` and `Limit.exists_global_regProfileRhsZeroSolution` are the
graded forms. The single-constant `Limit.glue_coherent_of_unique` and
`Limit.envBound_glue_of_barrier` are retained — the first as a one-line specialization of the
graded form, the second unchanged — because the **graded (`Hi`) and Gevrey layers still consume
them at one constant**; repairing those layers is a separate invocation and is carried by
`DEC-P20-barrier-horizon-uniform`. Neither is used by the order-`0` chain any more:
`Limit.glue_solves`' own second conjunct is now read at the graded constant, which is precisely
what `Limit.envBound_glue_of_barrier` used to supply.

**GATE P20-C branch (C-i) does not reach this file, and the reason is a naming coincidence worth
stating.** That gate adds fibre continuity and interval-integrability of the quantified `w` to the
*a-priori barrier* — the hypothesis quantified over **all** Duhamel-from-`0` solutions, which lives
in `Limit/Existence/Extend.lean` and `Limit/Existence/Continuation.lean`. The hypothesis named
`hbarrier` in this file is a different proposition with the same nickname: the *already-constructed*
family's per-member envelope bound `∀ n, ∀ t ∈ [−n, n], EnvBound q0 (B n) (c n t)`, which quantifies
over nothing and needs no regularity. The continuity and integrability of the family members are
carried here as their own separate hypotheses (`hcont`, `hint`) and always were
(`DEC-P20-barrier-regularity-hypotheses`).

## Interval and regime

All of `ℝ`, every `d`, fixed `ε > 0`.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## ⚠ Why the landed global headline had to be restated: the old hypothesis bundle was empty

The two declarations of this section prove, rather than assert, the finding of register entry
`MATH-P20a-global-headline-vacuous`. The landed `Limit.exists_global_regProfileRhsZeroSolution` and
`Limit.glue_coherent_of_unique` took

    P : ∀ n : ℕ, PicardSetup d ε q0 (n : ℝ) Sin Sf0 S C_W gamma W f0 c_in

— **one** setup per horizon, all sharing `Sin`, `Sf0`, `S`. In the present parameterization that is
`PicardSetup d ε q0 0 (n : ℝ) (n : ℝ) …`: base time `0`, window radius `n`, absolute horizon `n`.
`PicardSetup.hcontr` then reads `L(n)·n ≤ 1/2` with

    L(T) = Σ_ε(q0,T)·(C_W·S_{f⁰}) + Σ_ε(q0,T)·(C_W·S·(1+T)ε⁻¹)
             + Σ_ε(q0,T)·(C_W·(1+T)ε⁻¹·S) ,

and `Σ_ε(q0,T) = shearEnvConst d hε q0 T ≥ 1` whenever `1 ≤ d` (`Limit.one_le_shearEnvConst`), so

    (C_W·S_{f⁰} + C_W·S·ε⁻¹)·n ≤ 1/2   for every n : ℕ .

By the Archimedean property that forces `S_{f⁰} = 0` and `S = 0`, then `hball` forces `S_in = 0`,
and then the two envelope hypotheses force `c_in = 0` and `f⁰_0 = 0`. **The only instances were the
zero datum over the zero equilibrium** — precisely the two degeneracies
`Limit.exists_regProfileRhsZeroSolution_nondegenerate` was written to deny.

The repair is not to weaken the conclusion but to replace the setup *family* by the
base-point-uniform **step family** of `Limit.exists_picardSetup`: one step length `r` per absolute
horizon `T`, which is satisfiable at every datum, with the long-interval comparison done by
`Limit.duhamel_unique_long` instead of `Limit.duhamel_unique`.

⚠ **Deviation from the P20a blueprint's item B3, disclosed.** The blueprint wrote the replacement
hypothesis as `∃ r > 0, ∀ T, ∀ t0, |t0| + r ≤ T → …` — one step length for *all* horizons. That
shape is unsatisfiable for the same Archimedean reason (`L(T) → ∞` as `T → ∞`, so `L(T)·r ≤ 1/2`
fails for large `T` at any fixed `r > 0`), i.e. it would have reproduced the very defect being
repaired. The hypothesis used below is therefore the **horizon-graded** form `∀ T, ∃ r > 0, r ≤ 1,
∀ t0, …`, which is *weaker* — so the theorems below are correspondingly *stronger* than the
blueprint's — and which is exactly what `Limit.exists_picardSetup` produces. -/

/-- **The shear's envelope constant is at least `1`** in every dimension `d ≥ 1`, at every horizon.

`shearEnvConst = (√2)^{q0} · Λ_ε(q0,T) · d` and all three factors are `≥ 1`: the first because
`√2 ≥ 1` and `q0 ≥ 0`; the second because the zero mode always belongs to `Π_ε`'s support
(`Pieps ε 0 = 1`, as `latticeNorm 0 = 0 ≤ ε⁻¹`) and every summand `⟨ℓ, T·ℓ⟩^{q0}` is `≥ 1`; the
third because `1 ≤ d`.

This is the inequality that makes the vacuity of the landed bundle a theorem rather than an
estimate: no cancellation can hide behind the shear constant.

Faithfulness: exact (helper). -/
theorem one_le_shearEnvConst {ε : ℝ} (hε : 0 < ε) {q0 T : ℝ} (hq0 : 0 ≤ q0) (hd : 1 ≤ d) :
    1 ≤ shearEnvConst d hε q0 T := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 ^ q0 := Real.one_le_rpow hsqrt hq0
  have hmem : (0 : LatticeVec d) ∈ regModes (d := d) hε := by
    rw [mem_regModes_iff, Pieps_eq_one_of_le (by rw [latticeNorm_zero]; positivity)]
    norm_num
  have h2 : (1 : ℝ) ≤ regModeWeight (d := d) hε q0 T := by
    refine le_trans (one_le_mixedBracket_rpow hq0 (0 : LatticeVec d)
      (T • latticeToEuclidean (0 : LatticeVec d))) ?_
    rw [regModeWeight]
    exact Finset.single_le_sum (f := fun l => mixedBracket l (T • latticeToEuclidean l) ^ q0)
      (fun i _ => Real.rpow_nonneg (mixedBracket_nonneg _ _) _) hmem
  have h3 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  rw [shearEnvConst]
  have h12 : (1 : ℝ) ≤ Real.sqrt 2 ^ q0 * regModeWeight (d := d) hε q0 T := by nlinarith
  nlinarith

/-- **The landed global headline's hypothesis bundle is satisfiable only at the zero datum over the
zero equilibrium.**

A single setup at *every* natural horizon, with the same envelope data, forces
`S_{f⁰} = S = S_in = 0` and hence `c_in = 0` and `f⁰_0 = 0`. See the section docstring for the
mechanism; the only analytic input is `Limit.one_le_shearEnvConst`.

This is register entry `MATH-P20a-global-headline-vacuous`, as a theorem.

Faithfulness: exact (a degeneracy statement; no source label). -/
theorem picardSetup_all_horizons_degenerate {ε q0 Sin Sf0 S C_W gamma : ℝ}
    {W : LatticeVec d → ℂ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {c_in : MixedCoeffField d d} (hd : 1 ≤ d)
    (P : ∀ n : ℕ, PicardSetup d ε q0 0 (n : ℝ) (n : ℝ) Sin Sf0 S C_W gamma W f0 c_in) :
    Sf0 = 0 ∧ S = 0 ∧ Sin = 0 ∧ c_in = 0 ∧ f0 0 = 0 := by
  have hq0 : (0 : ℝ) ≤ q0 := (P 0).hq0
  have hCW : (0 : ℝ) < C_W := (P 0).hCW
  have hSf0 : (0 : ℝ) ≤ Sf0 := (P 0).hSf0
  have hS : (0 : ℝ) ≤ S := (P 0).hS
  have hEinv : (0 : ℝ) ≤ ε⁻¹ := inv_nonneg.mpr (P 0).hε.le
  have hCSf0 : (0 : ℝ) ≤ C_W * Sf0 := mul_nonneg hCW.le hSf0
  have hCSe : (0 : ℝ) ≤ C_W * S * ε⁻¹ := mul_nonneg (mul_nonneg hCW.le hS) hEinv
  -- the Archimedean device
  have harch : ∀ x : ℝ, 0 ≤ x → (∀ n : ℕ, x * (n : ℝ) ≤ 1 / 2) → x = 0 := by
    intro x hx hbd
    by_contra hne
    have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
    rw [div_lt_iff₀ hx0] at hn
    have h2 := hbd n
    nlinarith
  -- the contraction condition at horizon `n`, with the shear constant discarded downwards
  have hlow : ∀ n : ℕ, (C_W * Sf0 + C_W * S * ε⁻¹) * (n : ℝ) ≤ 1 / 2 := by
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1n : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith
    have hSig : (1 : ℝ) ≤ shearEnvConst d (P n).hε q0 (n : ℝ) :=
      one_le_shearEnvConst (P n).hε hq0 hd
    have hSig0 : (0 : ℝ) ≤ shearEnvConst d (P n).hε q0 (n : ℝ) := by linarith
    have hc := (P n).hcontr
    rw [rhsLipEnvConst] at hc
    have e1 : C_W * Sf0 ≤ shearEnvConst d (P n).hε q0 (n : ℝ) * (C_W * Sf0) :=
      le_mul_of_one_le_left hCSf0 hSig
    have e2' : C_W * S * ε⁻¹ ≤ C_W * S * ((1 + (n : ℝ)) * ε⁻¹) :=
      calc C_W * S * ε⁻¹ = C_W * S * ε⁻¹ * 1 := by ring
        _ ≤ C_W * S * ε⁻¹ * (1 + (n : ℝ)) := mul_le_mul_of_nonneg_left h1n hCSe
        _ = C_W * S * ((1 + (n : ℝ)) * ε⁻¹) := by ring
    have e2 : C_W * S * ε⁻¹
        ≤ shearEnvConst d (P n).hε q0 (n : ℝ) * (C_W * S * ((1 + (n : ℝ)) * ε⁻¹)) :=
      le_trans e2' (le_mul_of_one_le_left (le_trans hCSe e2') hSig)
    have e3 : (0 : ℝ)
        ≤ shearEnvConst d (P n).hε q0 (n : ℝ) * (C_W * ((1 + (n : ℝ)) * ε⁻¹ * S)) := by
      refine mul_nonneg hSig0 (mul_nonneg hCW.le (mul_nonneg (mul_nonneg ?_ hEinv) hS))
      linarith
    have esum : C_W * Sf0 + C_W * S * ε⁻¹
        ≤ shearEnvConst d (P n).hε q0 (n : ℝ) * (C_W * Sf0)
            + shearEnvConst d (P n).hε q0 (n : ℝ) * (C_W * S * ((1 + (n : ℝ)) * ε⁻¹))
            + shearEnvConst d (P n).hε q0 (n : ℝ) * (C_W * ((1 + (n : ℝ)) * ε⁻¹ * S)) := by
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right esum hn0) hc
  -- the equilibrium's envelope and the ball radius both die
  have hSf0z : Sf0 = 0 := by
    have h : C_W * Sf0 = 0 := by
      refine harch _ hCSf0 fun n => ?_
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hp : (0 : ℝ) ≤ C_W * S * ε⁻¹ * (n : ℝ) := mul_nonneg hCSe hn0
      have := hlow n
      nlinarith
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (ne_of_gt hCW)
    · exact h'
  have hSz : S = 0 := by
    have h : C_W * S * ε⁻¹ = 0 := by
      refine harch _ hCSe fun n => ?_
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hp : (0 : ℝ) ≤ C_W * Sf0 * (n : ℝ) := mul_nonneg hCSf0 hn0
      have := hlow n
      nlinarith
    have hEpos : (0 : ℝ) < ε⁻¹ := inv_pos.mpr (P 0).hε
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' (ne_of_gt hCW)
      · exact h''
    · exact absurd h' (ne_of_gt hEpos)
  subst hSf0z
  subst hSz
  -- the ball condition then kills the datum's envelope
  have hSinz : Sin = 0 := by
    have hb := (P 1).hball
    have hz : rhsEnvConst d (P 1).hε q0 ((1 : ℕ) : ℝ) C_W 0 0 = 0 := by
      simp [rhsEnvConst]
    rw [hz] at hb
    have hn := ((P 1).hin).nonneg
    nlinarith
  subst hSinz
  -- a zero envelope at nonnegative order is a zero field
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · funext k η
    have h := ((P 0).hin).norm_le hq0 k η
    have hz : ‖c_in k η‖ = 0 := le_antisymm h (norm_nonneg _)
    have hcz := norm_eq_zero.mp hz
    simp [hcz]
  · funext k η
    have h := ((P 0).hf0).norm_le (by linarith : (0 : ℝ) ≤ q0 + 1) k η
    have hz : ‖f0 0 k η‖ = 0 := le_antisymm h (norm_nonneg _)
    have hfz := norm_eq_zero.mp hz
    simp [hfz]

/-- **A step family uniform in the base time *and* in the datum radius** — the inhabitation witness
for the hypothesis bundle the horizon-graded barrier needs.

`Limit.exists_picardSetup`, read at each datum radius `S` and each absolute horizon `T`. Under a
horizon-graded barrier `B : ℝ → ℝ` the datum radius at horizon `n` is `B n`, and the coherence
argument compares two horizons, so a step family at *one* fixed radius no longer suffices: the
comparison of members `i ≤ j` runs at the larger radius `B j`, and `j` is unbounded. The radius is
therefore quantified, which costs nothing — `Limit.exists_picardSetup`'s own `Sin` is already a
free real constrained only by `0 ≤ Sin`.

`run_acceleration.md` §7's non-vacuity requirement, for the graded bundle.

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem exists_stepFamily_all_radii {ε q0 Sf0 C_W gamma : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hSf0 : 0 ≤ Sf0) (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) :
    ∀ S T : ℝ, 0 ≤ S → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ u_in : MixedCoeffField d d, EnvBound q0 S u_in →
        (∀ m : LatticeVec d, Continuous (u_in m)) →
          PicardSetup d ε q0 t0 r T S Sf0 (S + 1) C_W gamma W f0 u_in :=
  fun _S _T hS => exists_picardSetup hε hq0 hCW hgam W hW hf0 hSf0 hf0cont hS

/-- **The replacement hypothesis bundle is inhabited at every admissible datum** — which is what
makes the restatements below a repair rather than a re-labelling.

`Limit.exists_picardSetup`, read at each absolute horizon `T`. Contrast
`Limit.picardSetup_all_horizons_degenerate`: the landed bundle asked for one *setup* at every
horizon, which is impossible away from the zero datum; the step family asks for one *step length*
per horizon, which is exactly what the local theory produces. No hypothesis on the datum beyond a
barrier and fibrewise continuity, and no relation between `ε` and the datum.

`run_acceleration.md` §7's non-vacuity requirement, discharged for Part B.

⚠ **This is the fixed-radius form.** Under the horizon-graded barrier the datum radius moves with
the horizon, so the order-`0` chain consumes `Limit.exists_stepFamily_all_radii` instead; this
statement is retained verbatim because the graded (`Hi`) and Gevrey layers still call it at one
radius, and it is now that theorem read at `S := B` (`DEC-P20-barrier-horizon-uniform`).

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem exists_stepFamily {ε q0 B Sf0 C_W gamma : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hSf0 : 0 ≤ Sf0) (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) (hB : 0 ≤ B) :
    ∀ T : ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ u_in : MixedCoeffField d d, EnvBound q0 B u_in →
        (∀ m : LatticeVec d, Continuous (u_in m)) →
          PicardSetup d ε q0 t0 r T B Sf0 (B + 1) C_W gamma W f0 u_in :=
  fun T => exists_stepFamily_all_radii hε hq0 hCW hgam W hW hf0 hSf0 hf0cont B T hB

/-! ## The index and the glued field -/

/-- The horizon index of a time: the least `n : ℕ` with `|t| ≤ n`. -/
def glueIndex (t : ℝ) : ℕ := ⌈|t|⌉₊

theorem abs_le_glueIndex (t : ℝ) : |t| ≤ (glueIndex t : ℝ) := Nat.le_ceil _

/-- **The glued field.** At time `t`, read off the member of the family whose horizon just covers
`t`. -/
def glue (c : ℕ → ℝ → MixedCoeffField d d) (t : ℝ) : MixedCoeffField d d := c (glueIndex t) t

theorem glue_apply (c : ℕ → ℝ → MixedCoeffField d d) (t : ℝ) :
    glue c t = c (glueIndex t) t := rfl

/-- **Coherence transfers to the glue.** On any admissible index the glued field agrees with that
member of the family. -/
theorem glue_eq_of_le {c : ℕ → ℝ → MixedCoeffField d d}
    (hcoh : ∀ (m n : ℕ) (t : ℝ), |t| ≤ (m : ℝ) → |t| ≤ (n : ℝ) →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c m t k η = c n t k η)
    {n : ℕ} {t : ℝ} (ht : |t| ≤ (n : ℝ)) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    glue c t k η = c n t k η :=
  hcoh (glueIndex t) n t (abs_le_glueIndex t) ht k η

/-! ## The glued field solves the equation -/

/-- **Blueprint item 48, assembly half — the global solution at `α = 0`.**

A coherent family of solutions on `[−n, n]` glues to a single field on all of `ℝ` that

* takes the datum at `t = 0`;
* carries the family's envelope at every time (with the horizon's constant);
* has continuous velocity fibres at every time;
* satisfies `eq:reg-profile` at `α = 0`, as a genuine two-sided derivative, at **every** `t : ℝ`.

The derivative is obtained by `HasDerivAt.congr_of_eventuallyEq`: near `t` the glue coincides
with the member at horizon `⌈|t|⌉₊ + 1`, whose *open* interval of validity contains a
neighbourhood of `t`. Taking one more than the ceiling is what buys the strict inequality, and
hence the neighbourhood.

Faithfulness: weaker than `prop:P00-continuation` in two disclosed ways — the moment index is
restricted to `α = 0`, and the exhausting family is hypothesized rather than constructed
(`MATH-P20-basetime-picard`). -/
theorem glue_solves {ε q0 : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    {Sn : ℕ → ℝ} {c : ℕ → ℝ → MixedCoeffField d d}
    (hcoh : ∀ (m n : ℕ) (t : ℝ), |t| ≤ (m : ℝ) → |t| ≤ (n : ℝ) →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c m t k η = c n t k η)
    (hzero : ∀ n : ℕ, c n 0 = c_in)
    (henv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 (Sn n) (c n t))
    (hfib : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      Continuous (c n t k))
    (heqn : ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun s => c n s k η) (regProfileRhsZero ε W f0 t (c n t) k η) t) :
    glue c 0 = c_in
      ∧ (∀ t : ℝ, EnvBound q0 (Sn (glueIndex t)) (glue c t))
      ∧ (∀ (t : ℝ) (k : LatticeVec d), Continuous (glue c t k))
      ∧ ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
          HasDerivAt (fun s => glue c s k η) (regProfileRhsZero ε W f0 t (glue c t) k η) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [glue_apply]
    exact hzero _
  · intro t
    rw [glue_apply]
    exact henv _ t (abs_le.mp (abs_le_glueIndex t))
  · intro t k
    rw [glue_apply]
    exact hfib _ t (abs_le.mp (abs_le_glueIndex t)) k
  · intro t k η
    -- one past the ceiling, so that `t` is strictly interior
    set n : ℕ := glueIndex t + 1 with hn
    have hlt : |t| < (n : ℝ) := by
      have h1 : |t| ≤ (glueIndex t : ℝ) := abs_le_glueIndex t
      have h2 : ((glueIndex t : ℝ)) < (n : ℝ) := by
        rw [hn]
        push_cast
        linarith
      linarith
    -- the glue agrees with member `n` on the open set where `|s| < n`
    have hopen : IsOpen {s : ℝ | |s| < (n : ℝ)} :=
      isOpen_lt continuous_abs continuous_const
    have hev : ∀ᶠ s in nhds t, glue c s k η = c n s k η := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hlt) ?_
      intro s hs
      exact glue_eq_of_le hcoh (le_of_lt hs) k η
    have hbase : HasDerivAt (fun s => c n s k η)
        (regProfileRhsZero ε W f0 t (c n t) k η) t :=
      heqn n t (Set.mem_Ioo.mpr ⟨by linarith [abs_lt.mp hlt |>.1], (abs_lt.mp hlt).2⟩) k η
    have hval : regProfileRhsZero ε W f0 t (c n t) k η
        = regProfileRhsZero ε W f0 t (glue c t) k η := by
      have hfun : c n t = glue c t := by
        funext m ξ
        exact (glue_eq_of_le hcoh (le_of_lt hlt) m ξ).symm
      rw [hfun]
    rw [← hval]
    exact hbase.congr_of_eventuallyEq hev

/-- **The constant-constant case.** When the family's envelope constant does not grow with the
horizon, the glued solution carries **one** envelope bound for all time.

⚠ **This is *not* what `prop:P00-continuation` asserts**, and the docstring that said so has been
corrected (GATE P20-A, 2026-08-28). The source's constant grows with the horizon, so the
hypothesis here — one real `B` at every `n : ℕ` — is strictly stronger than anything the source
proves; see `MATH-P20-apriori-barrier` and `DEC-P20-barrier-horizon-uniform`.

The statement is retained, unchanged, only because the graded (`Hi`) and Gevrey layers still call
it at a single constant of their own (`Limit/Existence/Gevrey/FieldsGlobal.lean`). It is
**`Limit.glue_solves`' second conjunct at `Sn := fun _ => B`** and nothing more, which is why the
order-`0` chain no longer uses it: `Limit.exists_global_regProfileRhsZeroSolution` now reads that
conjunct directly, at the graded constant. -/
theorem envBound_glue_of_barrier {q0 B : ℝ} {c : ℕ → ℝ → MixedCoeffField d d}
    (henv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 B (c n t)) (t : ℝ) :
    EnvBound q0 B (glue c t) := by
  rw [glue_apply]
  exact henv _ t (abs_le.mp (abs_le_glueIndex t))

/-! ## Coherence from uniqueness -/

/-- **Coherence is not an extra assumption, at a horizon-graded barrier.** A family of
Duhamel-from-`0` solutions sharing a datum, with member `n` obeying the barrier at *its own*
horizon (`EnvBound q0 (B n)`), is automatically coherent, by `Limit.duhamel_unique_long` on the
smaller of the two intervals.

**How the grading enters.** `Limit.duhamel_unique_long` compares two solutions at **one** envelope
radius, so the comparison of members `i ≤ j` is run at the larger constant `B j`: member `i`'s
bound is raised to it by `Limit.EnvBound.mono` against `Monotone B`. The step family must therefore
be available at radius `B j` for every `j`, which is why `hstep` is indexed by the horizon instead
of fixed at one radius; `Limit.exists_stepFamily_all_radii` is its witness, at every datum.

⚠ **Restated (GATE P20-A branch (A-i), 2026-08-28), disclosed.** The landed statement fixed a
single real `B` for all horizons. That is strictly stronger than `prop:P00-continuation`, whose
constant grows with the horizon, and it is not what the source proves
(`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`). The single-constant form survives
as `Limit.glue_coherent_of_unique` below, which is this theorem at a constant `B`.

Faithfulness: exact. -/
theorem glue_coherent_of_unique_graded {ε q0 Sf0 C_W gamma : ℝ} {B : ℝ → ℝ}
    (hBmono : Monotone B) {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hstep : ∀ (i : ℕ) (T : ℝ), ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ u_in : MixedCoeffField d d, EnvBound q0 (B (i : ℝ)) u_in →
        (∀ m : LatticeVec d, Continuous (u_in m)) →
          PicardSetup d ε q0 t0 r T (B (i : ℝ)) Sf0 (B (i : ℝ) + 1) C_W gamma W f0 u_in)
    (hbar : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 (B (n : ℝ)) (c n t))
    (hcont : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      Continuous (c n t k))
    (hint : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c n s) k η) volume 0 t)
    (hduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        c n t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c n s) k η)
    (m n : ℕ) (t : ℝ) (htm : |t| ≤ (m : ℝ)) (htn : |t| ≤ (n : ℝ))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    c m t k η = c n t k η := by
  -- comparison at one horizon `j`, with the two members named in either order
  have hcmp : ∀ i j : ℕ, i ≤ j → ∀ u ∈ Set.Icc (-(i : ℝ)) (i : ℝ),
      ∀ (m' : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)), c i u m' ξ = c j u m' ξ := by
    intro i j hij
    have hcast : ((i : ℝ)) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    obtain ⟨rr, hrr0, hrr1, hfam⟩ := hstep j ((i : ℝ) + 1)
    have hsub : ∀ u ∈ Set.Icc (-(i : ℝ)) (i : ℝ), u ∈ Set.Icc (-(j : ℝ)) (j : ℝ) := by
      intro u hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine duhamel_unique_long hrr0 hfam (Nat.cast_nonneg i) (by linarith)
      (fun u hu => (hbar i u hu).mono (hBmono hcast))
      (fun u hu => hbar j u (hsub u hu))
      (hcont i) (fun u hu k' => hcont j u (hsub u hu) k')
      (hint i) (fun u hu => hint j u (hsub u hu))
      (hduh i) (fun u hu => hduh j u (hsub u hu))
  rcases le_total m n with hmn | hnm
  · exact hcmp m n hmn t (abs_le.mp htm) k η
  · exact (hcmp n m hnm t (abs_le.mp htn) k η).symm

/-- **Coherence at a single, horizon-uniform barrier** — `Limit.glue_coherent_of_unique_graded`
read at the constant function `fun _ => B`.

⚠ **Retained, not repaired.** A single real `B` serving every horizon is strictly stronger than
`prop:P00-continuation` (GATE P20-A; see the graded form above), so the order-`0` chain no longer
uses this shape. It is kept, with its statement unchanged, because the graded (`Hi`) and Gevrey
layers still consume it — `Limit/Existence/ContinuationHi.lean` and
`Limit/Existence/Gevrey/FieldsGlobal.lean` — and repairing those is a separate invocation
(`DEC-P20-barrier-horizon-uniform`).

⚠ **Restated (P20a Part B), disclosed.** The landed statement's hypothesis was
`P : ∀ n : ℕ, PicardSetup d ε q0 (n : ℝ) Sin Sf0 (Sn n) C_W gamma W f0 c_in`, which
`Limit.picardSetup_all_horizons_degenerate` shows is satisfiable only at the zero datum over the
zero equilibrium once `1 ≤ d` — so the landed theorem was vacuous
(`MATH-P20a-global-headline-vacuous`). It is replaced here by the **step family** `hstep`: for each
absolute horizon `T` a uniform step length `r ≤ 1` from which a `Limit.PicardSetup` is available at
*every* base point of `[−(T − r), T − r]` and at *every* admissible datum. That is precisely what
`Limit.exists_picardSetup` delivers, so the bundle now has instances at every datum. The graded
envelope `Sn` disappears: the step family fixes the ball radius at `B + 1` about the barrier `B`.

Faithfulness: exact. -/
theorem glue_coherent_of_unique {ε q0 B Sf0 C_W gamma : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hstep : ∀ T : ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ u_in : MixedCoeffField d d, EnvBound q0 B u_in →
        (∀ m : LatticeVec d, Continuous (u_in m)) →
          PicardSetup d ε q0 t0 r T B Sf0 (B + 1) C_W gamma W f0 u_in)
    (hbar : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 B (c n t))
    (hcont : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      Continuous (c n t k))
    (hint : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c n s) k η) volume 0 t)
    (hduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        c n t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c n s) k η)
    (m n : ℕ) (t : ℝ) (htm : |t| ≤ (m : ℝ)) (htn : |t| ≤ (n : ℝ))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    c m t k η = c n t k η :=
  glue_coherent_of_unique_graded (B := fun _ => B) monotone_const (fun _i T => hstep T)
    hbar hcont hint hduh m n t htm htn k η

/-! ## The headline -/

/-- **Blueprint item 49 at `α = 0` — global existence for `eq:reg-profile`, barrier-conditional.**

Given a **horizon-graded** barrier `B : ℝ → ℝ`, a local-existence step family uniform in the base
time and in the datum radius, and an exhausting family of Duhamel solutions with member `n` obeying
`B n`, there is a **single** field on all of `ℝ` that takes the datum, obeys `B (glueIndex t)` at
time `t`, has continuous velocity fibres, and satisfies `eq:reg-profile` at `α = 0` at every time as
a two-sided derivative.

Coherence is not assumed: it is derived from `Limit.duhamel_unique_long` inside the proof, through
`Limit.glue_coherent_of_unique_graded`.

⚠ **Restated (GATE P20-A branch (A-i), 2026-08-28), disclosed.** The landed statement bound one
real `B` before the horizon and concluded `∀ t, EnvBound q0 B (C t)` — a global-in-time invariant
ball, strictly stronger than `prop:P00-continuation`, whose constant grows with the horizon
(`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`). The conclusion is now read at the
covering horizon, `EnvBound q0 (B (glueIndex t)) (C t)`, which is what
`Limit.glue_solves`' own second conjunct delivers at `Sn := fun n => B n` — so the separate
`Limit.envBound_glue_of_barrier`, which this proof used to call after discarding that conjunct with
a `_`, is no longer needed here. `Limit.glueIndex t = ⌈|t|⌉₊`, so the constant is the barrier's
value at the least integer horizon covering `t`; `B |t|` is not available, because the family's
member is only known to obey the barrier at its own integer horizon.

⚠ **Restated (P20a Part B), disclosed.** See `Limit.glue_coherent_of_unique` above and
`Limit.picardSetup_all_horizons_degenerate`: the landed hypothesis
`P : ∀ n : ℕ, PicardSetup d ε q0 (n : ℝ) Sin Sf0 B C_W gamma W f0 c_in` was satisfiable only at the
zero datum over the zero equilibrium for `1 ≤ d`, so the landed theorem was vacuous. The step family
`hstep` that replaces it is exactly the output of `Limit.exists_picardSetup`, hence has instances at
every admissible datum.

⚠ **This is the assembly step, not the headline** (P20a blueprint item C10). The headline is
`Limit.exists_global_regProfileRhsZeroSolution_of_barrier`, which supplies the family from
`Limit.exists_family_regProfileRhsZeroSolution` and carries only the barrier.

Faithfulness: weaker than `prop:P00-continuation` in three disclosed ways — `α = 0` only
(`DEC-P20-moment-construction`), the exhausting family hypothesized rather than continued *in this
declaration* (P20a Part C constructs it, closing `MATH-P20-basetime-picard`), and the barrier
hypothesized rather than proved (`MATH-P20-apriori-barrier`, which is what GATE P20-A branch (A-i)
directed).
Additionally: the landed version of this theorem carried an **unsatisfiable** hypothesis bundle at
any nonzero datum (`Limit.picardSetup_all_horizons_degenerate`), and this restatement is the repair
(`MATH-P20a-global-headline-vacuous`). -/
theorem exists_global_regProfileRhsZeroSolution {ε q0 Sf0 C_W gamma : ℝ} {B : ℝ → ℝ}
    (hBmono : Monotone B) {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {c_in : MixedCoeffField d d} {c : ℕ → ℝ → MixedCoeffField d d}
    (hstep : ∀ S T : ℝ, 0 ≤ S → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ u_in : MixedCoeffField d d, EnvBound q0 S u_in →
        (∀ m : LatticeVec d, Continuous (u_in m)) →
          PicardSetup d ε q0 t0 r T S Sf0 (S + 1) C_W gamma W f0 u_in)
    (hbarrier : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 (B (n : ℝ)) (c n t))
    (hzero : ∀ n : ℕ, c n 0 = c_in)
    (hcont : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      Continuous (c n t k))
    (hint : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c n s) k η) volume 0 t)
    (hduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        c n t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c n s) k η)
    (heqn : ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun s => c n s k η) (regProfileRhsZero ε W f0 t (c n t) k η) t) :
    ∃ C : ℝ → MixedCoeffField d d,
      C 0 = c_in
        ∧ (∀ t : ℝ, EnvBound q0 (B (glueIndex t : ℝ)) (C t))
        ∧ (∀ (t : ℝ) (k : LatticeVec d), Continuous (C t k))
        ∧ ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => C s k η) (regProfileRhsZero ε W f0 t (C t) k η) t := by
  -- the step family at each horizon's own barrier radius
  have hstepN : ∀ (i : ℕ) (T : ℝ), ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ u_in : MixedCoeffField d d, EnvBound q0 (B (i : ℝ)) u_in →
        (∀ m : LatticeVec d, Continuous (u_in m)) →
          PicardSetup d ε q0 t0 r T (B (i : ℝ)) Sf0 (B (i : ℝ) + 1) C_W gamma W f0 u_in := by
    intro i T
    refine hstep (B (i : ℝ)) T ?_
    exact (hbarrier i 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg i), Nat.cast_nonneg i⟩).nonneg
  have hcoh : ∀ (m n : ℕ) (t : ℝ), |t| ≤ (m : ℝ) → |t| ≤ (n : ℝ) →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c m t k η = c n t k η :=
    fun m n t htm htn k η =>
      glue_coherent_of_unique_graded hBmono hstepN hbarrier hcont hint hduh m n t htm htn k η
  obtain ⟨h0, henvg, hfibg, heqg⟩ :=
    glue_solves (Sn := fun n => B (n : ℝ)) hcoh hzero hbarrier hcont heqn
  exact ⟨glue c, h0, henvg, hfibg, heqg⟩

end

end Limit

end LandauDamping
