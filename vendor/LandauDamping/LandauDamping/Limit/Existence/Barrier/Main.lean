import LandauDamping.Limit.Existence.Barrier.ConjSymmetry
import LandauDamping.Limit.Existence.Barrier.EnvGrowth
import LandauDamping.Limit.Existence.Uniqueness

/-!
# P20 barrier, item 11 — the a-priori barrier for `eq:reg-profile` at `α = 0`

`_formalization/p20_apriori_barrier.blueprint.md` §6 item 11, the packet headline: item 10
quantified over the horizon `σ` and over the solution `w`, in the shape
`Limit.exists_global_regProfileRhsZeroSolution_of_barrier`'s `hbarrier` slot asks for.

    ∀ σ ≥ 0, ∀ w,  (w has continuous velocity fibres on [−σ, σ])
                 → (w's right-hand side is interval-integrable from 0 on [−σ, σ])
                 → (w lies in the envelope space on [−σ, σ], with some constant)
                 → (w solves Duhamel from 0 on [−σ, σ] with datum c_in)
                 → ∀ t ∈ [−σ, σ], EnvBound q0 (B σ) (w t) ,

with `B σ = Limit.barrierConst d hε q0 σ C_W γ S_{f⁰} S_in N_in`, built from the datum alone.

## The third hypothesis, and why `hbarrier` now carries it (GATE P20-C branch (C-i′))

The third slot is **not** derivable from GATE P20-C branch (C-i)'s two, and the reason is
structural. Write

    Y(t)  =  sup_{k,η} ⟨k,η⟩^{q₀}‖w(t)(k,η)‖   ( = `Limit.envSup q0 (w t)` )

for the quantity the barrier bounds. Under C-i alone:

* `Y` is a supremum of functions continuous in `t` (the Duhamel identity plus C-i's second slot make
  each `t ↦ w(t)(k,η)` continuous), hence **lower** semicontinuous, hence `{t | Y ≤ M}` is closed —
  the half the blueprint's proposed continuous induction names;
* nothing makes `Y` **upper** semicontinuous or even locally finite. Both of C-i's slots are
  pointwise in `(k, η)` and supply no modulus uniform in the frequency, so `Y` may be `+∞` at every
  positive time, and a bound on `[0, t]` yields no bound on `[t, t + δ]`: the openness half of the
  induction has no input.

The missing ingredient — and, as measured, the *only* missing ingredient — is one **a-priori local
bound**: `∃ S, ∀ t ∈ [−σ, σ], EnvBound q0 S (w t)`, with `S` arbitrary and **absent from the
conclusion**. That is the Lean transcription of the source's standing `f_ε ∈ C([0,T]; X_*)`, i.e. of
the solution belonging to the Banach space the estimate is run in; `prop:P00-continuation` is a
*continuation criterion* for such a solution, not an existence statement for an arbitrary function
satisfying the integral identity.

**GATE P20-C was reopened on that finding (`DEC-P20-barrier-local-boundedness`) and decided in
favour of branch (C-i′), 2026-08-29: `hbarrier` gains this one existential slot and nothing else.**
It is weaker than the gate's own declined (C-ii) — *"add the whole class
`RegIterZero q0 (B σ + 1) …`"* — in three ways (an unspecified constant instead of `B σ + 1`; no
time-Lipschitz field; no coupling to the Picard ball radius), and it reads as the honest
continuation criterion rather than a bootstrap. The gate's "free at every call site" claim was then
verified by doing it and **held at all three**: each application of `hbarrier` in the order-`0`
chain has a `Limit.RegIterZero` in hand, whose `henv` field is this slot verbatim (at `S := B + 1`
inside `Limit.exists_duhamel_extend`, and at `S := B (n + 1)` inside
`Limit.exists_family_regProfileRhsZeroSolution`, where it is the member's own returned bound).

**So `Limit.barrier_regProfileRhsZero` fills
`Limit.exists_global_regProfileRhsZeroSolution_of_barrier`'s `hbarrier` slot exactly**, and
`Limit/Existence/Barrier/Unconditional.lean` composes the two into
`Limit.exists_global_regProfileRhsZeroSolution_unconditional`, an unconditional global existence
theorem for `eq:reg-profile` at `α = 0`.

⚠ **`Limit.regIterZero_of_duhamel` shows the slot is the *whole* of what was missing.** Given it,
the two remaining fields of `Limit.RegIterZero` — the time-Lipschitz field and fibre continuity —
are *derived*, not assumed: the Duhamel identity plus item 4's uniform envelope on the vector field
produce `hlip` with the same constant. So (C-i′) and (C-ii) differ only in what is written down,
not in what is available.

## What is **not** an extra hypothesis: conjugate symmetry of `w`

Item 7 (`lem:P00-L2`) needs the solution to be conjugate-symmetric, and the blueprint left open
(§5) whether that must be hypothesised on `w` or can be propagated from the datum. **It is
propagated here**, by `Limit.conjSymmetric_of_duhamel`: the reflected field `𝒞w` solves the same
Duhamel problem with the same datum — that is the equivariance of the vector field,
`Limit.regProfileRhsZero_conjRefl` — and `Limit.duhamel_unique_long` identifies the two. The only
conjugate-symmetry hypotheses that survive are on `Ŵ` and on the equilibrium and the datum, exactly
the ones `MATH-P08-Wreal` records and the blueprint's §7.3 point 2 predicts.

## Interval and regime

Every horizon `σ ≥ 0` (the degenerate `σ = 0` is genuine, not vacuous: there
`barrierConst = S_in` and the statement is the datum's own bound), every `d`, every `0 < ε`, every
`q₀` with `(d : ℝ) < q₀` (`MATH-P20-barrier-q0-threshold`), every `W` with `C_W > 0`, `γ ≥ 1` and
`Ŵ` conjugate-symmetric, every conjugate-symmetric equilibrium and datum. Nonvacuous: at `W = 0`,
`f⁰ = 0`, `c_in = 0` and `w ≡ 0` every hypothesis holds.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation` /
`eq:P00-continuation`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## Conjugation and the interval integral -/

/-- Conjugation preserves interval integrability: it is an `ℝ`-linear isometry of `ℂ`. -/
theorem intervalIntegrable_conj {f : ℝ → ℂ} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s => (starRingEnd ℂ) (f s)) volume a b := by
  refine ⟨?_, ?_⟩
  · exact (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp h.1
  · exact (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.integrable_comp h.2

/-- Conjugation commutes with the interval integral, for an integrable integrand. -/
theorem intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) :
    (∫ s in a..b, (starRingEnd ℂ) (f s)) = (starRingEnd ℂ) (∫ s in a..b, f s) :=
  (RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.intervalIntegral_comp_comm h

/-! ## Conjugate symmetry propagates from the datum to the solution -/

/-- **A Duhamel solution with a conjugate-symmetric datum is conjugate-symmetric**, given a
conjugate-symmetric potential and equilibrium and one a-priori envelope bound on the window.

This discharges the hypothesis the blueprint's §5 left open (*"whether conjugate symmetry of `w`
itself must be hypothesised or can be propagated from `c_in`"*) in favour of propagation, exactly as
that paragraph predicts: *"under (C-i)/(C-ii) it propagates through
`Limit.duhamel_unique_long`"*.

**The mechanism.** `Limit.regProfileRhsZero_conjRefl` says the vector field is *equivariant* for the
reflection `(𝒞c)(k,η) = conj(c(−k,−η))`. Hence `𝒞w` satisfies the same Duhamel identity — its datum
is `𝒞c_in = c_in` — with the same envelope (the bracket is even), the same fibre continuity and the
same interval integrability. `Limit.duhamel_unique_long` at the ball radius `S` and the absolute
horizon `σ + 1` then forces `w = 𝒞w`, which is conjugate symmetry.

Regime: every `0 ≤ σ`, every `d`, every `0 < ε`, every `0 ≤ q₀` — **no** `q₀ > d` here, the
threshold entering only through items 1 and 8 — every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ`
conjugate-symmetric.

Faithfulness: exact (a helper; no source label). The source obtains realness of the solution from
realness of the data without comment; here it is a theorem, at the cost of `MATH-P08-Wreal`'s
hypothesis on `Ŵ`. -/
theorem conjSymmetric_of_duhamel {ε q0 Sf0 S C_W gamma σ : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hσ : 0 ≤ σ) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) (hf0conj : conjRefl (f0 0) = f0 0)
    {c_in : MixedCoeffField d d} (hinconj : conjRefl c_in = c_in)
    {w : ℝ → MixedCoeffField d d}
    (hcont : ∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k))
    (hint : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t)
    (hduh : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η)
    (henv : ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) :
    ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      w t (-k) (-η) = conj (w t k η) := by
  have h0mem : (0 : ℝ) ∈ Set.Icc (-σ) σ := ⟨by linarith, hσ⟩
  have hS0 : (0 : ℝ) ≤ S := (henv 0 h0mem).nonneg
  -- the reflected field
  have hRw : ∀ (s : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      regProfileRhsZero ε W f0 s (conjRefl (w s)) k η
        = conj (regProfileRhsZero ε W f0 s (w s) (-k) (-η)) := by
    intro s k η
    have h := congrFun (congrFun (regProfileRhsZero_conjRefl ε hWconj hf0conj s (w s)) k) η
    rw [h, conjRefl_apply]
  have henvr : ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (conjRefl (w t)) := by
    intro t ht k η
    have h := henv t ht (-k) (-η)
    rw [mixedBracket_neg] at h
    simp only [conjRefl_apply, Complex.norm_conj]
    exact h
  have hcontr : ∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d,
      Continuous (conjRefl (w t) k) := by
    intro t ht k
    have hbase : Continuous (fun η : EuclideanSpace ℝ (Fin d) => w t (-k) (-η)) :=
      (hcont t ht (-k)).comp continuous_neg
    exact Complex.continuous_conj.comp hbase
  have hintr : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable
        (fun s => regProfileRhsZero ε W f0 s (conjRefl (w s)) k η) volume 0 t := by
    intro t ht k η
    have heq : (fun s => regProfileRhsZero ε W f0 s (conjRefl (w s)) k η)
        = fun s => conj (regProfileRhsZero ε W f0 s (w s) (-k) (-η)) := by
      funext s
      exact hRw s k η
    rw [heq]
    exact intervalIntegrable_conj (hint t ht (-k) (-η))
  have hduhr : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      conjRefl (w t) k η
        = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (conjRefl (w s)) k η := by
    intro t ht k η
    have heq : (fun s => regProfileRhsZero ε W f0 s (conjRefl (w s)) k η)
        = fun s => conj (regProfileRhsZero ε W f0 s (w s) (-k) (-η)) := by
      funext s
      exact hRw s k η
    have hdat : conj (c_in (-k) (-η)) = c_in k η := by
      have h := congrFun (congrFun hinconj k) η
      rw [conjRefl_apply] at h
      exact h
    rw [conjRefl_apply, hduh t ht (-k) (-η), map_add, hdat, heq,
      intervalIntegral_conj (hint t ht (-k) (-η))]
  -- uniqueness at the absolute horizon `σ + 1`
  obtain ⟨r, hr0, hr1, hfam⟩ :=
    exists_picardSetup (T := σ + 1) (Sin := S) hε hq0 hCW hgam W hW hf0 hSf0 hf0cont hS0
  have huniq := duhamel_unique_long (T := σ + 1) (B := S) (ρ := σ) (c_in := c_in)
    (c := w) (c' := fun t => conjRefl (w t)) hr0 hfam hσ (by linarith) henv henvr hcont hcontr
    hint hintr hduh hduhr
  intro t ht k η
  have h := huniq t ht k η
  simp only [conjRefl_apply] at h
  rw [h]
  simp

/-! ## Item 11 — the barrier -/

/-- **Blueprint item 11: the a-priori barrier of `prop:P00-continuation`, at `α = 0`.**

Every solution of the Duhamel identity from `0` with datum `c_in` that has continuous velocity
fibres, an interval-integrable right-hand side and **lies in the envelope space on the window**
obeys `EnvBound q0 (B σ)` there, with

    B σ  =  Limit.barrierConst d hε q0 σ C_W γ S_{f⁰} S_in N_in

built from the parameters and the datum alone — its envelope `S_in` and its `L²` size `N_in` — and
**not** from the solution's own a-priori constant, which is existentially quantified and never
appears in the conclusion.

At `σ = 0` the constant is `S_in` exactly and the statement is the datum's own bound, so the
degenerate horizon is a genuine instance rather than a vacuity.

⚠ **This theorem fills `Limit.exists_global_regProfileRhsZeroSolution_of_barrier`'s `hbarrier`
slot** — character for character, with `B := fun σ => barrierConst d hε q0 (max σ 0) …` supplying
the monotone grading that headline asks for
(`Limit.exists_global_regProfileRhsZeroSolution_unconditional`,
`Limit/Existence/Barrier/Unconditional.lean`). It did not, until GATE P20-C branch (C-i′) added the
third hypothesis below to that slot: no envelope hypothesis is derivable from C-i's two regularity
conjuncts, since `Limit.envSup q0 (w ·)` is lower semicontinuous and may be `+∞` at every positive
time. The module docstring says in full why, and why the added slot is free at every call site
(`Limit.RegIterZero.henv`). See `DEC-P20-barrier-local-boundedness`.

Regime: as the module docstring. Faithfulness: **weaker, in four disclosed ways.** (1) The constant
is horizon-graded, which is faithful to `eq:P00-continuation` and is GATE P20-A's departure from the
landed hypothesis shape. (2) The estimate is two-sided in time where the source states `[0, T]`.
(3) It inherits item 7's conjugate-symmetry hypotheses on `Ŵ`, on the equilibrium and on the datum
(`MATH-P08-Wreal`), which `ass:P00-potential` as landed does not supply — the solution's own
conjugate symmetry is *not* assumed, it is proved (`Limit.conjSymmetric_of_duhamel`). (4) It needs
`q₀ > d` (`MATH-P20-barrier-q0-threshold`) and the a-priori local envelope bound described above
(`DEC-P20-barrier-local-boundedness`), which the source obtains from `f_ε ∈ C([0,T]; X_*)`. -/
theorem barrier_regProfileRhsZero {ε q0 Sf0 Sin Nin C_W gamma : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) (hf0conj : conjRefl (f0 0) = f0 0)
    {c_in : MixedCoeffField d d} (hin : EnvBound q0 Sin c_in) (hinconj : conjRefl c_in = c_in)
    (hNin : mixedL2Norm c_in ≤ Nin) :
    ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t) →
      (∃ S : ℝ, ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η) →
      ∀ t ∈ Set.Icc (-σ) σ,
        EnvBound q0 (barrierConst d hε q0 σ C_W gamma Sf0 Sin Nin) (w t) := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  intro σ w hσ hcont hint ⟨S, henv⟩ hduh
  rcases eq_or_lt_of_le hσ with hσ0 | hσpos
  · -- the degenerate horizon: the window is `{0}` and the constant is the datum's own bound
    intro t ht
    have ht0 : t = 0 := by
      rw [← hσ0] at ht
      have h1 : (0 : ℝ) ≤ t := by simpa using ht.1
      have h2 : t ≤ 0 := by simpa using ht.2
      linarith
    have hval : w t = c_in := by
      funext k η
      have h := hduh t ht k η
      rw [ht0, intervalIntegral.integral_same, add_zero] at h
      rw [ht0]
      exact h
    have hconst : barrierConst d hε q0 σ C_W gamma Sf0 Sin Nin = Sin := by
      rw [barrierConst, ← hσ0, mul_zero, add_zero, mul_zero, Real.exp_zero, mul_one]
    rw [hval, hconst]
    exact hin
  · -- the genuine horizon: item 10, with conjugate symmetry propagated from the datum
    have hconj := conjSymmetric_of_duhamel hε hq0 hσ hSf0 hCW hgam W hW hWconj hf0 hf0cont
      hf0conj hinconj hcont hint hduh henv
    exact envBound_le_of_duhamel hε hd hσpos hSf0 hCW hgam W hW hWconj hf0 hf0cont hin hNin
      hcont hconj hint hduh henv

end

end Limit

end LandauDamping
