import LandauDamping.Limit.Forcing.Trace
import LandauDamping.Limit.Existence.Barrier.UnconditionalHi

/-!
# P21 Part A — `GlobalData09.R`, and the trace bound at an unconditionally-constructed solution

`Limit/Forcing/Trace.lean` proves `eq:P08-T` for an arbitrary velocity-moment family. This module
packages the density scalar `𝖱` of `eq:P09-Rfun` as a function of a time-dependent moment family,
and then **instantiates the whole chain at the solution the P20 graded barrier packet constructs**.

## The three slots of `GlobalData09` filled here

| source | slot | declaration |
|---|---|---|
| `eq:P09-Rfun` | `R` | `Limit.traceRof`, and `Limit.traceR` at `b := fun τ => A τ 0` |
| — | `Rnn` | `Limit.traceRof_nonneg`, `Limit.traceR_nonneg` |
| `eq:P08-T` | `hTr` | `Limit.traceR_le_enerFun` |

## GATE P21-B branch (B-i): the trace is **bare**

`Limit.traceR` reads the density off `Limit.bareTrace`, i.e. with **no** `J_ε` regularizer, where
the source's `𝖱(t) = ‖𝖠ρ_ε(t)‖_{ℓ²_k}` is the trace of `J_ε f_ε` on the streaming line. That is
the decided branch of GATE P21-B and it is what makes `hTr` a ~250-line derivation instead of
`MATH-P08-trace`'s open item (b) — the `θ̂_ε` transfer is **bypassed on this carrier, not solved**.
`DEC-P21-trace-regularizer` records the choice and its cost. GATE P22-B has since re-decided the
*downstream* half of that choice: `Limit.traceRof` takes the density field as a **free parameter**,
so the whole `Limit/Forcing/` chain can be instantiated at the regularized field
`fun τ => Jeps ε (A τ 0)` — for which `Limit.densityTrace_eq_bareTrace` is `rfl` — which is the
field the equation the constructed solution satisfies actually produces
(`DEC-P22-regularized-density`). This module still instantiates it at the bare field.

## GATE P22-A: the Sobolev order is `σ`, `eq:P09-Rfun`'s own

`Limit.traceRof` is at `P.sigma`, the order of the source's symbol `𝖠` and of
`LandauDamping.streamSymbolA`, hence of `LandauDamping.Rho_eps`. P21 landed it at `P.sigma + 1`;
that made `GlobalData09.hI1`/`hI2` unprovable at any constant, the gap being a frequency power.
`DEC-P22-density-order` records the repair and its price — one power of `⟨t⟩` in
`Limit.sum_comm_pairing_symbolB_le`.

## GATE P21-D, resolved at P22: the punctured lattice

`Background.streamNormA` sums over all of `ℤ^d`, while `Rho_eps` and `rhoIntegrand` are indexed by
`{k // k ≠ 0}`. P21 built `Limit.traceR` on the **full** lattice and owed the punctured
restatement; `Limit.traceRof` now sums over `{k // k ≠ 0}` (`Limit.punctStreamNormA`), the same
index set `Rho_eps` uses, so the divergence `DEC-P21-zero-mode` and `LBL-P07-F4` record is removed
rather than carried. It costs nothing: `Limit.punctStreamNormA_le_streamNormA` is unconditional,
and every lattice sum of `Limit/Forcing/` has a vanishing `ℓ = 0` term
(`Limit.bareFieldCoeff_zero`).

## What `Limit.traceR_of_globalData13_clauses` is

**The first end-to-end statement in this development that puts a `GlobalData09` field at an
unconditionally-constructed solution.** Its hypotheses are the standing data bundles
`Limit.MomentData` and `Limit.GevData` plus the five order-`0`-inherited hypotheses of the graded
barrier — nothing about the barrier, nothing about the constructed solution, and no `ε` in the
constant. The witness is `momentOf (glue c)` for the family `c` produced by
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`, and the three
regularity clauses that theorem delivers are fed into `Limit.traceR_le_enerFun`'s slots by the type
checker: `hvel` is unconditional (`Limit.isVelocityMomentFamily_momentOf`), and `hreg`/`hL2`/`hfin`
are that theorem's last three conjuncts, character for character.

## Source

`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, `eq:P09-Rfun` (the density scalar), and
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `eq:P08-T` (the trace bound (T)).
-/

namespace LandauDamping

namespace Limit

open Background CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## A6 — the density scalar `𝖱` of `eq:P09-Rfun` -/

/-- **`eq:P09-Rfun`, at the bare density trace, at Sobolev order `σ`, on the punctured lattice.**

    𝖱(t) = ‖𝖠ρ(t)‖_{ℓ²_{k≠0}}
         = Limit.punctStreamNormA σ (λ(t)) s t (Limit.bareTrace (b t) t) ,

the density scalar `GlobalData09.R` is a free field of. `b` is the time-dependent coefficient field
whose density is being measured, so `Limit.bareTrace (b t) t k = b t k (t·k)` is its trace on the
streaming line `η = t·k`.

**GATE P22-B (B-i): the density field is a free parameter.** `Limit.traceRof` reads the density off
an *independent* time-dependent coefficient field `b`, and `Limit.traceR` is its instance at
`b := fun τ => A τ 0`. Nothing in `Limit/Forcing/` relates `b` to `A`, which is what lets P22
instantiate the whole chain at the **regularized** field `fun τ => Jeps ε (A τ 0)` — the field the
equation the constructed solution satisfies actually produces.

⚠ **One disclosed departure from `eq:P09-Rfun` remains, and two have been retired.** The trace is
taken **bare** — `Limit.bareTrace`, no `J_ε` regularizer — where the source's `ρ_ε` is the trace of
`J_ε f_ε` (GATE P21-B branch (B-i), `DEC-P21-trace-regularizer`); that bypasses `MATH-P08-trace`'s
obstruction (b) rather than solving it. The other two P21 departures are **gone**: the Sobolev
order is `eq:P09-Rfun`'s own `σ` (GATE P22-A, `DEC-P22-density-order`) and the mode sum is over the
punctured lattice `ℤ^d_*` that `Rho_ε` uses (`DEC-P21-zero-mode`, `LBL-P07-F4`).

Interval and regime: every real `t` and every field `b`; a definition, with no hypotheses. -/
def traceRof (P : LDParameters d) (b : ℝ → MixedCoeffField d d) (t : ℝ) : ℝ :=
  punctStreamNormA P.sigma (lam P t) P.s t (bareTrace (b t) t)

/-- **`eq:P09-Rfun` at the zeroth moment of a velocity-moment family** — `Limit.traceRof` at
`b := fun τ => A τ 0`, which is the `GlobalData09.R` slot. -/
def traceR (P : LDParameters d) (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) : ℝ :=
  traceRof P (fun τ => A τ 0) t

/-! ## A7 — `GlobalData09.Rnn` -/

/-- **`𝖱(t) ≥ 0` — the `Rnn` field of `GlobalData09`.**

Unconditional: `Limit.punctStreamNormA` is a `Real.sqrt`, so this holds at every `t`, for every
family, with no summability, measurability or finiteness hypothesis.

Interval and regime: all of `ℝ`, every `P`, every `b` / every `A`.

Faithfulness: exact — `eq:P09-Rfun`'s own `𝖱(t) ∈ [0, ∞]`, read in `ℝ`. -/
theorem traceRof_nonneg (P : LDParameters d) (b : ℝ → MixedCoeffField d d) (t : ℝ) :
    0 ≤ traceRof P b t :=
  punctStreamNormA_nonneg P.sigma (lam P t) P.s t (bareTrace (b t) t)

theorem traceR_nonneg (P : LDParameters d) (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) :
    0 ≤ traceR P A t :=
  traceRof_nonneg P (fun τ => A τ 0) t

/-! ## A8 — `GlobalData09.hTr` at a time-dependent family -/

/-- **`eq:P08-T` for a time-dependent moment family — the `hTr` field of `GlobalData09`.**

    ∀ t ≥ 0,  𝖱(t) ≤ C_sup(d, ⌊m⌋₊, λ(0), s, σ+1) · 𝖤(t) ,

with the constant bound **outside** the `t` quantifier and free of `ε`. This is
`streamNormA_bareTrace_le_enerFun_uniform` at density order `r := P.sigma`, preceded by
`Limit.punctStreamNormA_le_streamNormA`, read at each `t ∈ [0, ∞)`.

**`hTr` got cheaper, not dearer, under GATE P22-A + the puncturing.** The right-hand side is
unchanged — the energy `𝖤` is at the `𝖡` order `σ + 1` and the constant is still
`C_sup(d, ⌊m⌋₊, λ(0), s, σ+1)` — while the left-hand side is now a *smaller* quantity: order `σ`
instead of `σ + 1` and punctured instead of full. Both steps are free
(`CylinderFourier.sobolevGevreyWeight_mono_sigma` on the trace line, and
`Limit.punctStreamNormA_le_streamNormA`), so the statement below is character-identical to P21's
while asserting strictly more.

**`hvel`, `hreg`, `hL2` and `hfin` are stated in exactly the shape the constructed solution
delivers them** — the last three are the three `GlobalData13` clauses of
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`, character for
character, so that `Limit.traceR_of_globalData13_clauses` can discharge them with a plain `exact`.

Interval and regime: `Set.Ici (0 : ℝ)` — `0 ≤ t` is genuinely needed, and only for
`lam_le_lam_zero`; every `d` and `P` with `d < 2⌊P.m⌋₊`; the truncated moment range
`multiIndexLeDeg d ⌊P.m⌋₊`; the energy weight `sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s`;
the punctured lattice `ℤ^d_*` on the density side.

Faithfulness: exact relative to `Limit.traceR` — the constant is `ε`-free and `t`-uniform, which is
what `eq:P08-T`'s `C_T` asks for; the bare trace is `Limit.traceR`'s one remaining disclosed
departure and is not enlarged here. -/
theorem traceR_le_enerFun (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ t ∈ Set.Ici (0 : ℝ), IsVelocityMomentFamily (A t))
    (hreg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun ζ : X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * A t 0 k (xToEuclidean ζ)))
    (hL2 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖A t α k ξ‖) ^ 2) volume)
    (hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (A t α)) ≠ ⊤) :
    ∀ t ∈ Set.Ici (0 : ℝ), traceR P A t
      ≤ Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1)
        * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
  intro t ht
  refine le_trans (punctStreamNormA_le_streamNormA P.sigma (lam P t) P.s t
    (bareTrace (A t 0) t)) ?_
  exact streamNormA_bareTrace_le_enerFun_uniform P hq t ht (r := P.sigma) (by linarith)
    (A t) (hvel t ht) (hreg t ht) (hL2 t ht) (hfin t ht)

/-! ## A9 — the trace bound at an unconditionally-constructed solution -/

/-- **`eq:P08-T` at the solution the graded barrier packet constructs, with NO barrier
hypothesis — the deliverable of P21 Part A.**

For every admissible potential, equilibrium and datum there is a velocity-moment family `A` on all
of `ℝ` which takes the datum at `t = 0` at **every** multi-index and satisfies

    ∀ t ≥ 0,  Limit.traceR P A t
                ≤ Csup d ⌊P.m⌋₊ (lam P 0) P.s (P.sigma + 1)
                    * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (A τ α)) t .

The witness is `momentOf (glue c)` for the family `c` of
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`, i.e. the moment
family of the *glued global solution* of `eq:reg-profile`, and the four slots of
`Limit.traceR_le_enerFun` are filled by the type checker: `hvel` from
`Limit.isVelocityMomentFamily_momentOf`, which is unconditional, and `hreg`/`hL2`/`hfin` from that
theorem's last three conjuncts at `Pp := P`.

**This is the first statement in this development that puts a `GlobalData09` field at an
unconditionally-constructed solution.** Nothing about the barrier and nothing about the constructed
solution is assumed; the surviving hypotheses are the standing data bundles `Limit.MomentData` and
`Limit.GevData` and the five order-`0`-inherited hypotheses of `Limit.barrier_regProfileHi`.

Interval and regime: the family exists on all of `ℝ`; the bound is stated on `Set.Ici (0 : ℝ)`;
every `d` and `P` with `d < 2⌊P.m⌋₊`; every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every `W` with
`C_W > 0`, `γ ≥ 1` and `Ŵ` conjugate-symmetric, every conjugate-symmetric equilibrium and datum of
bounded `L²` size; the truncated moment range `multiIndexLeDeg d ⌊P.m⌋₊`; the punctured lattice
`ℤ^d_*` on the density side.

Faithfulness: weaker — the constructed solution's Gevrey clauses hold only under `Limit.GevData`,
whose datum half is mode-uniform where `Limit.InitialClass.hbddin` supplies it mode by mode
(inherited verbatim from `Gevrey/ClosureGlobalHi.lean`); and `Limit.traceR`'s one remaining
departure, the bare trace, is carried through unchanged. -/
theorem traceR_of_globalData13_clauses (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {ε q0 C_W gamma Nin : ℝ} {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) {Gf0 Gin : ℝ} (GD : GevData d P Gf0 Gin f0 f_in) :
    ∃ A : ℝ → (Fin d → ℕ) → MixedCoeffField d d,
      (∀ β : Fin d → ℕ, A 0 β = f_in β)
        ∧ ∀ t ∈ Set.Ici (0 : ℝ), traceR P A t
            ≤ Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1)
              * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (A τ α)) t := by
  obtain ⟨c, hzero, -, -, -, -, -, hglue⟩ :=
    exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional hε hd hCW hgam W hW
      hWconj D hf0conj hinconj hNin
  -- the fifth component is the pointwise Gevrey envelope P22 item A1 appended to the conclusion,
  -- the sixth its radius-free companion from P23 item G1; nothing here consumes either
  obtain ⟨-, hreg, hL2, hfin, -, -⟩ := hglue P Gf0 Gin GD
  refine ⟨momentOf (glue c), ?_, ?_⟩
  · -- the glue reads the horizon-`0` member at `t = 0`, and `momentOf` sees only that member
    intro β
    have hg : glue c 0 = c 0 0 := by
      have hidx : glueIndex (0 : ℝ) = 0 := by simp [glueIndex]
      rw [glue_apply, hidx]
    have hm : momentOf (glue c) 0 β = momentOf (c 0) 0 β := by
      funext k η
      simp only [momentOf_apply, hg]
    rw [hm]
    exact hzero 0 β
  · exact traceR_le_enerFun P hq (momentOf (glue c))
      (fun t _ => isVelocityMomentFamily_momentOf (glue c) t) hreg hL2 hfin

end

end Limit

end LandauDamping
