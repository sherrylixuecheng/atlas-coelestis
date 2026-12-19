import LandauDamping.Gevrey.BootstrapQuantities

/-!
# Initial bounds for the bootstrap quantities (MR4, `lem:P01-initial`)

The **MR4 initial-time bounds** for the D3 bootstrap quantities of the P01 packet: at `t = 0`
the density quantity vanishes and the energy quantity sits under the small-data budget,

    Rho_ε 0 = 0    and    Ener_ε 0 ≤ ε₀

bundled as `initial_bounds`. Between them sit the D7 sharp comparison weight, the D4 small-data
predicate, and the two-step MR3 bridge that turns a *pointwise* weight domination into a bound
between surrogate norms.

## The one place a hypothesis is genuinely needed

`Rho_ε 0 = 0` is free -- the definition integrates over the half-open `Set.Ioc 0 T`, empty at
`T = 0`. The energy half is not: `gevreyNormB P 0 a ≤ gevreyNormSharp P a` compares two
`ENNReal.toReal` values, and `toReal` is **not** monotone across `⊤` (it sends `⊤` to `0`). So
the comparison needs the field to lie in the sharp Gevrey space, `𝓜(W^♯, a) ≠ ⊤`. That is
exactly what `SmallData.finite` carries, and why it is a field of the predicate rather than a
derived fact.

## Migration notes

As in `BootstrapQuantities`: coefficient fields are uncurried over `CoeffIndex d d`, the
carrier weights are `sobolevGevreyWeight` with explicit exponents rather than the source's
`gevreyWeight*` aliases, `X d` is `EuclideanSpace ℝ (Fin d)`, and the multi-index `Finset` comes
from `LandauDamping.Base.MultiIndex`.

**One hypothesis disappears, because the base lemma is stronger.** The source routes the
`Q`-level transfer through `GevreyWeightedCarrier.gevreyWeightSharp_Q_comparison_transfer`,
which takes six parameter arguments plus a side condition discharged by `linarith [P.hb]`. The
base's `CylinderFourier.weightedCoeffSq_mono_weight` needs **only** the pointwise weight bound
-- no parameter arguments, no nonnegativity of either weight, no side condition (negative weight
values are clamped by `ENNReal.ofReal`, so monotonicity survives regardless). The `P.hb`
side condition is therefore not reproduced: it was an artifact of the carrier's formulation, not
a real hypothesis of the mathematics. The names
`gevreyWeightB_zero_le_gevreyWeightSharp` and `gevreyNormB_zero_le_gevreyNormSharp` are kept
from the source for traceability; they now describe the weights rather than naming migrated
aliases.

## Provenance

Migrated from `PDE/Asymptotics/LandauDamping/InitialBounds.lean` at TestProject tag
`phase4-reference`. All 10 declarations carried over under their own names, in source order;
statements verbatim modulo the re-typings above and the dropped side condition.
-/

namespace LandauDamping

open CylinderFourier MultiIndex PeriodicBox MeasureTheory

variable {d : ℕ}

/-- **MR4 density half** (`lem:P01-initial`): the density bootstrap quantity vanishes at the
initial time, `Rho_ε 0 = 0`.

Regime: every `P` and `rhohat`, with no hypothesis at all. `Rho_eps` integrates over the
half-open `Set.Ioc 0 T`; at `T = 0` that interval is empty, so the inner `lintegral` is `0`,
`(0 : ℝ≥0∞).toReal = 0` and `√0 = 0`. **The `Ioc` convention in the definition is precisely
what makes this immediate** -- with `Icc` it would need the integrand at the single point `0`. -/
theorem Rho_eps_zero (P : LDParameters d) (rhohat : ℝ → LatticeVec d → ℂ) :
    Rho_eps P rhohat 0 = 0 := by
  rw [Rho_eps, Set.Ioc_self, setLIntegral_empty, ENNReal.toReal_zero, Real.sqrt_zero]

/-- **Energy quantity at the initial time**: `Ener_ε` collapses to the bare `t = 0` multi-index
sum, `Ener_ε P fcoeff 0 = ∑_{|α| ≤ ⌊m⌋₊} ‖fcoeff 0 α‖_{W^B_0}`.

`Ener_eps` is an `sSup` over the image of `Set.Icc 0 T`; at `T = 0` the interval is the single
point `{0}` (`Set.Icc_self`), `Set.image_singleton` collapses the image, and `csSup_singleton`
evaluates. Regime: every `P` and `fcoeff`, no hypothesis. -/
theorem Ener_eps_zero_eq (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    Ener_eps P fcoeff 0
      = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P 0 (fcoeff 0 α) := by
  rw [Ener_eps, Set.Icc_self, Set.image_singleton, csSup_singleton]

/-- **D7 comparison-weight surrogate norm** `‖a‖_{W^♯}`: the coefficient-side norm against the
**sharp comparison weight** `W^♯ = ⟨k,η⟩^{σ+b+5}·exp(λ₁⟨k,η⟩^s)`, namely `√(𝓜(W^♯, a))`.

Unlike the time-dependent `gevreyNormA`/`gevreyNormB` of D8, this is the **static** upper
comparison weight in which the D4 small-data normalization of the initial data is expressed.
Regime: every `P` and `a`; the exponents come from the parameter slots `σ`, `b`, `λ₁`, `s`.

**Retyped 2026-09-04 from `P.sstar` to `P.s`, at the same exponent `cleanLD.tex` measures the
public datum.** `MATH-MAIN-same-exponent`: the `s∗`-typed weight was never load-bearing at the
one comparison this norm exists for (`gevreyWeightB_zero_le_gevreyWeightSharp` below); it was
inherited from the ambient `GevData`/`InitialClass` convention, a device this project's Gevrey
layer uses elsewhere to buy arbitrary-radius genericity in a *different* class of estimate
(`Limit.exists_sobolevGevreyWeight_gevBound_exp_le`), never exploited here. **Caution recorded in
the same register entry**: at least one consumer (`Gevrey/Density/InitialNb.lean`'s `Nb_Hin_le`)
combines this norm's budget multiplicatively with an independently-`P.sstar`-typed quantity from
`InitialClass`, so this retype alone does not make every consumer compile — see
`MATH-MAIN-same-exponent`'s dated blocks for the full, corrected picture before touching any
consumer file. -/
noncomputable def gevreyNormSharp (P : LDParameters d) (a : CoeffIndex d d → ℂ) : ℝ :=
  Real.sqrt
    (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s) a).toReal

/-- Definitional unfolding of `gevreyNormSharp`. -/
theorem gevreyNormSharp_def (P : LDParameters d) (a : CoeffIndex d d → ℂ) :
    gevreyNormSharp P a
      = Real.sqrt
          (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s) a).toReal :=
  rfl

/-- The sharp comparison-weight norm is nonnegative. Unconditional. -/
theorem gevreyNormSharp_nonneg (P : LDParameters d) (a : CoeffIndex d d → ℂ) :
    0 ≤ gevreyNormSharp P a :=
  Real.sqrt_nonneg _

/-- **D4 small-data normalization**: the predicate that the abstract initial coefficient family
`fin` of `f_{ε,in}` is `ε₀`-small in the sharp Gevrey norm. Three explicit fields:

* `eps_pos` — the budget is strictly positive;
* `finite` — each admissible coefficient lies in the sharp Gevrey space, `𝓜(W^♯, fin α) ≠ ⊤`.
  **This is the load-bearing one**: without it `𝓜 = ⊤ ⇒ toReal = 0` would break the `ENNReal → ℝ`
  monotonicity step downstream, and the comparison would be false rather than merely unprovable;
* `budget` — the total sharp-norm budget over admissible multi-indices is `≤ ε₀`.

The admissible `Finset` is the **same** `multiIndexLeDeg d ⌊P.m⌋₊` that `Ener_eps` uses -- no
rebuilt index set. The identification `f_ε(0) = f_{ε,in}` is deliberately **not** a field: it is
carried as an explicit hypothesis at the use site (`Q-HUMAN-1` firewall), so `fin` here is
genuinely abstract initial data. -/
structure SmallData (P : LDParameters d)
    (fin : (Fin d → ℕ) → CoeffIndex d d → ℂ) (eps0 : ℝ) : Prop where
  /-- The smallness budget is strictly positive. -/
  eps_pos : 0 < eps0
  /-- Each admissible coefficient lies in the sharp Gevrey space, required for the `toReal`
  monotonicity step downstream. -/
  finite : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s) (fin α) ≠ ⊤
  /-- The total sharp-norm budget over the admissible multi-indices is at most `ε₀`. -/
  budget : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    gevreyNormSharp P (fin α) ≤ eps0

/-- **MR3 → carrier bridge, pointwise weight half**: at the initial time the `B` carrier weight
is dominated pointwise by the sharp comparison weight,
`W^B_0(k,η) ≤ W^♯(k,η)` for every `k` and `η`.

Both sides are `sobolevGevreyWeight`s, i.e. `⟨k,η⟩^· * exp(·)`, whereas the matching `symbolB`
closed form (`symbolB_eq`) orders the factors the other way -- so the bound is the MR3 symbol
domination `symbolB_zero_le` modulo `mul_comm` on each side. Regime: every `P`, `k`, `η`, with
no hypothesis; the parameter inequalities are already inside `symbolB_zero_le`. -/
theorem gevreyWeightB_zero_le_gevreyWeightSharp (P : LDParameters d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s k η
      ≤ sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s k η := by
  simp only [sobolevGevreyWeight]
  have h := symbolB_zero_le P k η
  rw [symbolB_eq] at h
  rw [mul_comm (mixedBracket k η ^ (P.sigma + 1)),
    mul_comm (mixedBracket k η ^ (P.sigma + P.b + 5))]
  exact h

/-- **MR3 → carrier bridge, per-field norm half**: `gevreyNormB P 0 a ≤ gevreyNormSharp P a`,
provided `a` lies in the sharp Gevrey space.

Both norms are `√((·).toReal)`, so `Real.sqrt_le_sqrt` reduces the claim to
`ENNReal.toReal_mono hfin hQ`, where `hQ : 𝓜(W^B_0, a) ≤ 𝓜(W^♯, a)` is the `Q`-level transfer of
the pointwise bound -- here the base's `weightedCoeffSq_mono_weight`, which needs nothing beyond
that bound.

Regime: `hfin` is **essential and cannot be dropped**: `toReal` maps `⊤` to `0`, so without
finiteness of the larger quantity the inequality can fail outright rather than merely resist
proof. No parameter hypotheses appear -- see the module note on the side condition the source
carried here. -/
theorem gevreyNormB_zero_le_gevreyNormSharp (P : LDParameters d) (a : CoeffIndex d d → ℂ)
    (hfin : weightedCoeffSq
        (sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s) a ≠ ⊤) :
    gevreyNormB P 0 a ≤ gevreyNormSharp P a := by
  rw [gevreyNormB_def, gevreyNormSharp_def]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono hfin ?_)
  exact weightedCoeffSq_mono_weight (gevreyWeightB_zero_le_gevreyWeightSharp P) a

/-- **MR4 energy half** (`lem:P01-initial`): at the initial time the energy bootstrap quantity is
bounded by the small-data budget, `Ener_ε P fcoeff 0 ≤ ε₀`.

`Ener_eps_zero_eq` reduces the left side to the bare `t = 0` multi-index sum;
`Finset.sum_le_sum` bounds each summand by `gevreyNormB_zero_le_gevreyNormSharp` (using `hinit`
to rewrite `fcoeff 0 α` to `fin α`, and `hsmall.finite` for the `toReal` side condition); the
result is `hsmall.budget`.

Regime: the identification `f_ε(0) = f_{ε,in}` enters **only** through the explicit hypothesis
`hinit`, and only on admissible `α` -- never baked into `Ener_eps` or `SmallData`. That is the
`Q-HUMAN-1` firewall, and it is why `fin` and `fcoeff` are separate arguments. -/
theorem Ener_eps_zero_le (P : LDParameters d)
    (fin : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (eps0 : ℝ) (hsmall : SmallData P fin eps0)
    (hinit : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), fcoeff 0 α = fin α) :
    Ener_eps P fcoeff 0 ≤ eps0 := by
  rw [Ener_eps_zero_eq]
  refine le_trans (Finset.sum_le_sum ?_) hsmall.budget
  intro α hα
  rw [hinit α hα]
  exact gevreyNormB_zero_le_gevreyNormSharp P (fin α) (hsmall.finite α hα)

/-- **MR4 initial bounds** (`lem:P01-initial`), the bundled deliverable: at the initial time both
bootstrap quantities satisfy their D3 budgets simultaneously,
`Rho_ε 0 = 0 ∧ Ener_ε 0 ≤ ε₀`.

A pure conjunction of the density half `Rho_eps_zero` and the energy half `Ener_eps_zero_le`,
provided as one citable lemma. Regime: as `Ener_eps_zero_le` -- the density half needs nothing,
so every hypothesis present is there for the energy half, and the `f_ε(0) = f_{ε,in}`
identification stays in `hinit`. -/
theorem initial_bounds (P : LDParameters d)
    (fin : (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (rhohat : ℝ → LatticeVec d → ℂ)
    (eps0 : ℝ) (hsmall : SmallData P fin eps0)
    (hinit : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), fcoeff 0 α = fin α) :
    Rho_eps P rhohat 0 = 0 ∧ Ener_eps P fcoeff 0 ≤ eps0 :=
  ⟨Rho_eps_zero P rhohat, Ener_eps_zero_le P fin fcoeff eps0 hsmall hinit⟩

end LandauDamping
