import LandauDamping.Gevrey.Radius
import LandauDamping.Gevrey.Symbols
import LandauDamping.Base.MultiIndex
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSq

/-!
# Coefficient-side bootstrap quantities (D3, Option A)

The concrete **D3** bootstrap-quantity layer of the P01 bootstrap-norms packet: the
coefficient-side operator-norm surrogates for the Gevrey symbols `A(t,∇)`, `B(t,∇)` of D2,
and the three bootstrap functionals `Ener_ε`, `Rho_ε`, `Diss_ε` built from them.

The convention is **Option A** (coefficient-side, `c_mix = 1`): the squared operator norm of
`B(t,∇)` applied to a coefficient field `a` is *defined* to be the weighted-coefficient-square
functional at the `B` weight,

    ‖B(t,∇) g‖_{L²}² := 𝓜(W^B_t, a)      (the D8 link, c_mix = 1)

so the norm is its square root. **No physical unbounded operator is built**; these are purely
coefficient-side norms.

Two corrections, 2026-08-02, both from resolving citations this docstring had inherited:

* **Option A reaches `Ener_ε` and `Diss_ε` only, not `Rho_ε`.** P01 writes the density quantity
  coefficient-side itself (`‖⟨t⟩^b A ρ_ε‖_{L²_t(0,T; ℓ²_k)}`, spelled out as `∫ Σ_k`), so there
  is no operator norm there to reinterpret. `Rho_eps`'s remaining divergence is only that its
  coefficients are an abstract input.

A third correction, **2026-08-15 (P14 repair R2)**: this docstring, and the `Rho_eps` docstring
below, used to describe the `ℓ²_k` sum as running over **all** of `ℤ^d`. It now runs over the
punctured lattice `{k : LatticeVec d // k ≠ 0}`. See `Rho_eps` for the full reasoning and for the
old definition; the register entry is `_formalization/deferrals.yaml#LBL-P07-F4`.
* **This docstring used to say Option B is "forbidden by the packet". That is not resolvable.**
  P01's pedantic tex contains no "Option A/B", no `c_mix`, no prohibition. What it *does* say is
  that the multiplier is defined by its symbol — "the Fourier multiplier with positive symbol
  `e^{λ₁⟨k,η⟩^{s*}}⟨k,η⟩^{σ+b+5}`" — which makes the coefficient-side reading close to the
  paper's own definition rather than a surrogate for it. See the module page for the full
  resolution and for what closing the gap would actually cost.

## Migration notes -- three re-points, all measured

**The `GevreyWeightedCarrier` module is not migrated at all.** Its entire used surface here was
three one-line aliases over the source's `sgWeight`, which is the base's
`CylinderFourier.sobolevGevreyWeight`:

    gevreyWeightA σ lam s       = sgWeight σ lam s
    gevreyWeightB σ lam s       = sgWeight (σ + 1) lam s
    gevreyWeightSharp σ b λ₁ s∗ = sgWeight (σ + b + 5) λ₁ s∗

**The aliases are not reintroduced.** Every use site spells `sobolevGevreyWeight` with its
exponent explicit -- `P.sigma` for the `A` weight, `P.sigma + 1` for `B`,
`P.sigma + P.s / 2 + 1` for the dissipation's `⟨∇⟩^{s/2} B`. Three redundant names disappear,
and -- more to the point -- every exponent is visible where it is used, which is where the
`rfl`/`le_of_eq` traps live. The source's own note that
`gevreyWeightB (σ + s/2) = sgWeight (σ + s/2 + 1)` is exactly the arithmetic that is now
inspectable rather than hidden behind an alias.

**`weightedMixedCoeffSquare` becomes `CylinderFourier.weightedCoeffSq`, and this is a type
seam, not a rename.** The base keeps weights **curried** (`MixedWeight d n`, so
`sobolevGevreyWeight σ lam s` *is* a weight with no adapter) but coefficient fields
**uncurried**, over `CoeffIndex d n = (Fin d → ℤ) × EuclideanSpace ℝ (Fin n)` -- because that
product is the measure space its `lintegral`/`Lp` theory runs on. So the coefficient argument
here is `CoeffIndex d d → ℂ` where the source had the curried `MixedCoeff d d`. Same functional
`∑ₖ ∫ W(k,η)²|a(k,η)|² dη`; the pair is packed rather than applied in two steps. This is the
coefficient-side analogue of the velocity-frequency re-typing used throughout Phase 4.

**`X d` is `EuclideanSpace ℝ (Fin d)` and `latticeVecToX` is `latticeToEuclidean`**, as
everywhere in the migration.

## Provenance

Migrated from `PDE/Asymptotics/LandauDamping/BootstrapQuantities.lean` at TestProject tag
`phase4-reference`. All 17 declarations carried over under their own names, in source order;
statements verbatim modulo the re-typings above.
-/

namespace LandauDamping

open CylinderFourier MultiIndex PeriodicBox MeasureTheory

variable {d : ℕ}

/-! ## The D8 surrogate operator norms -/

/-- **D8 link, `A`-side** (Option A, `c_mix = 1`): the coefficient-side surrogate operator norm
of `A(t,∇)` on a coefficient field `a`, namely `√(𝓜(W^A_t, a))` with
`W^A_t = sobolevGevreyWeight P.sigma (lam P t) P.s`.

Regime: every `P`, `t` and `a`; totality comes from the functional being `ℝ≥0∞`-valued, so no
summability, measurability or `L²` hypothesis appears. Where `𝓜 = ⊤` the `toReal` is `0` and the
norm is `0` -- a junk value that downstream monotonicity steps must guard against with an
explicit finiteness hypothesis (see `InitialBounds`' `SmallData.finite`). -/
noncomputable def gevreyNormA (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ) : ℝ :=
  Real.sqrt
    (weightedCoeffSq (sobolevGevreyWeight P.sigma (lam P t) P.s) a).toReal

/-- **D8 link, `B`-side** (Option A, `c_mix = 1`): `√(𝓜(W^B_t, a))` with
`W^B_t = sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s`.

The `σ + 1` is the `⟨k,η⟩ · ⟨k,η⟩^σ = ⟨k,η⟩^{σ+1}` row of the carrier, i.e. exactly what makes
this weight match `symbolB`. Regime as `gevreyNormA`. -/
noncomputable def gevreyNormB (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ) : ℝ :=
  Real.sqrt
    (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a).toReal

/-- Definitional unfolding of `gevreyNormA`. -/
theorem gevreyNormA_def (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ) :
    gevreyNormA P t a
      = Real.sqrt
          (weightedCoeffSq (sobolevGevreyWeight P.sigma (lam P t) P.s) a).toReal :=
  rfl

/-- Definitional unfolding of `gevreyNormB`. -/
theorem gevreyNormB_def (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ) :
    gevreyNormB P t a
      = Real.sqrt
          (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a).toReal :=
  rfl

/-- The `A`-side surrogate norm is nonnegative. Unconditional -- it is a `Real.sqrt`. -/
theorem gevreyNormA_nonneg (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ) :
    0 ≤ gevreyNormA P t a :=
  Real.sqrt_nonneg _

/-- The `B`-side surrogate norm is nonnegative. Unconditional. -/
theorem gevreyNormB_nonneg (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ) :
    0 ≤ gevreyNormB P t a :=
  Real.sqrt_nonneg _

/-! ## The D3 energy quantity `Ener_ε` -/

/-- **D3 energy bootstrap quantity** `Ener_ε`: the supremum over `t ∈ [0,T]` of the
velocity-moment sum, over admissible multi-indices `|α| ≤ ⌊m⌋₊`, of the `B`-surrogate norms of
the coefficient family of `v^α f_ε(t)`.

The coefficient family is an **abstract input** `fcoeff`; the `f_ε` function space stays
implicit (`Q-HUMAN-1` / `OPQ-M009-3`), `v^α` is absorbed into `fcoeff`, and so the index type
`Fin d → ℕ` is inert. The admissible set reuses `MultiIndex.multiIndexLeDeg d ⌊P.m⌋₊`, faithful
because `P.m > d/2 ≥ 0` makes `∑αᵢ ≤ P.m ↔ ∑αᵢ ≤ ⌊P.m⌋₊` for natural `∑αᵢ`.

Regime: every `P`, `fcoeff` and `T`. The real `sSup` convention supplies the value `0` when the
image is empty (e.g. `T < 0`), so nothing here needs `0 ≤ T`. -/
noncomputable def Ener_eps (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ) : ℝ :=
  sSup
    ((fun t =>
        ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P t (fcoeff t α)) '' Set.Icc 0 T)

/-- `Ener_ε ≥ 0`. Every value in the image is a finite sum of nonnegative `B`-surrogate norms,
so `Real.sSup_nonneg` applies -- which covers the bounded-above and the empty/`sSup = 0` cases
uniformly, with no boundedness hypothesis. -/
theorem Ener_eps_nonneg (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ) :
    0 ≤ Ener_eps P fcoeff T := by
  apply Real.sSup_nonneg
  rintro x ⟨t, -, rfl⟩
  exact Finset.sum_nonneg fun α _ => gevreyNormB_nonneg P t (fcoeff t α)

/-! ## The streaming symbol and the D3 density quantity `Rho_ε` -/

/-- **Streaming-evaluated scalar symbol `A`**: the Gevrey symbol `A` along the free-transport
phase line `η = k·t`, i.e. at the mixed frequency `(k, t • k)`.

This is the `η`-**fixed** streaming symbol used by `Rho_ε`, and is genuinely distinct from the
`η`-integrated norm `gevreyNormA` of D8 -- one evaluates the symbol on a line, the other
integrates its square over all `η`. Regime: every `P`, `t`, `k`. -/
noncomputable def streamSymbolA (P : LDParameters d) (t : ℝ) (k : LatticeVec d) : ℝ :=
  symbolA P t k (t • latticeToEuclidean k)

/-- **Streaming-symbol positivity** `0 < A(t; k, k·t)`, inherited from `symbolA_pos`, which
holds at all real parameters. -/
theorem streamSymbolA_pos (P : LDParameters d) (t : ℝ) (k : LatticeVec d) :
    0 < streamSymbolA P t k :=
  symbolA_pos P t k (t • latticeToEuclidean k)

/-- **The streaming symbol at the zero mode** is the bare Gevrey exponential,
`A(t; 0, 0) = e^{λ(t)}`.

At `k = 0` the free-transport line degenerates to the origin, so the mixed bracket is
`⟨0,0⟩ = 1`: the polynomial factor `⟨k,kt⟩^σ` is `1` and the Gevrey factor `e^{λ(t)⟨k,kt⟩^s}`
collapses to `e^{λ(t)}`. Regime: every `P` and `t`, no hypothesis.

This is the exact value of the mode that `Rho_ε` discards; it is what
`LandauDamping.zeroModeRho_le` (in `Volterra/Resolvent/Reduction.lean`) turns into a `T`- and
`t`-free constant, using `lam_le_lam_zero`. -/
theorem streamSymbolA_zero (P : LDParameters d) (t : ℝ) :
    streamSymbolA P t 0 = Real.exp (lam P t) := by
  have hz : ‖latticeToEuclidean (0 : LatticeVec d)‖ = 0 := latticeNorm_zero
  have hn : ‖t • latticeToEuclidean (0 : LatticeVec d)‖ = 0 := by
    rw [norm_smul, hz, mul_zero]
  have hmb : mixedBracket (0 : LatticeVec d) (t • latticeToEuclidean (0 : LatticeVec d)) = 1 := by
    rw [mixedBracket, latticeNorm_zero, hn]
    norm_num
  rw [streamSymbolA, symbolA, hmb, Real.one_rpow, Real.one_rpow, mul_one, mul_one]

/-- **D3 density bootstrap quantity** `Rho_ε`: the nested `L²_t(ℓ²_k)` norm of the streaming
density coefficients against the `⟨t⟩^{2b}` time weight -- an `ℝ≥0∞` `lintegral` over
`Set.Ioc 0 T` of the time weight times the `ℓ²_k` sum of `A(t;k,k·t)²·‖ρ̂_ε(t,k)‖²`, then
`toReal` and `√`.

The `ℓ²_k` sum runs over the **punctured** lattice `kstar = ℤ^d \ {0}`, spelled
`{k : LatticeVec d // k ≠ 0}`.

**Landed-definition edit, 2026-08-15 (P14 repair R2).** Until this date the `tsum` ranged over
all of `LatticeVec d`; the old body read

    Real.sqrt (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (jbr t ^ (2 * P.b))
      * ∑' k : LatticeVec d, ENNReal.ofReal (streamSymbolA P t k ^ 2 * ‖rhohat t k‖ ^ 2)
      ∂volume).toReal

and every consumer carried an index-set `divergence:` row for it. The all-modes reading was this
repository's own choice, not the source's: `def:P01-quantities`' `ℓ²_k` is the packet's `kstar`,
and P10's `def:P10-Nb` (`Volterra.Resolvent.Nb`), `ass:P10-resolvent` and `ResDecay` are all
stated only at `k ≠ 0`. The change is therefore a **correction toward the source**, not a
weakening. The old quantity is not lost: it is `Volterra.Resolvent.NbAll`, and
`LandauDamping.zeroModeRho` / `Rho_epsAll_le_Rho_eps_add_zeroMode` (in
`Volterra/Resolvent/Reduction.lean`) record exactly what the zero mode contributed. Register
entry `_formalization/deferrals.yaml#LBL-P07-F4`.

The density coefficients are an **abstract input** `rhohat`; the `ρ_ε` function space stays
implicit (`OPQ-M009-3` / `Q-HUMAN-2`) and no moment map is invented.

Regime: every `P`, `rhohat`, `T`. The domain is the **half-open** `Set.Ioc 0 T`, not `Icc` --
that is exactly what makes `Rho_ε P rhohat 0 = 0` immediate downstream, since `Ioc 0 0 = ∅`. -/
noncomputable def Rho_eps (P : LDParameters d)
    (rhohat : ℝ → LatticeVec d → ℂ) (T : ℝ) : ℝ :=
  Real.sqrt
    (∫⁻ t in Set.Ioc 0 T,
        ENNReal.ofReal (jbr t ^ (2 * P.b))
          * ∑' k : {k : LatticeVec d // k ≠ 0},
              ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rhohat t k.1‖ ^ 2)
        ∂volume).toReal

/-- `Rho_ε ≥ 0`. Unconditional -- a `Real.sqrt`. -/
theorem Rho_eps_nonneg (P : LDParameters d)
    (rhohat : ℝ → LatticeVec d → ℂ) (T : ℝ) :
    0 ≤ Rho_eps P rhohat T :=
  Real.sqrt_nonneg _

/-! ## The D3 dissipation functional `Diss_ε` (deferred/optional, used by no P01 conclusion)

`Diss_ε(T)² = ∫₀ᵀ (-λ̇(t)) Σ_{|α|≤m} ‖⟨∇⟩^{s/2} B(t,∇)(vᵅ f_ε(t))‖²_{L²} dt` is **defined but
consumed by no P01 conclusion** -- carried for downstream convenience only, on the same
Option-A carrier as `Ener_ε`/`Rho_ε`.

The extra half-derivative `⟨∇⟩^{s/2}` multiplies the `B` symbol by `⟨k,η⟩^{s/2}`, i.e. shifts
the Sobolev exponent by `s/2`: the symbol of `⟨∇⟩^{s/2} B(t,∇)` is
`sobolevGevreyWeight (σ + s/2 + 1) (λ t) s`. That `+ 1` is the `B` row and the `+ s/2` the extra
derivative; both are written out at the use site rather than hidden in an alias. -/

/-- **D3 dissipation integrand (real form)**: the time factor `-λ̇(t)` times the velocity-moment
sum of the squared `⟨∇⟩^{s/2} B`-surrogate norms, each read as an `ENNReal.toReal` value.

Regime: every `P`, `fcoeff`, `t` -- the *definition* needs no sign hypothesis; nonnegativity
does, and is `dissIntegrand_nonneg`. The admissible multi-index set is the same as `Ener_ε`'s. -/
noncomputable def dissIntegrand (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (t : ℝ) : ℝ :=
  (-deriv (lam P) t) *
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      (weightedCoeffSq
        (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s) (fcoeff t α)).toReal

/-- **D3 integrand nonnegativity** -- the MR2/M004 record. For `t ≥ 0` the integrand is
nonnegative: the time factor has `-λ̇(t) ≥ 0` (`deriv_lam_nonpos`, the `−λ̇ ≥ 0` half of
`lem:P01-lambda-monotone`), and each squared surrogate norm is a `toReal` of an `ℝ≥0∞`.

Regime: `0 ≤ t` is essential and is the only hypothesis -- it is what `deriv_lam_nonpos`
needs; the Gevrey radius is not monotone off the forward half-line. -/
theorem dissIntegrand_nonneg (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ dissIntegrand P fcoeff t := by
  refine mul_nonneg ?_ (Finset.sum_nonneg fun α _ => ENNReal.toReal_nonneg)
  have := deriv_lam_nonpos P ht
  linarith

/-- **D3 dissipation bootstrap quantity** `Diss_ε`: the square root of the `ℝ≥0∞` integral over
`Set.Ioc 0 T` of the integrand, matching the `ENNReal`-then-`toReal`-then-`√` convention of
`Rho_ε`. Used by **no** P01 conclusion.

Regime: every `P`, `fcoeff`, `T`; the half-open `Ioc` makes `Diss_ε P fcoeff 0 = 0` immediate. -/
noncomputable def Diss_eps (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ) : ℝ :=
  Real.sqrt
    (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (dissIntegrand P fcoeff t) ∂volume).toReal

/-- `Diss_ε ≥ 0`. Unconditional -- a `Real.sqrt`. -/
theorem Diss_eps_nonneg (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) (T : ℝ) :
    0 ≤ Diss_eps P fcoeff T :=
  Real.sqrt_nonneg _

/-- `Diss_ε(0) = 0`, the integration domain `Set.Ioc 0 0` being empty. -/
theorem Diss_eps_zero (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    Diss_eps P fcoeff 0 = 0 := by
  simp [Diss_eps]

end LandauDamping
