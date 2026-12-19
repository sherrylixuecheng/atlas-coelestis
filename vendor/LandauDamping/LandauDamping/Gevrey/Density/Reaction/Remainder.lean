/-
# Layer D — the remainder operator (`thm:P12-rem`) and the profile identity (`lem:P12-profiles`)

Packet P12 (`IntakeTex/P12_density_reaction_kernel_pedantic.tex`), `sec:P12-remainder`, items 24
and 25 — the headline of Layer D and the `L²` identity that names its right-hand side.

`thm:P12-rem` is the two Schur suprema of `Reaction/Remainder/Row.lean` and
`Reaction/Remainder/Col.lean` fed to the abstract `ℝ≥0∞` Schur test.  `lem:P12-profiles`'s first
claim is the observation that the profile `ϱ`, extended by zero to the Schur carrier, has `L²`
norm exactly `N_b`; that is what turns the operator bound into a bound on `N_b[T_HL]` in P12
item 26.

## Provenance of the Schur test (blueprint risk R9(a))

The source proves `thm:P12-rem` from its `lem:P12-schur`, which cites P10's `lem:P10-schur`.
**`lem:P10-schur` is deliberately not formalized in this repo**
(`Docs/formalization_map/generated/CORRESPONDENCE.md` carries the `not-formalized` row and its
rationale: P10 routes through `Volterra.volterra_absorption_Lp` at `p = 2`).  The test used here is
`SchurTest.lintegral_TKbarE_sq_le` (`LandauDamping/Base/SchurTestENN.lean`), P06pre_a's abstract
`ℝ≥0∞` test, stated in exactly the shape `lem:P12-schur` asks for.

## The `[0,∞)`-versus-`(0,∞)` seam (blueprint risk R10)

The source takes its suprema over `(0,∞)`; `SchurTest.mu_t` is `volume.restrict (Set.Ici 0)` and
`Volterra.Resolvent.NbSqMode` integrates over `Set.Ioc 0 T`.  Item 25 crosses that seam explicitly
and without loss: `ϱ_T` is the zero extension of `ϱ` by the indicator of `(0,T]`, so restricting
`[0,∞)` further to `(0,T]` gives `(0,T] ∩ [0,∞) = (0,T]` on the nose — the endpoint `0` is excluded
by `Ioc`, and no `a.e.` argument is needed.  (`Density.restrict_Ici_eq_Ioi` is P11's handle on the
same seam, where the density is not already supported in `(0,T]`.)

## Layer D is self-contained

Nothing in this subtree uses echo geometry, amplitude comparability, the resonant core, or
`eq:P12-athreshold` beyond `a < s`; every statement carries `has : P.a < P.s`.  See
`rem:P12-rem-ledger` and the header of `Reaction/Remainder/Row.lean`.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Reaction.Remainder.Col
import LandauDamping.Gevrey.Density.Reaction.Remainder.Row

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 24 — `thm:P12-rem` -/

/-- **`thm:P12-rem`, squared form.**  The remainder kernel acts boundedly on
`ℓ²_ℓ L²_τ → ℓ²_k L²_t`: there is a constant `C ≥ 0`, independent of the density `G`, with

`∫⁻ (TKbarE Rem G)² dν ≤ ENNReal.ofReal C · ∫⁻ G² dν`

for every measurable `G : X d → ℝ≥0∞`.

`exists_rowBound_RemK` and `exists_colBound_RemK` fed to `SchurTest.lintegral_TKbarE_sq_le` at
`C := A_R·B_R`; measurability of the kernel is `Density.measurable_RemK`. -/
theorem exists_schurOperator_RemK (P : LDParameters d) (hd : 0 < d) (has : P.a < P.s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : SchurTest.X d → ℝ≥0∞, Measurable G →
      (∫⁻ p, SchurTest.TKbarE (RemK P P.s (cstar P.s) (thetazero P.s)) G p ^ 2
          ∂(SchurTest.ν d))
        ≤ ENNReal.ofReal C * ∫⁻ p, G p ^ 2 ∂(SchurTest.ν d) := by
  obtain ⟨A, hA0, hrow⟩ := exists_rowBound_RemK P hd has
  obtain ⟨B, hB0, hcol⟩ := exists_colBound_RemK P hd has
  exact ⟨A * B, mul_nonneg hA0 hB0, fun G hG =>
    SchurTest.lintegral_TKbarE_sq_le (measurable_RemK P P.s (cstar P.s) (thetazero P.s)) hG hA0
      hrow hcol⟩

/-- **`thm:P12-rem` (`eq:P12-rem-operator`) — P12 item 24.**  The remainder operator is bounded on
the mixed norm the source states it in,

`‖∑_{ℓ≠0} ∫_0^t Rem(t,τ,k,ℓ)G(τ,ℓ) dτ‖_{ℓ²_k L²_t} ≤ C_rem·‖G‖_{ℓ²_ℓ L²_τ}`,

read in `[0,∞]` as the `1/2`-power of the squared form.  Obtained from
`exists_schurOperator_RemK` at `C := √(A_R·B_R)` by `ENNReal.rpow_le_rpow` at exponent `1/2`, then
`ENNReal.mul_rpow_of_nonneg` and `ENNReal.ofReal_rpow_of_nonneg` — the same three steps as
`Echo.exists_schurOperator_norm_SchC`.

The constant is existential.  The source's `C_rem = √(A_RB_R)` and its dependency claim — that it
depends only on `(d,s,a,b,δ,λ_∞)` and **not** on `T`, `ε`, `k`, `ℓ` or the data — are preserved
*structurally*: `C` is bound outside `G` and outside every time and mode, and `ε` and `T` do not
appear anywhere in the statement.  They are not themselves Lean statements. -/
theorem exists_schurOperator_norm_RemK (P : LDParameters d) (hd : 0 < d) (has : P.a < P.s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : SchurTest.X d → ℝ≥0∞, Measurable G →
      (∫⁻ p, SchurTest.TKbarE (RemK P P.s (cstar P.s) (thetazero P.s)) G p ^ 2
          ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
        ≤ ENNReal.ofReal C * (∫⁻ p, G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_schurOperator_RemK P hd has
  have hhalf : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun G hG => ?_⟩
  have hroot : (ENNReal.ofReal C) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt C) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hC0 hhalf]
  calc (∫⁻ p, SchurTest.TKbarE (RemK P P.s (cstar P.s) (thetazero P.s)) G p ^ 2
          ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ (ENNReal.ofReal C * ∫⁻ p, G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow (hC G hG) hhalf
    _ = (ENNReal.ofReal C) ^ ((1 : ℝ) / 2)
          * (∫⁻ p, G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) :=
        ENNReal.mul_rpow_of_nonneg _ _ hhalf
    _ = ENNReal.ofReal (Real.sqrt C) * (∫⁻ p, G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
        rw [hroot]

/-! ## Item 25 — `lem:P12-profiles`, first claim -/

/-- Joint measurability of `ϱ_T` on the Schur carrier `X d = ℝ × k*`.  The mode factor is countable
with measurable singletons, so `measurable_from_prod_countable_left` reduces this to the
single-fiber measurability `measurable_varrhoT_fiber`, whose only input is P11's landed `hrho`
(measurability in `τ` at each fixed mode, never jointly). -/
theorem measurable_varrhoT (P : LDParameters d) {rho : ℝ → LatticeVec d → ℂ} {T : ℝ}
    (hrho : ∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l) :
    Measurable (varrhoT P rho T) :=
  measurable_from_prod_countable_left fun l => measurable_varrhoT_fiber P hrho l

/-- **`lem:P12-profiles`, first claim — P12 item 25.**  The zero extension of `def:P12-profiles`'s
profile has `L²(ν)` norm exactly `N_b`:

`(∫⁻ ϱ_T² dν)^{1/2} = N_b[ρ](T)`.

**Proof.**  `SchurTest.lintegral_nu_eq` turns the `ν`-integral into `∫⁻_{[0,∞)} ∑_{k≠0}`; Tonelli
(`lintegral_tsum`) exchanges the sum and the integral; the indicator of `(0,T]` collapses `[0,∞)`
to `(0,T]` — this is the `[0,∞)`/`(0,∞)` seam of blueprint risk R10, and it is exact because
`(0,T] ∩ [0,∞) = (0,T]`; and the squared profile `ϱ² = ofReal(⟨τ⟩^{2b}𝒜²‖ρ̂‖²)` is `NbSqMode`'s
integrand.

`SchurTest.Lat d` is literally `{k : LatticeVec d // k ≠ 0}`, the source's `k*` and the index set
of `Volterra.Resolvent.Nb`, so the two sums agree with no coercion seam (`LBL-P07-F4` does not
arise). -/
theorem lintegral_varrhoT_sq (P : LDParameters d) {T : ℝ} (rho : ℝ → LatticeVec d → ℂ)
    (hrho : ∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l) :
    (∫⁻ p, varrhoT P rho T p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      = Volterra.Resolvent.Nb P T rho := by
  have hjb : ∀ tau : ℝ, (jbr tau ^ P.b) ^ 2 = jbr tau ^ (2 * P.b) := by
    intro tau
    rw [← Real.rpow_natCast (jbr tau ^ P.b) 2, ← Real.rpow_mul (jbr_pos tau).le]
    congr 1
    push_cast
    ring
  rw [Volterra.Resolvent.Nb]
  congr 1
  rw [SchurTest.lintegral_nu_eq ((measurable_varrhoT P hrho).pow_const 2),
    lintegral_tsum (fun k : SchurTest.Lat d =>
      ((measurable_varrhoT_fiber P hrho k).pow_const 2).aemeasurable)]
  refine tsum_congr fun k => ?_
  have hsq : ∀ tau : ℝ, varrhoT P rho T (tau, k) ^ 2
      = Set.indicator (Set.Ioc (0 : ℝ) T)
          (fun tau : ℝ => varrho P rho tau k.1 ^ 2) tau := by
    intro tau
    by_cases htau : tau ∈ Set.Ioc (0 : ℝ) T
    · rw [Set.indicator_of_mem htau, varrhoT_apply_of_mem P rho htau k]
    · rw [Set.indicator_of_notMem htau, varrhoT, Set.indicator_of_notMem htau,
        zero_pow (by norm_num)]
  have hinter : Set.Ioc (0 : ℝ) T ∩ Set.Ici (0 : ℝ) = Set.Ioc (0 : ℝ) T :=
    Set.inter_eq_self_of_subset_left (fun x hx => Set.mem_Ici.mpr hx.1.le)
  calc (∫⁻ tau in Set.Ici (0 : ℝ), varrhoT P rho T (tau, k) ^ 2)
      = ∫⁻ tau in Set.Ici (0 : ℝ), Set.indicator (Set.Ioc (0 : ℝ) T)
          (fun tau : ℝ => varrho P rho tau k.1 ^ 2) tau := by
        exact lintegral_congr fun tau => hsq tau
    _ = ∫⁻ tau in Set.Ioc (0 : ℝ) T, varrho P rho tau k.1 ^ 2 := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          hinter]
    _ = Volterra.Resolvent.NbSqMode P T rho k.1 := by
        rw [Volterra.Resolvent.NbSqMode]
        refine lintegral_congr fun tau => ?_
        have hnn : (0 : ℝ) ≤ jbr tau ^ P.b * streamSymbolA P tau k.1 * ‖rho tau k.1‖ :=
          Volterra.Resolvent.wAbs_nonneg P rho k.1 tau
        rw [varrho, ← ENNReal.ofReal_pow hnn]
        congr 1
        rw [mul_pow, mul_pow, hjb tau]

end LandauDamping.Density
