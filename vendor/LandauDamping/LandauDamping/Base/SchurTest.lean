import Mathlib
import AnalysisBase.Geometry.PeriodicBox

/-!
# Operator Schur test on `L^2_t l^2_k`

The abstract operator Schur test on the mixed space `L^2_t l^2_k`: the product-measure
space `nu = (volume.restrict (Ici 0)) (x) count` on `X d = R x Lat d`, the kernel lift
`kernelE`, the row/column sums, the majorant `TKbar`, and the deliverable
`SchurTest.schur_test_l2`.

## Why this lives under `Base/`

Nothing here mentions a Landau-damping object -- no parameters, no echo kernel, no
Vlasov-Poisson field. It is a generic operator-theoretic tool and therefore a **promotion
candidate for `AnalysisBase`** under Phase 4 decision D1 (quarantine locally, promote in
batches). Do not add domain-specific content to this module; that would forfeit the
promotion.

## A naming caution: `X`

`SchurTest.X d = R x Lat d` (time x nonzero mode) is **not** `AnalysisBase`'s
`Geometry.X d = Fin d -> R` (the sup-normed ambient coordinate space). The two are unrelated
and live in different namespaces, so there is no ambiguity unless a module opens both --
but do not open `Geometry` here, and read `X` in this file and its consumers as the
time-mode product. The name was left alone deliberately during migration: `X` is also used
as a bound real variable throughout the echo proofs, so a mechanical rename would have been
unsafe.

## Provenance

Migrated from `PDE/HarmonicAnalysis/SchurTest.lean` at TestProject tag `phase4-reference`.
Statements and proofs verbatim; only imports and this header differ. `PeriodicBox.LatticeVec`
is identical on both sides.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace SchurTest

/-- The nonzero lattice modes `k*` used by the mixed space: nonzero elements of
`PeriodicBox.LatticeVec d = Fin d → ℤ`. -/
abbrev Lat (d : ℕ) : Type := {k : PeriodicBox.LatticeVec d // k ≠ 0}

/-- The ambient point space `ℝ × Lat d` (time × nonzero mode). -/
abbrev X (d : ℕ) : Type := ℝ × Lat d

/-- Time measure: Lebesgue measure restricted to `[0, ∞)`. -/
noncomputable def mu_t : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))

/-- Counting measure on the nonzero modes `Lat d`. -/
noncomputable def count (d : ℕ) : Measure (Lat d) := Measure.count

/-- The Option-B product measure `ν = mu_t ⊗ count` on `X d = ℝ × Lat d`. -/
noncomputable def ν (d : ℕ) : Measure (X d) := mu_t.prod (count d)

/-! ### Cheap side-instances

`Countable (Lat d)` (`Fin d → ℤ` is countable; subtype) and
`MeasurableSingletonClass (Lat d)` synthesize automatically — they are the
foundation of the `count`/`ν` `σ`-finiteness below, so we record the discharge
explicitly here. -/

example (d : ℕ) : Countable (Lat d) := inferInstance
example (d : ℕ) : MeasurableSingletonClass (Lat d) := inferInstance

instance : SigmaFinite mu_t := by
  unfold mu_t; infer_instance

instance (d : ℕ) : SigmaFinite (count d) := by
  unfold count; infer_instance

instance (d : ℕ) : SigmaFinite (ν d) := by
  unfold ν; infer_instance

instance (d : ℕ) : SFinite (ν d) := by
  unfold ν; infer_instance

/-! ### Core definitions -/

/-- The `ℝ≥0∞` lift of the nonnegative kernel `K` (argument order:
output time `t`, source time `τ`, output mode `k`, source mode `ℓ`). -/
noncomputable def kernelE {d : ℕ} (K : ℝ → ℝ → Lat d → Lat d → ℝ)
    (t τ : ℝ) (k ℓ : Lat d) : ℝ≥0∞ :=
  ENNReal.ofReal (K t τ k ℓ)

/-- Row sum `∑'_ℓ ∫⁻_τ K(t,τ,k,ℓ)` (Schur row mass at output mode `k`, time `t`). -/
noncomputable def rowSum {d : ℕ} (K : ℝ → ℝ → Lat d → Lat d → ℝ)
    (t : ℝ) (k : Lat d) : ℝ≥0∞ :=
  ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K t τ k ℓ

/-- Column sum `∑'_k ∫⁻_t K(t,τ,k,ℓ)` (Schur column mass at source mode `ℓ`,
time `τ`). -/
noncomputable def colSum {d : ℕ} (K : ℝ → ℝ → Lat d → Lat d → ℝ)
    (τ : ℝ) (ℓ : Lat d) : ℝ≥0∞ :=
  ∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ), kernelE K t τ k ℓ

/-- The nonnegative majorant operator
`TKbar K h (t,k) = ∑'_ℓ ∫⁻_τ K(t,τ,k,ℓ) · |h(τ,ℓ)|` on `ℝ≥0∞` (always defined). -/
noncomputable def TKbar {d : ℕ} (K : ℝ → ℝ → Lat d → Lat d → ℝ)
    (h : X d → ℂ) (p : X d) : ℝ≥0∞ :=
  ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
    kernelE K p.1 τ p.2 ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞)

/-- The `ℂ`-valued kernel operator
`TK K h (t,k) = ∑'_ℓ ∫_τ K(t,τ,k,ℓ) · h(τ,ℓ) dτ`. -/
noncomputable def TK {d : ℕ} (K : ℝ → ℝ → Lat d → Lat d → ℝ)
    (h : X d → ℂ) (p : X d) : ℂ :=
  ∑' ℓ : Lat d, ∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)

/-- The row hypothesis predicate `∀ t k, rowSum K t k ≤ ENNReal.ofReal A`
(source everywhere-`sup` form). -/
def RowBound {d : ℕ} (K : ℝ → ℝ → Lat d → Lat d → ℝ) (A : ℝ) : Prop :=
  ∀ t k, rowSum K t k ≤ ENNReal.ofReal A

/-- The column hypothesis predicate `∀ τ ℓ, colSum K τ ℓ ≤ ENNReal.ofReal B`
(source everywhere-`sup` form). -/
def ColBound {d : ℕ} (K : ℝ → ℝ → Lat d → Lat d → ℝ) (B : ℝ) : Prop :=
  ∀ τ ℓ, colSum K τ ℓ ≤ ENNReal.ofReal B

/-! ### Foundational nonnegative `ν`-bridge -/

/-- The foundational nonnegative `ν`-bridge: for measurable nonnegative
`G : X d → ℝ≥0∞`, the `ν`-lintegral equals the iterated
`∫⁻_t (∑'_k)`.  Reused by MR-A/MR-B/MR-D. -/
theorem lintegral_nu_eq {d : ℕ} {G : X d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p, G p ∂(ν d) = ∫⁻ t in Set.Ici (0 : ℝ), ∑' k : Lat d, G (t, k) := by
  rw [ν, mu_t]
  rw [lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [count]
  exact lintegral_count' (hG.comp measurable_prodMk_left)

/-! ### Basic measurability helpers -/

/-- Joint measurability of the `ℝ≥0∞` kernel lift on `X d × X d`, from joint
measurability of the real kernel. -/
theorem measurable_kernelE {d : ℕ} {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2)) :
    Measurable (fun p : X d × X d => kernelE K p.1.1 p.2.1 p.1.2 p.2.2) :=
  ENNReal.measurable_ofReal.comp hK

/-- Measurability of a partial `∫⁻` over `[0, ∞)` in the remaining variable `x`,
from joint measurability of the integrand.  Wraps
`Measurable.lintegral_prod_right'` at the `σ`-finite measure
`volume.restrict (Set.Ici 0)`.  The archetype for the `∫⁻_τ` layers of
`rowSum`/`colSum`/`TKbar`. -/
theorem measurable_setLIntegral_Ici {d : ℕ} {f : X d → ℝ → ℝ≥0∞}
    (hf : Measurable (fun p : X d × ℝ => f p.1 p.2)) :
    Measurable (fun x : X d => ∫⁻ τ in Set.Ici (0 : ℝ), f x τ) :=
  hf.lintegral_prod_right' (ν := volume.restrict (Set.Ici (0 : ℝ)))

/-- Measurability of the `∑'_ℓ ∫⁻_τ`-shaped functions (`rowSum`/`TKbar` layer):
a countable `ℝ≥0∞`-sum of partial `∫⁻` integrals is measurable. -/
theorem measurable_tsum_setLIntegral_Ici {d : ℕ} {f : X d → ℝ → Lat d → ℝ≥0∞}
    (hf : ∀ ℓ : Lat d, Measurable (fun p : X d × ℝ => f p.1 p.2 ℓ)) :
    Measurable (fun x : X d => ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), f x τ ℓ) :=
  Measurable.tsum fun ℓ => measurable_setLIntegral_Ici (hf ℓ)

/-! ### MR-A: nonnegative Fubini/Tonelli order-swap

The foundational order-swap `prop:pre-a-fubini`, stated in the **generalized**
weighted form (packet-audit Risk 1, option (a)): an arbitrary nonnegative
jointly-measurable `F : X d → X d → ℝ≥0∞` may have its `(t,k)`- and
`(τ,ℓ)`-iterations swapped.  Everything stays on `ℝ≥0∞` (`lintegral`/`tsum`),
so the identity is unconditional — no integrability side-conditions.  The
assembly (M005) applies this with `F (t,k) (τ,ℓ) = kernelE K t τ k ℓ · |h(τ,ℓ)|²`,
where `|h|²` depends on the *inner* `(τ,ℓ)` and cannot be factored out before
the swap; hence the generic-`F` statement rather than the bare-kernel one. -/

/-- The iterated-to-`ν` bridge in `∑'∫⁻` order: for measurable nonnegative
`G : X d → ℝ≥0∞`, the outer iterate `∑'_k ∫⁻_t G (t,k)` equals `∫⁻ p, G p ∂ν`.
This is `lintegral_nu_eq` composed with the `∫⁻`/`∑'` interchange
(`lintegral_tsum`) that turns `∫⁻_t ∑'_k` into `∑'_k ∫⁻_t`. -/
theorem tsum_setLIntegral_eq_lintegral_nu {d : ℕ} {G : X d → ℝ≥0∞}
    (hG : Measurable G) :
    (∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ), G (t, k)) = ∫⁻ p, G p ∂(ν d) := by
  have hmeas : ∀ k : Lat d,
      AEMeasurable (fun t : ℝ => G (t, k)) (volume.restrict (Set.Ici (0 : ℝ))) :=
    fun k => (hG.comp (measurable_prodMk_right (y := k))).aemeasurable
  rw [lintegral_nu_eq hG, lintegral_tsum hmeas]

private theorem tsum_setLIntegral_eq_lintegral_nu_left {d : ℕ} {F : X d → X d → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (p : X d) :
    (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), F p (τ, ℓ)) = ∫⁻ q, F p q ∂(ν d) :=
  tsum_setLIntegral_eq_lintegral_nu (d := d) (G := F p)
    (hF.comp measurable_prodMk_left)

/-- **MR-A** (`prop:pre-a-fubini`, generalized weighted form): for any
nonnegative jointly-measurable `F : X d → X d → ℝ≥0∞`,
`∑'_k ∫⁻_t (∑'_ℓ ∫⁻_τ F (t,k) (τ,ℓ)) = ∑'_ℓ ∫⁻_τ (∑'_k ∫⁻_t F (t,k) (τ,ℓ))`,
an identity in `[0,∞]`.  Route: rewrite each iterated `∑'∫⁻` as a `ν`-lintegral
via `tsum_setLIntegral_eq_lintegral_nu` (built on the M001 bridge), swap the two
`ν`-lintegrals with `lintegral_lintegral_swap` (`SFinite (ν d)`), and rewrite
back.  Unconditional — nonnegativity on `ℝ≥0∞` removes all integrability
side-conditions.  Applied by M005 with `F = kernelE K · |h|²`. -/
theorem tsum_setLIntegral_swap {d : ℕ} {F : X d → X d → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ),
        ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), F (t, k) (τ, ℓ))
      = ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
          ∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ), F (t, k) (τ, ℓ) := by
  let left : X d → ℝ≥0∞ := fun p => ∫⁻ q, F p q ∂(ν d)
  let right : X d → ℝ≥0∞ := fun q => ∫⁻ p, F p q ∂(ν d)
  have hLeft : Measurable left := hF.lintegral_prod_right (ν := ν d)
  have hRight : Measurable right := hF.lintegral_prod_left (μ := ν d)
  have hLeftFiber (p : X d) :
      (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), F p (τ, ℓ)) = left p :=
    tsum_setLIntegral_eq_lintegral_nu_left (F := F) hF p
  have hRightFiber (q : X d) :
      (∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ), F (t, k) q) = right q :=
    tsum_setLIntegral_eq_lintegral_nu (d := d) (G := fun p => F p q)
      (hF.comp measurable_prodMk_right)
  calc
    _ = ∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ), left (t, k) :=
      tsum_congr fun k => lintegral_congr fun t => hLeftFiber (t, k)
    _ = ∫⁻ p, left p ∂(ν d) := tsum_setLIntegral_eq_lintegral_nu hLeft
    _ = ∫⁻ q, right q ∂(ν d) :=
      lintegral_lintegral_swap (μ := ν d) (ν := ν d) (f := F) hF.aemeasurable
    _ = ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), right (τ, ℓ) :=
      (tsum_setLIntegral_eq_lintegral_nu hRight).symm
    _ = _ := tsum_congr fun ℓ => lintegral_congr fun τ => (hRightFiber (τ, ℓ)).symm

/-! ### MR-B: pointwise weighted Cauchy–Schwarz (CS-A form)

`lemma_002` (CS-A) of the packet: at a fixed output point `(t,k)`, the squared
majorant `TKbar (t,k)^2` is controlled by the row constant `A` times the
`K`-weighted energy `∑'_ℓ ∫⁻_τ K · |h|²`.  This is Cauchy–Schwarz applied in the
weighted space, encoded (representation choice §2, Route B) as the direct `√K`
split `a = √(kernelE)`, `b = √(kernelE)·|h|` against the combined measure
`ν = mu_t ⊗ count`, feeding `ENNReal.lintegral_mul_le_Lp_mul_Lq` at
`HolderConjugate 2 2`.  The `∫⁻ ∂ν` on both sides is identified with the
`∑'_ℓ ∫⁻_τ` shape (used by `TKbar`/`rowSum`) via the M001/M002 `ν`-bridge
`tsum_setLIntegral_eq_lintegral_nu` (source-side `(τ,ℓ)` copy).  No bespoke
weight measure `ρ_{t,k}` is constructed.

Everything stays on `ℝ≥0∞`, so the estimate is unconditional (the `√·√ = id`
identity is automatic on the nonnegative cone).  `h` enters only through `|h|`,
so no phase issues; the `Measurable h` hypothesis (rather than `MemLp`/a.e.) is a
deliberate interface choice for this internal pointwise lemma — the a.e. bridge
to `MemLp h` is discharged downstream (M006/M007) via a measurable representative,
never here. -/

/-- **MR-B** (`lemma_002`, CS-A form), pointwise in `(t,k)` on `ℝ≥0∞`: under the
row bound `rowSum K t k ≤ ENNReal.ofReal A`,
`TKbar K h (t,k)^2 ≤ ENNReal.ofReal A · ∑'_ℓ ∫⁻_τ kernelE K t τ k ℓ · |h(τ,ℓ)|²`.
Proof: Cauchy–Schwarz (`ENNReal.lintegral_mul_le_Lp_mul_Lq`, `HolderConjugate 2 2`)
with the `√K` split against `ν`, the M001/M002 `ν`-bridge on both factors, then
squaring and the row bound.  Consumed by the core `L²` inequality (M005). -/
theorem TKbar_sq_le {d : ℕ} {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    {h : X d → ℂ} (hh : Measurable h) {A : ℝ} (t : ℝ) (k : Lat d)
    (hrow : rowSum K t k ≤ ENNReal.ofReal A) :
    (TKbar K h (t, k)) ^ 2
      ≤ ENNReal.ofReal A
        * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
            kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 := by
  -- Fixed-`(t,k)` measurability of the source-fiber kernel and of `‖h‖`.
  have hφ : Measurable (fun q : X d => (((t, k) : X d), q)) := measurable_prodMk_left
  have hKq : Measurable (fun q : X d => K t q.1 k q.2) := hK.comp hφ
  have hkE : Measurable (fun q : X d => kernelE K t q.1 k q.2) :=
    ENNReal.measurable_ofReal.comp hKq
  have hnorm : Measurable (fun q : X d => (‖h q‖₊ : ℝ≥0∞)) := hh.nnnorm.coe_nnreal_ennreal
  have hGfg : Measurable (fun q : X d => kernelE K t q.1 k q.2 * (‖h q‖₊ : ℝ≥0∞)) :=
    hkE.mul hnorm
  have hGh2 : Measurable (fun q : X d => kernelE K t q.1 k q.2 * (‖h q‖₊ : ℝ≥0∞) ^ 2) :=
    hkE.mul (hnorm.pow_const 2)
  -- Square-root bookkeeping on `ℝ≥0∞` (unconditional; nonnegativity is automatic).
  have hww : ∀ x : ℝ≥0∞, x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 from by norm_num, ENNReal.rpow_one]
  have hsq : ∀ x : ℝ≥0∞, (x ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = x := by
    intro x
    rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 from by norm_num, ENNReal.rpow_one]
  have hsqn : ∀ x : ℝ≥0∞, (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
    intro x
    rw [pow_two, hww]
  -- Hölder (Cauchy–Schwarz, `p = q = 2`) with the direct `√K` split `a, b`.
  have hpq : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  set f : X d → ℝ≥0∞ := fun q => (kernelE K t q.1 k q.2) ^ ((1 : ℝ) / 2) with hf_def
  set g : X d → ℝ≥0∞ := fun q => (kernelE K t q.1 k q.2) ^ ((1 : ℝ) / 2) * (‖h q‖₊ : ℝ≥0∞)
    with hg_def
  have hf_meas : Measurable f := by
    rw [hf_def]; exact ENNReal.continuous_rpow_const.measurable.comp hkE
  have hg_meas : Measurable g := by
    rw [hg_def]; exact (ENNReal.continuous_rpow_const.measurable.comp hkE).mul hnorm
  have hol :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq (ν d) hpq hf_meas.aemeasurable hg_meas.aemeasurable
  -- The three `ν`-bridge identifications (`∑'∫⁻ = ∫⁻ ∂ν`, source-side `(τ,ℓ)` copy).
  have eTK : TKbar K h (t, k) = ∫⁻ q, kernelE K t q.1 k q.2 * (‖h q‖₊ : ℝ≥0∞) ∂(ν d) := by
    unfold TKbar
    exact tsum_setLIntegral_eq_lintegral_nu (d := d)
      (G := fun q => kernelE K t q.1 k q.2 * (‖h q‖₊ : ℝ≥0∞)) hGfg
  have eRow : rowSum K t k = ∫⁻ q, kernelE K t q.1 k q.2 ∂(ν d) := by
    unfold rowSum
    exact tsum_setLIntegral_eq_lintegral_nu (d := d) (G := fun q => kernelE K t q.1 k q.2) hkE
  have eH2 : (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
        kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2)
      = ∫⁻ q, kernelE K t q.1 k q.2 * (‖h q‖₊ : ℝ≥0∞) ^ 2 ∂(ν d) :=
    tsum_setLIntegral_eq_lintegral_nu (d := d)
      (G := fun q => kernelE K t q.1 k q.2 * (‖h q‖₊ : ℝ≥0∞) ^ 2) hGh2
  -- Pointwise identifications of the Hölder integrands with the `G`'s.
  have cfg_int : ∫⁻ a, (f * g) a ∂(ν d)
      = ∫⁻ q, kernelE K t q.1 k q.2 * (‖h q‖₊ : ℝ≥0∞) ∂(ν d) := by
    refine lintegral_congr fun a => ?_
    simp only [Pi.mul_apply, hf_def, hg_def]
    rw [← mul_assoc, hww]
  have crow_int : ∫⁻ a, f a ^ (2 : ℝ) ∂(ν d) = ∫⁻ q, kernelE K t q.1 k q.2 ∂(ν d) := by
    refine lintegral_congr fun a => ?_
    simp only [hf_def]
    exact hsq _
  have ch2_int : ∫⁻ a, g a ^ (2 : ℝ) ∂(ν d)
      = ∫⁻ q, kernelE K t q.1 k q.2 * (‖h q‖₊ : ℝ≥0∞) ^ 2 ∂(ν d) := by
    refine lintegral_congr fun a => ?_
    simp only [hg_def]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq]
    have hcast : (‖h a‖₊ : ℝ≥0∞) ^ (2 : ℝ) = (‖h a‖₊ : ℝ≥0∞) ^ (2 : ℕ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.rpow_natCast]
    exact congrArg (kernelE K t a.1 k a.2 * ·) hcast
  -- Cauchy–Schwarz in the `∫⁻ ∂ν` form, then back to `∑'∫⁻`.
  have key : TKbar K h (t, k)
      ≤ (rowSum K t k) ^ ((1 : ℝ) / 2)
        * (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
            kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2) := by
    calc TKbar K h (t, k) = ∫⁻ a, (f * g) a ∂(ν d) := eTK.trans cfg_int.symm
      _ ≤ (∫⁻ a, f a ^ (2 : ℝ) ∂(ν d)) ^ ((1 : ℝ) / 2)
            * (∫⁻ a, g a ^ (2 : ℝ) ∂(ν d)) ^ ((1 : ℝ) / 2) := hol
      _ = (∫⁻ q, kernelE K t q.1 k q.2 ∂(ν d)) ^ ((1 : ℝ) / 2)
            * (∫⁻ q, kernelE K t q.1 k q.2 * (‖h q‖₊ : ℝ≥0∞) ^ 2 ∂(ν d)) ^ ((1 : ℝ) / 2) := by
          exact congrArg₂ (· * ·)
            (congrArg (· ^ ((1 : ℝ) / 2)) crow_int)
            (congrArg (· ^ ((1 : ℝ) / 2)) ch2_int)
      _ = (rowSum K t k) ^ ((1 : ℝ) / 2)
            * (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
                kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2) :=
          congrArg₂ (· * ·)
            (congrArg (· ^ ((1 : ℝ) / 2)) eRow.symm)
            (congrArg (· ^ ((1 : ℝ) / 2)) eH2.symm)
  -- Square both sides, collapse `(·^(1/2))^2`, and apply the row bound.
  calc (TKbar K h (t, k)) ^ 2
      ≤ ((rowSum K t k) ^ ((1 : ℝ) / 2)
          * (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
              kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left' key 2
    _ = rowSum K t k
          * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
              kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 := by
        rw [mul_pow, hsqn, hsqn]
    _ ≤ ENNReal.ofReal A
          * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
              kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 :=
        mul_le_mul_left hrow _

/-! ### MR-D: Tonelli bridge to the `L²_t ℓ²_k` norm (standalone, off critical path)

`lemma_004` of the packet: the scalar product-`L²(ν)` norm re-dressed as the paper's
mixed `L²_t ℓ²_k` norm.  This is the downstream interface documentation (`92` Q5): it is
**not** on the critical path — the assembly (M005/M007) uses the generic M001 bridge
`lintegral_nu_eq` directly, not this `‖h‖²`-specialization.

Two statements: the unconditional `ℝ≥0∞` integral identity (`lintegral_nnnorm_sq_nu_eq`),
which is exactly the M001 `ν`-bridge specialized to `G = ‖h‖₊²`; and its `eLpNorm`
corollary (`eLpNorm_two_eq_mixed`) rewriting `eLpNorm h 2 ν` into the
`(∫⁻_t ∑'_k |h(t,k)|²)^{1/2}` form, i.e. `‖h‖_{L²_t ℓ²_k}`.  No constant (exact identity). -/

/-- **MR-D** (`lemma_004`, integral form): for measurable `h : X d → ℂ`, the `ν`-lintegral
of `‖h‖²` equals the iterated `∫⁻_t ∑'_k |h(t,k)|²` — the `L²_t ℓ²_k` energy.  This is the
M001 nonnegative `ν`-bridge `lintegral_nu_eq` specialized to `G = fun p => ‖h p‖₊²`.
Unconditional on `[0,∞]` (no integrability side-conditions). -/
theorem lintegral_nnnorm_sq_nu_eq {d : ℕ} {h : X d → ℂ} (hh : Measurable h) :
    (∫⁻ p, (‖h p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d))
      = ∫⁻ t in Set.Ici (0 : ℝ), ∑' k : Lat d, (‖h (t, k)‖₊ : ℝ≥0∞) ^ 2 :=
  lintegral_nu_eq (hh.nnnorm.coe_nnreal_ennreal.pow_const 2)

/-- **MR-D** (`lemma_004`, `eLpNorm` corollary): for measurable `h : X d → ℂ`,
`eLpNorm h 2 ν = (∫⁻_t ∑'_k |h(t,k)|²)^{1/2}`, i.e. the scalar `L²(ν)` seminorm equals the
paper's mixed `‖h‖_{L²_t ℓ²_k}`.  Route: unfold `eLpNorm` at `p = 2` via
`eLpNorm_eq_lintegral_rpow_enorm`, then apply the integral identity
`lintegral_nnnorm_sq_nu_eq`.  Documents the P06 consumption interface (`92` Q5). -/
theorem eLpNorm_two_eq_mixed {d : ℕ} {h : X d → ℂ} (hh : Measurable h) :
    eLpNorm h 2 (ν d)
      = (∫⁻ t in Set.Ici (0 : ℝ),
          ∑' k : Lat d, (‖h (t, k)‖₊ : ℝ≥0∞) ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hh.aestronglyMeasurable,
    ← lintegral_nnnorm_sq_nu_eq hh]
  simp only [ENNReal.toReal_ofNat]
  refine congrArg (· ^ ((1 : ℝ) / 2)) ?_
  refine lintegral_congr fun p => ?_
  rw [enorm_eq_nnnorm, ← ENNReal.rpow_natCast (‖h p‖₊ : ℝ≥0∞) 2]
  norm_num

/-! ### MR-C core: the `L²` majorant inequality on `ℝ≥0∞` (assembly Steps 2–4)

The heart of the Schur test (`06` Steps 2–4, `lemma_003` core estimate), on the
nonnegative cone `ℝ≥0∞` (no casts to `eLpNorm` yet — those land at M007):
$$\int_0^\infty\!\sum_{k}\bar T(t,k)^2\,\dd t\ \le\ AB\ \int \|h\|^2\,\dd\nu.$$

Chain:
* **Step 2** (`06` §Step 2): the pointwise CS-A bound `TKbar_sq_le` (MR-B) lifted
  through `lintegral_mono` + `ENNReal.tsum_le_tsum`, then the row constant `A` pulled
  out of the `∑'_k`/`∫⁻_t` (`ENNReal.tsum_mul_left`, `lintegral_const_mul'`) and the
  `∫⁻_t ∑'_k` reordered to `∑'_k ∫⁻_t` (`lintegral_tsum`);
* **Step 3** (`06` §Step 3): the generic nonnegative order-swap `tsum_setLIntegral_swap`
  (MR-A) applied to the weighted integrand `F (t,k) (τ,ℓ) = kernelE K t τ k ℓ · |h(τ,ℓ)|²`,
  moving the `(t,k)`-integration innermost;
* **Step 4** (`06` §Step 4): factor `|h(τ,ℓ)|²` out of the inner `∑'_k ∫⁻_t`, whose
  remainder is exactly `colSum K τ ℓ ≤ ENNReal.ofReal B`; then pull `B` out and collapse
  `∑'_ℓ ∫⁻_τ |h(τ,ℓ)|² = ∫⁻ ‖h‖² ∂ν` via the source-side M001/M002 `ν`-bridge
  `tsum_setLIntegral_eq_lintegral_nu`.

Finally `ENNReal.ofReal A * ENNReal.ofReal B = ENNReal.ofReal (A*B)`
(`ENNReal.ofReal_mul`, needs `0 ≤ A`).  Everything on `ℝ≥0∞`: unconditional, no
integrability side-conditions.  The `Measurable h` hypothesis (not `MemLp`) is the
same internal-interface choice as MR-B (M003); the a.e. bridge to `MemLp h` lands
downstream (M006/M007). -/

/-- **MR-C core** (`06` Steps 2–4, `lemma_003` core estimate) on `ℝ≥0∞`: under the row
bound `A` and column bound `B`,
`∫⁻_t ∑'_k TKbar(t,k)² ≤ ENNReal.ofReal (A*B) · ∫⁻ ‖h‖₊² ∂ν`.
Pure nonnegative estimate (no `eLpNorm` casts); consumed by the boundedness/`MemLp`
milestone (M006) and the deliverable `schur_test_l2` (M007). -/
theorem lintegral_tsum_TKbar_sq_le {d : ℕ} {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    {h : X d → ℂ} (hh : Measurable h) {A B : ℝ} (hA : 0 ≤ A)
    (hrow : RowBound K A) (hcol : ColBound K B) :
    (∫⁻ t in Set.Ici (0 : ℝ), ∑' k : Lat d, (TKbar K h (t, k)) ^ 2)
      ≤ ENNReal.ofReal (A * B) * ∫⁻ p, (‖h p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d) := by
  -- uncurry measurability of the weighted integrand `F (t,k) (τ,ℓ) = kernelE · |h(τ,ℓ)|²`.
  have hF : Measurable (Function.uncurry
      (fun (p q : X d) => kernelE K p.1 q.1 p.2 q.2 * (‖h q‖₊ : ℝ≥0∞) ^ 2)) := by
    have hm : Measurable (fun w : X d × X d =>
        kernelE K w.1.1 w.2.1 w.1.2 w.2.2 * (‖h w.2‖₊ : ℝ≥0∞) ^ 2) :=
      (ENNReal.measurable_ofReal.comp hK).mul
        ((hh.comp measurable_snd).nnnorm.coe_nnreal_ennreal.pow_const 2)
    exact hm
  let F : X d → X d → ℝ≥0∞ :=
    fun p q => kernelE K p.1 q.1 p.2 q.2 * (‖h q‖₊ : ℝ≥0∞) ^ 2
  let W : X d → ℝ≥0∞ :=
    fun p => ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), F p (τ, ℓ)
  have hF' : Measurable (Function.uncurry F) := hF
  have hW (p : X d) : W p = ∫⁻ q, F p q ∂(ν d) :=
    tsum_setLIntegral_eq_lintegral_nu_left (F := F) hF' p
  have hWmeas : Measurable W := by
    have hm : Measurable (fun p : X d => ∫⁻ q, F p q ∂(ν d)) :=
      Measurable.lintegral_prod_right (ν := ν d) (f := F) hF'
    exact (funext hW).symm ▸ hm
  have hWk (k : Lat d) :
      AEMeasurable (fun t : ℝ => W (t, k)) (volume.restrict (Set.Ici (0 : ℝ))) :=
    (hWmeas.comp (measurable_prodMk_right (y := k))).aemeasurable
  have hswap := tsum_setLIntegral_swap (d := d) (F := F) hF'
  -- Step 4 inner: factor `|h(τ,ℓ)|²`, absorb `colSum ≤ ofReal B`.
  have h3 : ∀ (τ : ℝ) (ℓ : Lat d),
      (∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ),
          kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2)
        ≤ (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 * ENNReal.ofReal B := by
    intro τ ℓ
    have hcnst : ((‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2) ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    calc (∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ), kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2)
        = ∑' k : Lat d, (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 * ∫⁻ t in Set.Ici (0 : ℝ), kernelE K t τ k ℓ := by
          refine tsum_congr fun k => ?_
          exact (lintegral_congr fun t => mul_comm (kernelE K t τ k ℓ) _).trans
            (lintegral_const_mul' _ (fun t => kernelE K t τ k ℓ) hcnst)
      _ = (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 * ∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ), kernelE K t τ k ℓ :=
          ENNReal.tsum_mul_left
      _ ≤ (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 * ENNReal.ofReal B :=
          mul_le_mul_right (hcol τ ℓ) _
  -- Step 4 outer: pull `B` out, collapse `∑'_ℓ ∫⁻_τ |h|² = ∫⁻ ‖h‖² ∂ν`.
  have h4 : (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
        (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 * ENNReal.ofReal B)
        = ENNReal.ofReal B * ∫⁻ p, (‖h p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d) := by
    calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 * ENNReal.ofReal B)
        = ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal B * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 := by
          refine tsum_congr fun ℓ => lintegral_congr fun τ => ?_
          rw [mul_comm]
      _ = ∑' ℓ : Lat d, ENNReal.ofReal B * ∫⁻ τ in Set.Ici (0 : ℝ), (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 := by
          refine tsum_congr fun ℓ => ?_
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal B * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal B * ∫⁻ p, (‖h p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d) :=
          congrArg (ENNReal.ofReal B * ·)
            (tsum_setLIntegral_eq_lintegral_nu (d := d)
              (G := fun p => (‖h p‖₊ : ℝ≥0∞) ^ 2)
              (hh.nnNorm.coe_nnreal_ennreal.pow_const 2))
  -- Assembly.
  calc (∫⁻ t in Set.Ici (0 : ℝ), ∑' k : Lat d, (TKbar K h (t, k)) ^ 2)
      ≤ ∫⁻ t in Set.Ici (0 : ℝ), ∑' k : Lat d,
          ENNReal.ofReal A * W (t, k) := by
        refine lintegral_mono fun t => ENNReal.tsum_le_tsum fun k => ?_
        exact TKbar_sq_le hK hh t k (hrow t k)
    _ = ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal A *
          ∑' k : Lat d, W (t, k) := by
        refine lintegral_congr fun t => ?_
        exact ENNReal.tsum_mul_left
    _ = ENNReal.ofReal A * ∫⁻ t in Set.Ici (0 : ℝ),
          ∑' k : Lat d, W (t, k) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal A * ∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ),
          W (t, k) :=
        congrArg (ENNReal.ofReal A * ·) (lintegral_tsum hWk)
    _ = ENNReal.ofReal A * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
          ∑' k : Lat d, ∫⁻ t in Set.Ici (0 : ℝ),
            kernelE K t τ k ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 :=
        congrArg (ENNReal.ofReal A * ·) hswap
    _ ≤ ENNReal.ofReal A * ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
          (‖h (τ, ℓ)‖₊ : ℝ≥0∞) ^ 2 * ENNReal.ofReal B :=
        mul_le_mul_right (tsum_le_tsum fun ℓ => lintegral_mono fun τ => h3 τ ℓ) _
    _ = ENNReal.ofReal A * (ENNReal.ofReal B * ∫⁻ p, (‖h p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d)) :=
        congrArg (ENNReal.ofReal A * ·) h4
    _ = ENNReal.ofReal (A * B) * ∫⁻ p, (‖h p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hA]

/-! ### MR-C well-definedness (`06` Step 0 / `lemma_003` "Hidden steps"), M006

The Q1 well-definedness obligation — the source clause *"whenever the sum/integral converge"*
(`02` D3 `SOURCE_GAP`) — proved **inside** MR-C, never assumed as a hypothesis.  Three pieces:

* the **majorant→operator triangle bridge** `‖TK K h (t,k)‖ ≤ TKbar K h (t,k)` (`06` Step 0):
  pointwise **everywhere** on `ℝ≥0∞`, needing only `0 ≤ K` (so `‖(K:ℂ)‖ₑ = kernelE`);
* the **a.e.-finiteness** of `TKbar`: from M005, `∫⁻ TKbar² ∂ν ≤ ofReal(A·B)·∫⁻‖h‖² < ∞`
  (finite when `h ∈ L²` and `A,B < ∞`), hence `TKbar < ∞` `ν`-a.e., hence the `ℓ`-sum defining
  `TK K h` is `ν`-a.e. summable;
* the **membership** `MemLp (TK K h) 2 ν`: `AEStronglyMeasurable (TK K h) ν` from the a.e.-summable
  partial-sum limit (`aestronglyMeasurable_of_tendsto_ae` over `Finset (Lat d)`, since Mathlib has
  no bare `Measurable`-`tsum` for a `ℂ`-valued series), and `eLpNorm (TK K h) 2 ν < ∞` from the
  triangle bridge + the finite `∫⁻ TKbar²`.

**Interface note.** Like MR-B (M003) and the core inequality (M005), these carry `Measurable h`
(and `MemLp h 2 ν` for the finiteness).  The reduction from a bare `MemLp h` (a.e.-measurable, no
representative) to a measurable representative `h.mk` — with `TK K h =ᵐ TK K h.mk` via the per-`ℓ`
`mu_t`-a.e. equality — is the deliverable's job (M007), consistent with the `Measurable h` interface
threaded through M003/M005. -/

/-- Measurability of the nonnegative majorant `TKbar K h`, from joint measurability of the kernel
and measurability of `h`.  Same `measurable_tsum_setLIntegral_Ici` (M001) route as the M005
integrand, at the `‖h‖¹` weight.  Consumed by the `∫⁻ TKbar²` finiteness (M006). -/
theorem measurable_TKbar {d : ℕ} {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    {h : X d → ℂ} (hh : Measurable h) :
    Measurable (TKbar K h) := by
  refine measurable_tsum_setLIntegral_Ici
    (f := fun (x : X d) (τ : ℝ) (ℓ : Lat d) => kernelE K x.1 τ x.2 ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞))
    (fun ℓ => ?_)
  exact (ENNReal.measurable_ofReal.comp
      (hK.comp (show Measurable (fun w : X d × ℝ => ((w.1, (w.2, ℓ)) : X d × X d)) by
        fun_prop))).mul
    ((hh.comp (show Measurable (fun w : X d × ℝ => ((w.2, ℓ) : X d)) by
      fun_prop)).nnnorm.coe_nnreal_ennreal)

/-- **MR-C well-definedness, majorant→operator bridge** (`06` Step 0, `lemma_003` "Hidden steps"):
the pointwise triangle inequality `‖TK K h (t,k)‖ ≤ TKbar K h (t,k)` on `ℝ≥0∞`, **everywhere**
(no a.e./integrability side-condition).  Route: `‖∑'_ℓ …‖ₑ ≤ ∑'_ℓ ‖…‖ₑ`
(`enorm_tsum_le_tsum_enorm`), then per `ℓ`, `‖∫_τ (K·h)‖ₑ ≤ ∫⁻_τ ‖K·h‖ₑ`
(`enorm_integral_le_lintegral_enorm`), then `‖(K:ℂ)·h‖ₑ = kernelE · ‖h‖ₑ` using `0 ≤ K`
(`‖(K:ℂ)‖ₑ = ENNReal.ofReal K = kernelE`).  This is the only place the nonnegativity `0 ≤ K` is
used (M003/M005 stay on `kernelE = ofReal K` throughout). -/
theorem enorm_TK_le_TKbar {d : ℕ} {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK0 : ∀ t τ k ℓ, 0 ≤ K t τ k ℓ) (h : X d → ℂ) (p : X d) :
    (‖TK K h p‖₊ : ℝ≥0∞) ≤ TKbar K h p := by
  rw [← enorm_eq_nnnorm]
  calc ‖∑' ℓ : Lat d, ∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)‖ₑ
      ≤ ∑' ℓ : Lat d, ‖∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)‖ₑ :=
        enorm_tsum_le_tsum_enorm
    _ ≤ ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ),
          kernelE K p.1 τ p.2 ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun ℓ => ?_
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        refine le_of_eq (lintegral_congr fun τ => ?_)
        rw [enorm_mul]
        congr 1
        show ‖(K p.1 τ p.2 ℓ : ℂ)‖ₑ = ENNReal.ofReal (K p.1 τ p.2 ℓ)
        rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hK0 _ _ _ _)]
    _ = TKbar K h p := rfl

/-- **MR-C well-definedness, membership** (`06` Step 0, discharges the `02` D3 `SOURCE_GAP`):
under the Schur hypotheses and `MemLp h 2 ν`, the operator `TK K h` lies in `L²(ν)`.  Proof:
`∫⁻ TKbar² ∂ν = ∫⁻_t ∑'_k TKbar² ≤ ofReal(A·B)·∫⁻‖h‖² < ∞` (M001 bridge + M005), so `TKbar < ∞`
`ν`-a.e., whence the `ℓ`-series `∑'_ℓ ∫_τ K·h` is `ν`-a.e. summable (its `enorm`-`tsum` is
`≤ TKbar`); `AEStronglyMeasurable (TK K h) ν` then follows from the a.e. limit of the (strongly
measurable) `Finset`-partial sums, and `eLpNorm (TK K h) 2 ν ≤ (∫⁻ TKbar²)^{1/2} < ∞` from the
triangle bridge.  Carries `Measurable h` (M003/M005 interface); the `MemLp h`→representative
reduction is M007's. -/
theorem memLp_TK {d : ℕ} {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    (hK0 : ∀ t τ k ℓ, 0 ≤ K t τ k ℓ) {h : X d → ℂ} (hh : Measurable h)
    {A B : ℝ} (hA : 0 ≤ A) (hrow : RowBound K A) (hcol : ColBound K B)
    (hmem : MemLp h 2 (ν d)) :
    MemLp (TK K h) 2 (ν d) := by
  -- finiteness of the `L²` energy of `h`.
  have hh_fin : ∫⁻ p, (‖h p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d) < ∞ := by
    have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (μ := ν d) (f := h) (p := 2) (by norm_num) (by norm_num) hmem.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofNat] at hlt
    refine lt_of_le_of_lt (le_of_eq ?_) hlt
    refine lintegral_congr fun p => ?_
    rw [enorm_eq_nnnorm, ← ENNReal.rpow_natCast (‖h p‖₊ : ℝ≥0∞) 2]
    norm_num
  -- measurability of the majorant and finiteness of `∫⁻ TKbar²`.
  have hTKbar_meas : Measurable (TKbar K h) := measurable_TKbar hK hh
  have hM : ∫⁻ p, (TKbar K h p) ^ 2 ∂(ν d) < ∞ := by
    rw [lintegral_nu_eq (hTKbar_meas.pow_const 2)]
    exact lt_of_le_of_lt (lintegral_tsum_TKbar_sq_le hK hh hA hrow hcol)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_fin)
  -- `TKbar < ∞` `ν`-a.e. (from the finite `∫⁻ TKbar²`).
  have hTKbar_ae : ∀ᵐ p ∂(ν d), TKbar K h p < ∞ := by
    have hsq : ∀ᵐ p ∂(ν d), (TKbar K h p) ^ 2 < ∞ :=
      ae_lt_top (hTKbar_meas.pow_const 2) hM.ne
    filter_upwards [hsq] with p hp
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc] at hp
    simp at hp
  -- each `ℓ`-fiber integral is strongly measurable (parametrized Bochner integral).
  have hFℓ_sm : ∀ ℓ : Lat d, StronglyMeasurable
      (fun p : X d => ∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)) := by
    intro ℓ
    have hjoint : Measurable
        (fun w : X d × ℝ => (K w.1.1 w.2 w.1.2 ℓ : ℂ) * h (w.2, ℓ)) := by
      refine (Complex.continuous_ofReal.measurable.comp
        (hK.comp (show Measurable (fun w : X d × ℝ => ((w.1, (w.2, ℓ)) : X d × X d)) by
          fun_prop))).mul ?_
      exact hh.comp (show Measurable (fun w : X d × ℝ => ((w.2, ℓ) : X d)) by fun_prop)
    exact hjoint.stronglyMeasurable.integral_prod_right'
  -- `ν`-a.e. summability of the `ℓ`-series defining `TK K h`.
  have hae_summable : ∀ᵐ p ∂(ν d), Summable
      (fun ℓ : Lat d => ∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)) := by
    filter_upwards [hTKbar_ae] with p hp
    have hbound : (∑' ℓ : Lat d,
        (‖∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)‖₊ : ℝ≥0∞)) ≤ TKbar K h p := by
      refine ENNReal.tsum_le_tsum fun ℓ => ?_
      calc (‖∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)‖₊ : ℝ≥0∞)
          = ‖∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)‖ₑ := (enorm_eq_nnnorm _).symm
        _ ≤ ∫⁻ τ in Set.Ici (0 : ℝ), ‖(K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K p.1 τ p.2 ℓ * (‖h (τ, ℓ)‖₊ : ℝ≥0∞) := by
            refine lintegral_congr fun τ => ?_
            rw [enorm_mul]
            congr 1
            show ‖(K p.1 τ p.2 ℓ : ℂ)‖ₑ = ENNReal.ofReal (K p.1 τ p.2 ℓ)
            rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hK0 _ _ _ _)]
    have hne : (∑' ℓ : Lat d,
        (‖∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ)‖₊ : ℝ≥0∞)) ≠ ∞ :=
      ne_top_of_le_ne_top hp.ne hbound
    exact (ENNReal.tsum_coe_ne_top_iff_summable.mp hne).of_nnnorm
  -- `AEStronglyMeasurable (TK K h) ν` as an a.e. limit of `Finset`-partial sums.
  have haesm : AEStronglyMeasurable (TK K h) (ν d) := by
    refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop)
      (f := fun (s : Finset (Lat d)) (p : X d) =>
        ∑ ℓ ∈ s, ∫ τ in Set.Ici (0 : ℝ), (K p.1 τ p.2 ℓ : ℂ) * h (τ, ℓ))
      (fun s => (Finset.stronglyMeasurable_fun_sum s
        (fun ℓ _ => hFℓ_sm ℓ)).aestronglyMeasurable) ?_
    filter_upwards [hae_summable] with p hp
    exact hp.hasSum
  -- membership: `eLpNorm (TK K h) 2 ν < ∞` from the triangle bridge and finite `∫⁻ TKbar²`.
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) haesm]
  simp only [ENNReal.toReal_ofNat]
  calc ∫⁻ p, ‖TK K h p‖ₑ ^ (2 : ℝ) ∂(ν d)
      ≤ ∫⁻ p, (TKbar K h p) ^ (2 : ℝ) ∂(ν d) := by
        refine lintegral_mono fun p => ?_
        rw [enorm_eq_nnnorm]
        gcongr
        exact enorm_TK_le_TKbar hK0 h p
    _ = ∫⁻ p, (TKbar K h p) ^ 2 ∂(ν d) := by
        refine lintegral_congr fun p => ?_
        rw [← ENNReal.rpow_natCast (TKbar K h p) 2]
        norm_num
    _ < ∞ := hM

/-! ### MR-C deliverable: the operator Schur test on `L²_t ℓ²_k` (M007)

The packet deliverable `06` (`cor:P06-operator` consumer surface).  Given the row/column
Schur bounds `A`/`B` (everywhere-`sup` form, Q4) and `h ∈ L²(ν)`, the kernel operator
`TK K h` again lies in `L²(ν)` with
$$\|TK\,h\|_{L^2_t\ell^2_k}\ \le\ \sqrt{A\,B}\,\|h\|_{L^2_t\ell^2_k}.$$
Inequality only — **no** `ContinuousLinearMap` (Q4).

Two facts are assembled:

* the **membership** `MemLp (TK K h) 2 ν` is M006 (`memLp_TK`);
* the **norm bound** chains M006's triangle bridge `‖TK K h‖ₑ ≤ TKbar`, the M001 `ν`-bridge
  `lintegral_nu_eq`, and the M005 core inequality `lintegral_tsum_TKbar_sq_le`:
  `eLpNorm (TK K h) 2 ν ≤ (∫⁻ TKbar²)^{1/2} ≤ (ofReal(A·B)·∫⁻‖h‖²)^{1/2}
  = ofReal(A·B)^{1/2}·(∫⁻‖h‖²)^{1/2} = ofReal(√(A·B))·eLpNorm h 2 ν`,
  where the `√(A·B)` cast between `ℝ / ℝ≥0∞` uses `ENNReal.ofReal_rpow_of_nonneg` +
  `Real.sqrt_eq_rpow` (packet-audit Risk 3 / Q3).

**`Measurable h` → `MemLp h` reduction (M006 interface note).** M003/M005/M006 all carry a bare
`Measurable h`; the deliverable takes only `MemLp h 2 ν`, so we pass to the measurable
representative `h' = hmem.aestronglyMeasurable.mk h`. Since `ν = mu_t ⊗ count` and `count` gives every mode positive
mass, `h =ᵐ[ν] h'` upgrades (via `ae_ae_of_ae_prod` + `count`-a.e. = everywhere) to a *single*
`mu_t`-null exceptional set on which `h(·,ℓ) = h'(·,ℓ)` for **all** modes `ℓ`; hence the per-mode
`τ`-integrals agree and `TK K h = TK K h'` **everywhere**.  The `eLpNorm` of `h`/`h'` agree by
`eLpNorm_congr_ae`.  This is exactly the reduction deferred to M007. -/

/-- **MR-C deliverable** (`06`, `lemma_003`; the surface `P06`'s `cor:P06-operator` consumes):
the operator Schur test on the mixed space `L²_t ℓ²_k`.  For `d ≥ 1`, a nonnegative jointly
measurable kernel `K`, row/column Schur constants `A, B ≥ 0` (everywhere-`sup` form), and
`h ∈ L²(ν)`, the kernel operator `TK K h` lies in `L²(ν)` and
`eLpNorm (TK K h) 2 ν ≤ ENNReal.ofReal (Real.sqrt (A*B)) · eLpNorm h 2 ν`.
Inequality only — no `ContinuousLinearMap`.  Membership from M006 (`memLp_TK`); bound from the
M006 triangle bridge + M001 `ν`-bridge + the M005 core inequality, with the `√(A·B)` cast via
`ENNReal.ofReal_rpow_of_nonneg`/`Real.sqrt_eq_rpow`.  Takes `MemLp h 2 ν` and reduces to the
`Measurable` representative `h' = hmem.aestronglyMeasurable.mk h` (`TK K h = TK K h'` everywhere, since `ν`-a.e.
equality is `mu_t`-a.e. equality for *every* mode). -/
theorem schur_test_l2 {d : ℕ} (hd : 1 ≤ d) {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK0 : ∀ t τ k ℓ, 0 ≤ K t τ k ℓ)
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrow : RowBound K A) (hcol : ColBound K B)
    (h : X d → ℂ) (hmem : MemLp h 2 (ν d)) :
    MemLp (TK K h) 2 (ν d) ∧
      eLpNorm (TK K h) 2 (ν d)
        ≤ ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm h 2 (ν d) := by
  -- Pass to the measurable representative of h.
  set h' := hmem.aestronglyMeasurable.mk h with hh'_def
  have hmm' : h =ᵐ[ν d] h' := hmem.aestronglyMeasurable.ae_eq_mk
  have hh'_meas : Measurable h' := hmem.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heLp_h : eLpNorm h 2 (ν d) = eLpNorm h' 2 (ν d) := eLpNorm_congr_ae hmm'
  have hmem' : MemLp h' 2 (ν d) := hmem.ae_eq hmm'
  have hmem_TK' : MemLp (TK K h') 2 (ν d) :=
    memLp_TK hK hK0 hh'_meas hA hrow hcol hmem'
  -- `TK K h = TK K h'` everywhere: `ν`-a.e. equality is `mu_t`-a.e. equality for *every* mode.
  have hTKeq : TK K h = TK K h' := by
    have hmm2 : h =ᵐ[mu_t.prod (count d)] h' := hmm'
    have hae1 : ∀ᵐ τ ∂mu_t, ∀ᵐ ℓ ∂(count d), h (τ, ℓ) = h' (τ, ℓ) :=
      Measure.ae_ae_of_ae_prod hmm2
    have hae2 : ∀ᵐ τ ∂mu_t, ∀ ℓ : Lat d, h (τ, ℓ) = h' (τ, ℓ) := by
      filter_upwards [hae1] with τ hτ ℓ
      by_contra hne
      have hz : (count d) {ℓ : Lat d | h (τ, ℓ) ≠ h' (τ, ℓ)} = 0 := ae_iff.mp hτ
      rw [count, Measure.count_eq_zero_iff] at hz
      have hmemℓ : ℓ ∈ {ℓ : Lat d | h (τ, ℓ) ≠ h' (τ, ℓ)} := hne
      rw [hz] at hmemℓ
      simp only [Set.mem_empty_iff_false] at hmemℓ
    have hae2' : ∀ᵐ τ ∂(volume.restrict (Set.Ici (0 : ℝ))),
        ∀ ℓ : Lat d, h (τ, ℓ) = h' (τ, ℓ) := hae2
    funext p
    simp only [TK]
    refine tsum_congr fun ℓ => ?_
    refine integral_congr_ae ?_
    filter_upwards [hae2'] with τ hτ
    rw [hτ ℓ]
  -- `eLpNorm h' = (∫⁻ ‖h'‖₊²)^{1/2}` (M001 `ν`-bridge shape).
  have stepC : eLpNorm h' 2 (ν d)
      = (∫⁻ p, (‖h' p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d)) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hh'_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine congrArg (· ^ ((1 : ℝ) / 2)) ?_
    refine lintegral_congr fun p => ?_
    rw [enorm_eq_nnnorm, ← ENNReal.rpow_natCast (‖h' p‖₊ : ℝ≥0∞) 2]
    norm_num
  -- `eLpNorm (TK K h') ≤ (∫⁻ TKbar²)^{1/2}` (M006 triangle bridge).
  have stepA : eLpNorm (TK K h') 2 (ν d)
      ≤ (∫⁻ p, (TKbar K h' p) ^ 2 ∂(ν d)) ^ ((1 : ℝ) / 2) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hmem_TK'.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc ∫⁻ p, ‖TK K h' p‖ₑ ^ (2 : ℝ) ∂(ν d)
        ≤ ∫⁻ p, (TKbar K h' p) ^ (2 : ℝ) ∂(ν d) := by
          refine lintegral_mono fun p => ?_
          rw [enorm_eq_nnnorm]
          gcongr
          exact enorm_TK_le_TKbar hK0 h' p
      _ = ∫⁻ p, (TKbar K h' p) ^ 2 ∂(ν d) := by
          refine lintegral_congr fun p => ?_
          rw [← ENNReal.rpow_natCast (TKbar K h' p) 2]
          norm_num
  -- `∫⁻ TKbar² ≤ ofReal(A·B)·∫⁻ ‖h'‖²` (M001 `ν`-bridge + M005 core inequality).
  have stepB : (∫⁻ p, (TKbar K h' p) ^ 2 ∂(ν d))
      ≤ ENNReal.ofReal (A * B) * ∫⁻ p, (‖h' p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d) := by
    rw [lintegral_nu_eq ((measurable_TKbar hK hh'_meas).pow_const 2)]
    exact lintegral_tsum_TKbar_sq_le hK hh'_meas hA hrow hcol
  -- `ofReal(A·B)^{1/2} = ofReal(√(A·B))` (Q3 cast).
  have hcast : (ENNReal.ofReal (A * B)) ^ ((1 : ℝ) / 2)
      = ENNReal.ofReal (Real.sqrt (A * B)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA hB) (by norm_num), Real.sqrt_eq_rpow]
  -- Membership (M006) and the norm bound.
  rw [hTKeq, heLp_h]
  refine ⟨hmem_TK', ?_⟩
  calc eLpNorm (TK K h') 2 (ν d)
      ≤ (∫⁻ p, (TKbar K h' p) ^ 2 ∂(ν d)) ^ ((1 : ℝ) / 2) := stepA
    _ ≤ (ENNReal.ofReal (A * B) * ∫⁻ p, (‖h' p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d)) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow stepB (by norm_num)
    _ = (ENNReal.ofReal (A * B)) ^ ((1 : ℝ) / 2)
          * (∫⁻ p, (‖h' p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d)) ^ ((1 : ℝ) / 2) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (A * B)) * eLpNorm h' 2 (ν d) := by
        rw [hcast, ← stepC]

end SchurTest
