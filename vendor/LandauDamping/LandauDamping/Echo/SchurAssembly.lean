import Mathlib
import LandauDamping.Base.SchurTestENN
import LandauDamping.Echo.ColumnWindowSplit

/-!
# Assembling P06's four windowed masses into a Schur operator bound (`prop:P12-P06`)

Packet P12 (`IntakeTex/P12_density_reaction_kernel_pedantic.tex`), Layer B: `prop:P12-P06`,
`rem:P12-P06-lean`, `cor:P12-P06-operator`.

`LandauDamping/Echo/` already proves the four windowed Schur masses of the reaction kernel `Sch`
are bounded — `nonres_row_bound` and `echo_row_bound` for the row, `res_col_bound` and
`echo_col_bound` for the column — together with the two window-additivity identities
`rowSum_Sch_eq` (for `0 ≤ t`) and `colSum_Sch_eq` (for `0 ≤ τ`).  What was missing is the
**assembly**: the predicates `SchurTest.RowBound` / `SchurTest.ColBound` that
`SchurTest.lintegral_TKbarE_sq_le` consumes, and the operator bound that comes out of it.

## Why this module carries `SchC` and not `Sch`

`SchurTest.ColBound K B` reads `∀ τ ℓ, colSum K τ ℓ ≤ ENNReal.ofReal B` — over **every** real `τ`,
including `τ < 0`.  The source's `rem:P12-P06-lean` asserts that the `τ < 0` column mass vanishes
"because `Sch` vanishes off `τ ≤ t` and the integrals run over `Set.Ici 0`".  **That is false**, and
it is the one Lean-side factual defect the P12 blueprint records (flag F1-DEFECT):

* the *row* half of the claim is correct — `rowSum` integrates `τ ∈ Set.Ici 0`, so at `t < 0` every
  `τ` in the domain has `τ > t`, the kernel vanishes, and the mass really is `0`;
* the *column* half is not.  `colSum K τ ℓ` integrates `t ∈ Set.Ici 0` at a **fixed** `τ`, and at
  `τ < 0` the causal guard `τ ≤ t` holds for every `t ≥ 0`.  So `Sch P s c t τ k ℓ ≠ 0` there:
  `lam P τ` is defined at negative `τ` (`jbr τ = √(1+τ²)`), the drift `t - τ` is positive, and the
  mass is a genuine nonzero quantity.  It is plausibly finite, but **no landed lemma bounds it** —
  `res_col_bound` and `echo_col_bound` both assume `0 ≤ τ`.

`ColBound (Sch P s c) B` is therefore not provable from the four landed masses, and is never
stated in this repo.  The repair (blueprint decision D1, branch A) is the causally truncated
kernel `SchC`, which is `Sch` for `0 ≤ τ` and `0` for `τ < 0`.  Every consumer — `rowSum`,
`colSum`, `TKbarE` — integrates `τ` over `Set.Ici 0`, so `SchC` is *indistinguishable* from `Sch`
inside all of them (`rowSum_SchC`, `TKbarE_SchC`, `colSum_SchC_of_nonneg`), while its `τ < 0`
column mass is `0` by construction (`colSum_SchC_of_neg`).

## Main declarations

* `SchC`, `SchC_eq_of_nonneg`, `SchC_eq_zero_of_neg`, `SchC_nonneg`, `measurable_SchC` — the
  causally truncated kernel and its wiring.
* `rowSum_SchC`, `colSum_SchC_of_nonneg`, `colSum_SchC_of_neg`, `TKbarE_SchC` — the four
  indistinguishability facts.
* `exists_rowBound_SchC`, `exists_colBound_SchC` — `prop:P12-P06` in `SchurTest` shape.
* `exists_schurOperator_SchC`, `exists_schurOperator_norm_SchC` — `cor:P12-P06-operator`,
  squared and un-squared.

## Provenance note

`cor:P12-P06-operator`'s proof cites the source's `lem:P12-schur`, which in turn cites P10's
`lem:P10-schur`.  **`lem:P10-schur` is deliberately not formalized** in this repo
(`Docs/formalization_map/generated/CORRESPONDENCE.md:875` carries the `not-formalized` row and its
rationale: P10 routes through `Volterra.volterra_absorption_Lp` at `p = 2`).  The Schur test used
here is instead `SchurTest.lintegral_TKbarE_sq_le` (`LandauDamping/Base/SchurTestENN.lean:139`),
P06pre_a's abstract `ℝ≥0∞` test, which is stated in exactly the shape `lem:P12-schur` asks for.

## Constants

Every constant below is **existential** (`∃ C, 0 ≤ C ∧ …`), bound outside everything it is uniform
in, exactly as the four landed masses state theirs.  The source's closed forms — `C_P06`'s
parameter list `(d, s, c, b, a, δ, λ_∞, λ_0, c_1)` of `eq:P12-P06` and `eq:P12-CP06` — are recorded
in the docstrings and are not part of any statement.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### The causally truncated kernel `SchC` -/

/-- **The causally truncated reaction kernel.**  `SchC P s c t τ k ℓ` is `Sch P s c t τ k ℓ` for
`0 ≤ τ` and `0` for `τ < 0`.

This declaration formalizes no source statement.  It exists solely to repair the defect in
`rem:P12-P06-lean` documented in the module header: `SchurTest.ColBound` quantifies over all real
`τ`, the bare kernel `Sch` does **not** vanish at `τ < 0` (the causal guard `τ ≤ t` is satisfied
there by every `t ≥ 0`), and no landed lemma bounds that mass.  Truncating at `τ = 0` costs
nothing, because every consumer integrates `τ` over `Set.Ici 0`. -/
noncomputable def SchC (P : LDParameters d) (s c : ℝ) : ℝ → ℝ → Lat d → Lat d → ℝ :=
  fun t τ k ℓ => if 0 ≤ τ then Sch P s c t τ k ℓ else 0

/-- On the domain of every consumer (`0 ≤ τ`) the truncated kernel *is* `Sch`. -/
theorem SchC_eq_of_nonneg (P : LDParameters d) (s c : ℝ) (t : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (k ℓ : Lat d) : SchC P s c t τ k ℓ = Sch P s c t τ k ℓ :=
  if_pos hτ

/-- Off that domain (`τ < 0`) the truncated kernel vanishes — the whole point of the truncation. -/
theorem SchC_eq_zero_of_neg (P : LDParameters d) (s c : ℝ) (t : ℝ) {τ : ℝ} (hτ : τ < 0)
    (k ℓ : Lat d) : SchC P s c t τ k ℓ = 0 :=
  if_neg (not_le.mpr hτ)

/-- Nonnegativity, inherited from `Sch_nonneg` on the support and trivial off it. -/
theorem SchC_nonneg (P : LDParameters d) (s c : ℝ) (t τ : ℝ) (k ℓ : Lat d) :
    0 ≤ SchC P s c t τ k ℓ := by
  unfold SchC
  split_ifs with h
  · exact Sch_nonneg P s c t τ k ℓ
  · exact le_refl 0

/-- Joint measurability in the exact `SchurTest.lintegral_TKbarE_sq_le` `hK` shape:
`measurable_Sch` guarded by one more `Measurable.ite`, on the measurable set `{p | 0 ≤ p.2.1}`. -/
theorem measurable_SchC (P : LDParameters d) (s c : ℝ) :
    Measurable (fun p : X d × X d => SchC P s c p.1.1 p.2.1 p.1.2 p.2.2) := by
  have hτ : Measurable (fun p : X d × X d => p.2.1) := measurable_fst.comp measurable_snd
  simp only [SchC]
  exact Measurable.ite (measurableSet_le measurable_const hτ) (measurable_Sch P s c)
    measurable_const

/-! ### `SchC` is indistinguishable from `Sch` inside every consumer -/

/-- The row mass does not see the truncation: `rowSum` integrates `τ` over `Set.Ici 0`. -/
theorem rowSum_SchC (P : LDParameters d) (s c : ℝ) (t : ℝ) (k : Lat d) :
    SchurTest.rowSum (SchC P s c) t k = SchurTest.rowSum (Sch P s c) t k := by
  unfold SchurTest.rowSum
  refine tsum_congr fun ℓ => ?_
  refine setLIntegral_congr_fun measurableSet_Ici (fun τ hτ => ?_)
  unfold SchurTest.kernelE
  rw [SchC_eq_of_nonneg P s c t (Set.mem_Ici.mp hτ) k ℓ]

/-- At a nonnegative source time the column mass does not see the truncation either. -/
theorem colSum_SchC_of_nonneg (P : LDParameters d) (s c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ℓ : Lat d) :
    SchurTest.colSum (SchC P s c) τ ℓ = SchurTest.colSum (Sch P s c) τ ℓ := by
  unfold SchurTest.colSum
  refine tsum_congr fun k => ?_
  refine lintegral_congr fun t => ?_
  unfold SchurTest.kernelE
  rw [SchC_eq_of_nonneg P s c t hτ k ℓ]

/-- **At a negative source time the column mass is `0`.**  This is the branch that does *not*
exist for the bare kernel `Sch`, and the reason `SchC` is carried at all (F1-DEFECT). -/
theorem colSum_SchC_of_neg (P : LDParameters d) (s c : ℝ) {τ : ℝ} (hτ : τ < 0) (ℓ : Lat d) :
    SchurTest.colSum (SchC P s c) τ ℓ = 0 := by
  have hfib : ∀ k : Lat d,
      (∫⁻ t in Set.Ici (0 : ℝ), SchurTest.kernelE (SchC P s c) t τ k ℓ) = 0 := by
    intro k
    have hpt : ∀ t ∈ Set.Ici (0 : ℝ), SchurTest.kernelE (SchC P s c) t τ k ℓ = 0 := by
      intro t _
      change ENNReal.ofReal (SchC P s c t τ k ℓ) = 0
      rw [SchC_eq_zero_of_neg P s c t hτ k ℓ, ENNReal.ofReal_zero]
    exact setLIntegral_eq_zero measurableSet_Ici hpt
  unfold SchurTest.colSum
  simp only [hfib, tsum_zero]

/-- The majorant operator does not see the truncation: `TKbarE` integrates `τ` over `Set.Ici 0`. -/
theorem TKbarE_SchC (P : LDParameters d) (s c : ℝ) (G : X d → ℝ≥0∞) :
    SchurTest.TKbarE (SchC P s c) G = SchurTest.TKbarE (Sch P s c) G := by
  funext p
  unfold SchurTest.TKbarE
  refine tsum_congr fun ℓ => ?_
  refine setLIntegral_congr_fun measurableSet_Ici (fun τ hτ => ?_)
  unfold SchurTest.kernelE
  rw [SchC_eq_of_nonneg P s c p.1 (Set.mem_Ici.mp hτ) p.2 ℓ]

/-! ### `prop:P12-P06` in `SchurTest` shape -/

/-- **`prop:P12-P06`, row half.**  A single constant `A ≥ 0` bounds the full Schur row mass
`SchurTest.rowSum (SchC P s c) t k` uniformly in *every* real time `t` and every mode `k`.

For `0 ≤ t` this is the window additivity `rowSum_Sch_eq` — row mass `= nonResRowSum + echoRowSum`
over `[0, t/2] ∪ [t/2, t]` — followed by the two landed bounds `nonres_row_bound` and
`echo_row_bound`.  For `t < 0` the mass is `0`, because every `τ` in the integration domain
`Set.Ici 0` satisfies `t < τ` and `kernelE_Sch_eq_zero_of_lt` applies.

The constant is existential.  The source's `C_P06 = C_P06(d, s, c, b, a, δ, λ_∞, λ_0, c_1)` of
`eq:P12-P06` is a closed form this statement does not reproduce; what it does reproduce, and what
the downstream Schur test needs, is that `A` is bound outside `t` and `k`. -/
theorem exists_rowBound_SchC (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ A : ℝ, 0 ≤ A ∧ SchurTest.RowBound (SchC P s c) A := by
  obtain ⟨Cnr, hCnr0, hnr⟩ := nonres_row_bound P hd hc hs hs1 ha'
  obtain ⟨Cec, hCec0, hec⟩ := echo_row_bound P hd hc hs hs1 ha'
  refine ⟨Cnr + Cec, by linarith, ?_⟩
  intro t k
  rw [rowSum_SchC P s c t k]
  rcases le_or_gt 0 t with ht | ht
  · rw [rowSum_Sch_eq P s c ht k, ENNReal.ofReal_add hCnr0 hCec0]
    exact add_le_add (hnr t ht k) (hec t ht k)
  · -- `t < 0`: every `τ` in the integration domain `Set.Ici 0` has `t < τ`, so the kernel
    -- vanishes and the whole row mass is `0`.
    have hfib : ∀ ℓ : Lat d,
        (∫⁻ τ in Set.Ici (0 : ℝ), SchurTest.kernelE (Sch P s c) t τ k ℓ) = 0 := by
      intro ℓ
      have hpt : ∀ τ ∈ Set.Ici (0 : ℝ), SchurTest.kernelE (Sch P s c) t τ k ℓ = 0 := fun τ hτ =>
        kernelE_Sch_eq_zero_of_lt P s c t τ k ℓ (lt_of_lt_of_le ht (Set.mem_Ici.mp hτ))
      exact setLIntegral_eq_zero measurableSet_Ici hpt
    have hzero : SchurTest.rowSum (Sch P s c) t k = 0 := by
      unfold SchurTest.rowSum
      simp only [hfib, tsum_zero]
    rw [hzero]
    exact zero_le

/-- **`prop:P12-P06`, column half.**  A single constant `B ≥ 0` bounds the full Schur column mass
`SchurTest.colSum (SchC P s c) τ ℓ` uniformly in *every* real time `τ` and every mode `ℓ`.

For `0 ≤ τ` this is the window additivity `colSum_Sch_eq` — column mass `= resColSum + echoColSum`
over `[τ, 2τ] ∪ [2τ, ∞)` — followed by the two landed bounds `res_col_bound` and `echo_col_bound`.
For `τ < 0` it is `colSum_SchC_of_neg`: the truncated kernel vanishes identically, so the mass is
`0`.  That branch is exactly what the bare kernel `Sch` cannot supply (module header, F1-DEFECT).

The constant is existential, as in the row half. -/
theorem exists_colBound_SchC (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ SchurTest.ColBound (SchC P s c) B := by
  obtain ⟨Cres, hCres0, hres⟩ := res_col_bound P hd hc hs hs1 ha'
  obtain ⟨Ccol, hCcol0, hcol⟩ := echo_col_bound P hd hc hs hs1 ha'
  refine ⟨Cres + Ccol, by linarith, ?_⟩
  intro τ ℓ
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [colSum_SchC_of_nonneg P s c hτ ℓ, colSum_Sch_eq P s c hτ ℓ,
      ENNReal.ofReal_add hCres0 hCcol0]
    exact add_le_add (hres τ hτ ℓ) (hcol τ hτ ℓ)
  · rw [colSum_SchC_of_neg P s c hτ ℓ]
    exact zero_le

/-! ### `cor:P12-P06-operator` -/

/-- **`cor:P12-P06-operator`, squared form.**  The reaction kernel acts boundedly on
`ℓ²_ℓ L²_τ → ℓ²_k L²_t`: there is a constant `C ≥ 0`, independent of the density `G`, with

`∫⁻ (TKbarE (SchC P s c) G)² dν ≤ ENNReal.ofReal C · ∫⁻ G² dν`

for every measurable `G : X d → ℝ≥0∞`.

Proof: feed `exists_rowBound_SchC` and `exists_colBound_SchC` to the abstract `ℝ≥0∞` Schur test
`SchurTest.lintegral_TKbarE_sq_le`, at `C := A * B`.

**Provenance.** The source proves `cor:P12-P06-operator` from its `lem:P12-schur`, which cites
P10's `lem:P10-schur`; `lem:P10-schur` is deliberately not formalized in this repo, and the Lean
route is `SchurTest.lintegral_TKbarE_sq_le` instead (module header). -/
theorem exists_schurOperator_SchC (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : X d → ℝ≥0∞, Measurable G →
      (∫⁻ p, SchurTest.TKbarE (SchC P s c) G p ^ 2 ∂(SchurTest.ν d))
        ≤ ENNReal.ofReal C * ∫⁻ p, G p ^ 2 ∂(SchurTest.ν d) := by
  obtain ⟨A, hA0, hrow⟩ := exists_rowBound_SchC P hd hc hs hs1 ha'
  obtain ⟨B, hB0, hcol⟩ := exists_colBound_SchC P hd hc hs hs1 ha'
  exact ⟨A * B, mul_nonneg hA0 hB0, fun G hG =>
    SchurTest.lintegral_TKbarE_sq_le (measurable_SchC P s c) hG hA0 hrow hcol⟩

/-- **`cor:P12-P06-operator` (`eq:P12-P06-operator`), un-squared form.**  The mixed-norm operator
bound as the source states it,

`‖∑_ℓ ∫ Sch(·,τ,·,ℓ) G(τ,ℓ) dτ‖_{ℓ²_k L²_t} ≤ C ‖G‖_{ℓ²_ℓ L²_τ}`,

read in `[0, ∞]` as the `1/2`-power of the squared form.  Obtained from
`exists_schurOperator_SchC` at `C := √(A·B)` by `ENNReal.rpow_le_rpow` at exponent `1/2`, then
`ENNReal.mul_rpow_of_nonneg` and `ENNReal.ofReal_rpow_of_nonneg`.

The constant is existential: the source's explicit `C^θ_P06` of `eq:P12-CP06` is a closed form in
`(d, s, c/θ, b, a, θδ, θλ_∞, θλ_0, θc_1)` that this statement does not reproduce.

The source states `cor:P12-P06-operator` at the *rescaled* parameters `(λ^θ, c/θ)`.  This statement
is at an arbitrary `(P, s, c)`, which is strictly more general: the source's instance is obtained
by taking `P := P.scaleRadius hθ0 hθ1` and rate `c / θ` (see `LandauDamping/Echo/Rescale.lean`,
whose `scaleRadius_a` is what keeps `ha'` available there). -/
theorem exists_schurOperator_norm_SchC (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : X d → ℝ≥0∞, Measurable G →
      (∫⁻ p, SchurTest.TKbarE (SchC P s c) G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
        ≤ ENNReal.ofReal C * (∫⁻ p, G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_schurOperator_SchC P hd hc hs hs1 ha'
  have hhalf : (0 : ℝ) ≤ (1 : ℝ) / 2 := by norm_num
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun G hG => ?_⟩
  have hroot : (ENNReal.ofReal C) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt C) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hC0 hhalf]
  calc (∫⁻ p, SchurTest.TKbarE (SchC P s c) G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ (ENNReal.ofReal C * ∫⁻ p, G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow (hC G hG) hhalf
    _ = (ENNReal.ofReal C) ^ ((1 : ℝ) / 2)
          * (∫⁻ p, G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) :=
        ENNReal.mul_rpow_of_nonneg _ _ hhalf
    _ = ENNReal.ofReal (Real.sqrt C) * (∫⁻ p, G p ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2) := by
        rw [hroot]

end LandauDamping.Echo
