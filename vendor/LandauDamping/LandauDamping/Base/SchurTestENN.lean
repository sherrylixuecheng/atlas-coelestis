import Mathlib
import LandauDamping.Base.SchurTest

/-!
# The Schur test on `L²_t ℓ²_k`, restated on `ℝ≥0∞`, and its `k`-diagonal specialization

`SchurTest.schur_test_l2` and its `ℝ≥0∞` core `SchurTest.lintegral_tsum_TKbar_sq_le` are stated at a
**`ℂ`-valued** density `h`, which enters only through `‖h(τ,ℓ)‖₊` — a *finite* nonnegative number.
A consumer whose density is `ℝ≥0∞`-valued and **total** (an `⨆` or a `∑'` that is allowed to be `⊤`)
cannot instantiate it directly. This file crosses that carrier seam once:

* `SchurTest.TKbarE` is the majorant operator at an `ℝ≥0∞`-valued density;
* `SchurTest.lintegral_TKbarE_sq_le` is `lintegral_tsum_TKbar_sq_le` at such a density, obtained by
  truncating `G` at height `n` (where `ENNReal.toReal` is faithful) and passing to the monotone
  limit;
* `SchurTest.diagKernel` and `SchurTest.lintegral_diagKernel_sq_le` specialize to the
  **`k`-diagonal** kernel `K t τ k ℓ = if k = ℓ then N t τ else 0`, whose row and column sums
  collapse to the two scalar time integrals `∫⁻_τ N(t,τ)` and `∫⁻_t N(t,τ)`, so `√(A·B)` is the
  scalar Schur constant.

## Why this lives under `Base/`

Same reason as `SchurTest.lean` itself, and with the same caveat: nothing here mentions a
Landau-damping object, so this module is a **promotion candidate for `AnalysisBase`** and must stay
free of domain-specific content. It is quarantined here beside its parent under Phase-4 decision D1
(quarantine locally, promote in batches). In particular it deliberately does **not** import
`LandauDamping.Base.DiscreteYoungENN` for that file's `sq_iSup_le_iSup_sq`: the six-line
`ENNReal.iSup_mul`/`ENNReal.mul_iSup` argument is inlined in the one proof that needs it rather than
taking a dependency the promotion would have to unpick.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace SchurTest

variable {d : ℕ}

/-! ## The majorant operator at an `ℝ≥0∞`-valued density -/

/-- The majorant operator `TKbar` at an **`ℝ≥0∞`-valued** density:
`TKbarE K G (t,k) = ∑'_ℓ ∫⁻_{[0,∞)} K(t,τ,k,ℓ)·G(τ,ℓ) dτ`. Unlike `TKbar`, the density may take the
value `⊤`. -/
noncomputable def TKbarE (K : ℝ → ℝ → Lat d → Lat d → ℝ) (G : X d → ℝ≥0∞) (p : X d) : ℝ≥0∞ :=
  ∑' ℓ : Lat d, ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K p.1 τ p.2 ℓ * G (τ, ℓ)

/-- `TKbarE` is monotone in the density. -/
theorem TKbarE_mono (K : ℝ → ℝ → Lat d → Lat d → ℝ) {G G' : X d → ℝ≥0∞} (h : G ≤ G') (p : X d) :
    TKbarE K G p ≤ TKbarE K G' p :=
  ENNReal.tsum_le_tsum fun ℓ => lintegral_mono fun τ => mul_le_mul' le_rfl (h (τ, ℓ))

/-! ## The truncation that crosses the carrier seam -/

/-- `G` truncated at height `n`; finite everywhere, so `ENNReal.toReal` is faithful on it. -/
noncomputable def truncE (G : X d → ℝ≥0∞) (n : ℕ) (p : X d) : ℝ≥0∞ := min (G p) (n : ℝ≥0∞)

theorem truncE_ne_top (G : X d → ℝ≥0∞) (n : ℕ) (p : X d) : truncE G n p ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)

theorem truncE_le (G : X d → ℝ≥0∞) (n : ℕ) (p : X d) : truncE G n p ≤ G p := min_le_left _ _

theorem monotone_truncE (G : X d → ℝ≥0∞) : Monotone fun n : ℕ => truncE G n := by
  intro m n hmn p
  exact min_le_min le_rfl (by exact_mod_cast Nat.cast_le.mpr hmn)

/-- `⨆_n min x n = x` in `ℝ≥0∞`: at `x = ⊤` the naturals are cofinal, and at `x < ⊤` some `n`
dominates `x`. -/
theorem iSup_min_natCast (x : ℝ≥0∞) : ⨆ n : ℕ, min x (n : ℝ≥0∞) = x := by
  refine le_antisymm (iSup_le fun _ => min_le_left _ _) ?_
  by_cases hx : x = ⊤
  · subst hx
    have hcof : ⨆ n : ℕ, (n : ℝ≥0∞) ≤ ⨆ n : ℕ, min (⊤ : ℝ≥0∞) (n : ℝ≥0∞) :=
      iSup_mono fun n => le_of_eq (min_eq_right le_top).symm
    refine le_trans (le_of_eq ?_) hcof
    exact ENNReal.iSup_natCast.symm
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx
    exact le_iSup_of_le n (le_of_eq (min_eq_left hn.le).symm)

theorem iSup_truncE (G : X d → ℝ≥0∞) (p : X d) : ⨆ n : ℕ, truncE G n p = G p :=
  iSup_min_natCast (G p)

/-- The `ℂ`-valued representative of a finite `ℝ≥0∞` density. -/
noncomputable def cRep (G : X d → ℝ≥0∞) (p : X d) : ℂ := ((G p).toReal : ℝ)

theorem enorm_cRep (G : X d → ℝ≥0∞) {p : X d} (hp : G p ≠ ⊤) :
    (‖cRep G p‖₊ : ℝ≥0∞) = G p := by
  rw [cRep, ← enorm_eq_nnnorm]
  rw [show ‖(((G p).toReal : ℝ) : ℂ)‖ₑ = ‖((G p).toReal : ℝ)‖ₑ from by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, Complex.norm_real]]
  rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp]

theorem measurable_cRep {G : X d → ℝ≥0∞} (hG : Measurable G) : Measurable (cRep G) :=
  Complex.measurable_ofReal.comp hG.ennreal_toReal

theorem measurable_truncE {G : X d → ℝ≥0∞} (hG : Measurable G) (n : ℕ) :
    Measurable (truncE G n) := hG.min measurable_const

/-- On a finite density, the `ℂ`-valued majorant `TKbar` at the real representative **is** the
`ℝ≥0∞`-valued majorant. -/
theorem TKbar_cRep_eq (K : ℝ → ℝ → Lat d → Lat d → ℝ) {G : X d → ℝ≥0∞} (hG : ∀ p, G p ≠ ⊤) :
    TKbar K (cRep G) = TKbarE K G := by
  funext p
  rw [TKbar, TKbarE]
  exact tsum_congr fun ℓ => lintegral_congr fun τ => by rw [enorm_cRep G (hG (τ, ℓ))]

/-! ## Measurability of `TKbarE` -/

theorem measurable_TKbarE {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    {G : X d → ℝ≥0∞} (hG : Measurable G) : Measurable (TKbarE K G) := by
  refine measurable_tsum_setLIntegral_Ici
    (f := fun (x : X d) (τ : ℝ) (ℓ : Lat d) => kernelE K x.1 τ x.2 ℓ * G (τ, ℓ))
    (fun ℓ => ?_)
  refine (ENNReal.measurable_ofReal.comp
      (hK.comp (show Measurable (fun w : X d × ℝ => ((w.1, (w.2, ℓ)) : X d × X d)) by
        fun_prop))).mul ?_
  exact hG.comp (show Measurable (fun w : X d × ℝ => ((w.2, ℓ) : X d)) by fun_prop)

/-- Measurability in `τ` of a single `ℓ`-fiber of `TKbarE`'s integrand. -/
theorem measurable_kernelE_mul {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    {G : X d → ℝ≥0∞} (hG : Measurable G) (x : X d) (ℓ : Lat d) :
    Measurable fun τ : ℝ => kernelE K x.1 τ x.2 ℓ * G (τ, ℓ) := by
  refine (ENNReal.measurable_ofReal.comp
      (hK.comp (show Measurable (fun τ : ℝ => ((x, (τ, ℓ)) : X d × X d)) by fun_prop))).mul ?_
  exact hG.comp (show Measurable (fun τ : ℝ => ((τ, ℓ) : X d)) by fun_prop)

/-! ## The `ℝ≥0∞` Schur core -/

/-- **The `ℝ≥0∞` form of `SchurTest.lintegral_tsum_TKbar_sq_le`.** For a nonnegative jointly
measurable kernel with row bound `A` and column bound `B`, and an `ℝ≥0∞`-valued measurable density
`G` (which may take the value `⊤`),

`∫⁻ (TKbarE K G)² dν ≤ ofReal (A·B) · ∫⁻ G² dν`.

Proved by truncating `G` at height `n`, quoting the `ℂ`-valued core at the real representative of
the truncation, and passing to the monotone limit: the truncations increase to `G`, and `∫⁻`, `∑'`
and squaring all commute with a monotone supremum. -/
theorem lintegral_TKbarE_sq_le {K : ℝ → ℝ → Lat d → Lat d → ℝ}
    (hK : Measurable (fun p : X d × X d => K p.1.1 p.2.1 p.1.2 p.2.2))
    {G : X d → ℝ≥0∞} (hG : Measurable G) {A B : ℝ} (hA : 0 ≤ A)
    (hrow : RowBound K A) (hcol : ColBound K B) :
    (∫⁻ p, (TKbarE K G p) ^ 2 ∂(ν d)) ≤ ENNReal.ofReal (A * B) * ∫⁻ p, (G p) ^ 2 ∂(ν d) := by
  -- Step A: the truncated inequality, from the `ℂ`-valued core.
  have hstep : ∀ n : ℕ, (∫⁻ p, (TKbarE K (truncE G n) p) ^ 2 ∂(ν d))
      ≤ ENNReal.ofReal (A * B) * ∫⁻ p, (G p) ^ 2 ∂(ν d) := by
    intro n
    have hmeas : Measurable (cRep (truncE G n)) := measurable_cRep (measurable_truncE hG n)
    have hcore := lintegral_tsum_TKbar_sq_le (K := K) hK hmeas hA hrow hcol
    rw [TKbar_cRep_eq K (truncE_ne_top G n)] at hcore
    have hL : (∫⁻ p, (TKbarE K (truncE G n) p) ^ 2 ∂(ν d))
        = ∫⁻ t in Set.Ici (0 : ℝ), ∑' k : Lat d, (TKbarE K (truncE G n) (t, k)) ^ 2 :=
      lintegral_nu_eq ((measurable_TKbarE hK (measurable_truncE hG n)).pow_const 2)
    have hR : (∫⁻ p, (‖cRep (truncE G n) p‖₊ : ℝ≥0∞) ^ 2 ∂(ν d))
        ≤ ∫⁻ p, (G p) ^ 2 ∂(ν d) := by
      refine lintegral_mono fun p => ?_
      rw [enorm_cRep _ (truncE_ne_top G n p)]
      exact pow_le_pow_left' (truncE_le G n p) 2
    rw [hL]
    exact le_trans hcore (mul_le_mul' le_rfl hR)
  -- Step B: the truncations increase to `G`, fiberwise and then in the `ℓ`-sum.
  have hTsup : ∀ p : X d, TKbarE K G p = ⨆ n : ℕ, TKbarE K (truncE G n) p := by
    intro p
    have hinner : ∀ ℓ : Lat d,
        (∫⁻ τ in Set.Ici (0 : ℝ), kernelE K p.1 τ p.2 ℓ * G (τ, ℓ))
          = ⨆ n : ℕ, ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K p.1 τ p.2 ℓ * truncE G n (τ, ℓ) := by
      intro ℓ
      rw [← lintegral_iSup (fun n => measurable_kernelE_mul hK (measurable_truncE hG n) p ℓ)
        (fun m n hmn τ => mul_le_mul' le_rfl (monotone_truncE G hmn (τ, ℓ)))]
      exact lintegral_congr fun τ => by rw [← ENNReal.mul_iSup, iSup_truncE]
    have hmonoF : Monotone fun n : ℕ => fun ℓ : Lat d =>
        ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K p.1 τ p.2 ℓ * truncE G n (τ, ℓ) := by
      intro m n hmn ℓ
      exact lintegral_mono fun τ => mul_le_mul' le_rfl (monotone_truncE G hmn (τ, ℓ))
    calc TKbarE K G p
        = ∑' ℓ : Lat d, ⨆ n : ℕ,
            ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K p.1 τ p.2 ℓ * truncE G n (τ, ℓ) := by
          rw [TKbarE]; exact tsum_congr hinner
      _ = ∫⁻ ℓ, (⨆ n : ℕ,
            ∫⁻ τ in Set.Ici (0 : ℝ), kernelE K p.1 τ p.2 ℓ * truncE G n (τ, ℓ))
              ∂(Measure.count : Measure (Lat d)) := (lintegral_count _).symm
      _ = ⨆ n : ℕ, ∫⁻ ℓ,
            (∫⁻ τ in Set.Ici (0 : ℝ), kernelE K p.1 τ p.2 ℓ * truncE G n (τ, ℓ))
              ∂(Measure.count : Measure (Lat d)) :=
          lintegral_iSup (fun n => measurable_of_countable _) hmonoF
      _ = ⨆ n : ℕ, TKbarE K (truncE G n) p := by
          exact iSup_congr fun n => lintegral_count _
  -- Step C: squaring commutes with the monotone supremum (`ENNReal.iSup_mul`/`mul_iSup`).
  have hsq : ∀ p : X d, (TKbarE K G p) ^ 2 ≤ ⨆ n : ℕ, (TKbarE K (truncE G n) p) ^ 2 := by
    intro p
    rw [hTsup p, sq, ENNReal.iSup_mul]
    refine iSup_le fun m => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun n => ?_
    calc TKbarE K (truncE G m) p * TKbarE K (truncE G n) p
        ≤ TKbarE K (truncE G (max m n)) p * TKbarE K (truncE G (max m n)) p :=
          mul_le_mul' (TKbarE_mono K (monotone_truncE G (le_max_left m n)) p)
            (TKbarE_mono K (monotone_truncE G (le_max_right m n)) p)
      _ = (TKbarE K (truncE G (max m n)) p) ^ 2 := (sq _).symm
      _ ≤ ⨆ i : ℕ, (TKbarE K (truncE G i) p) ^ 2 :=
          le_iSup (fun i : ℕ => (TKbarE K (truncE G i) p) ^ 2) (max m n)
  calc (∫⁻ p, (TKbarE K G p) ^ 2 ∂(ν d))
      ≤ ∫⁻ p, (⨆ n : ℕ, (TKbarE K (truncE G n) p) ^ 2) ∂(ν d) := lintegral_mono hsq
    _ = ⨆ n : ℕ, ∫⁻ p, (TKbarE K (truncE G n) p) ^ 2 ∂(ν d) :=
        lintegral_iSup (fun n => (measurable_TKbarE hK (measurable_truncE hG n)).pow_const 2)
          (fun m n hmn p => pow_le_pow_left' (TKbarE_mono K (monotone_truncE G hmn) p) 2)
    _ ≤ ENNReal.ofReal (A * B) * ∫⁻ p, (G p) ^ 2 ∂(ν d) := iSup_le hstep

/-! ## The `k`-diagonal kernel -/

/-- The `k`-diagonal lift of a scalar time kernel: `K t τ k ℓ = if k = ℓ then N t τ else 0`.
Its row and column sums collapse to the two scalar time integrals of `N`, which is why `√(A·B)`
becomes the scalar Schur constant.

`Lat d` has decidable equality (`Fin d → ℤ` is a `Fintype`-indexed product of decidable types), so
the `if` needs no `Classical` opening — which matters, because a `Classical.propDecidable` baked
into the *definition* would then have to be matched by every `if_pos`/`if_neg` downstream. -/
noncomputable def diagKernel (N : ℝ → ℝ → ℝ) : ℝ → ℝ → Lat d → Lat d → ℝ :=
  fun t τ k ℓ => if k = ℓ then N t τ else 0

theorem diagKernel_nonneg {N : ℝ → ℝ → ℝ} (hN : ∀ t τ, 0 ≤ N t τ) (t τ : ℝ) (k ℓ : Lat d) :
    0 ≤ diagKernel N t τ k ℓ := by
  rw [diagKernel]
  split
  · exact hN t τ
  · exact le_refl 0

theorem diagKernel_eq_zero {N : ℝ → ℝ → ℝ} (t τ : ℝ) {k ℓ : Lat d} (h : k ≠ ℓ) :
    diagKernel N t τ k ℓ = 0 := by
  rw [diagKernel, if_neg h]

theorem diagKernel_self {N : ℝ → ℝ → ℝ} (t τ : ℝ) (k : Lat d) :
    diagKernel N t τ k k = N t τ := by
  rw [diagKernel, if_pos rfl]

theorem measurable_diagKernel {N : ℝ → ℝ → ℝ} (hN : Measurable (Function.uncurry N)) :
    Measurable (fun p : X d × X d => diagKernel N p.1.1 p.2.1 p.1.2 p.2.2) := by
  have hset : MeasurableSet {p : X d × X d | p.1.2 = p.2.2} :=
    measurableSet_eq_fun (measurable_snd.comp measurable_fst)
      (measurable_snd.comp measurable_snd)
  have hval : Measurable fun p : X d × X d => N p.1.1 p.2.1 :=
    hN.comp (show Measurable (fun p : X d × X d => ((p.1.1, p.2.1) : ℝ × ℝ)) by fun_prop)
  exact Measurable.ite hset hval measurable_const

/-- At the diagonal kernel the operator is the scalar time convolution, mode by mode. -/
theorem TKbarE_diagKernel (N : ℝ → ℝ → ℝ) (G : X d → ℝ≥0∞) (p : X d) :
    TKbarE (diagKernel N) G p
      = ∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal (N p.1 τ) * G (τ, p.2) := by
  rw [TKbarE]
  refine (tsum_eq_single p.2 ?_).trans (lintegral_congr fun τ => ?_)
  · intro ℓ hℓ
    have hz : ∀ τ : ℝ, kernelE (diagKernel N) p.1 τ p.2 ℓ * G (τ, ℓ) = 0 := by
      intro τ
      rw [kernelE, diagKernel_eq_zero (N := N) p.1 τ (Ne.symm hℓ), ENNReal.ofReal_zero, zero_mul]
    simp only [hz]
    exact lintegral_zero
  · rw [kernelE, diagKernel_self]

theorem rowSum_diagKernel (N : ℝ → ℝ → ℝ) (t : ℝ) (k : Lat d) :
    rowSum (diagKernel N) t k = ∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal (N t τ) := by
  rw [rowSum]
  refine (tsum_eq_single k ?_).trans (lintegral_congr fun τ => ?_)
  · intro ℓ hℓ
    have hz : ∀ τ : ℝ, kernelE (diagKernel N) t τ k ℓ = 0 := by
      intro τ
      rw [kernelE, diagKernel_eq_zero (N := N) t τ (Ne.symm hℓ), ENNReal.ofReal_zero]
    simp only [hz]
    exact lintegral_zero
  · rw [kernelE, diagKernel_self]

theorem colSum_diagKernel (N : ℝ → ℝ → ℝ) (τ : ℝ) (ℓ : Lat d) :
    colSum (diagKernel N) τ ℓ = ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (N t τ) := by
  rw [colSum]
  refine (tsum_eq_single ℓ ?_).trans (lintegral_congr fun t => ?_)
  · intro k hk
    have hz : ∀ t : ℝ, kernelE (diagKernel N) t τ k ℓ = 0 := by
      intro t
      rw [kernelE, diagKernel_eq_zero (N := N) t τ hk, ENNReal.ofReal_zero]
    simp only [hz]
    exact lintegral_zero
  · rw [kernelE, diagKernel_self]

/-- **The `k`-diagonal Schur test on `ℝ≥0∞`.** For a nonnegative jointly measurable *scalar* time
kernel `N` with `∫⁻_τ N(t,τ) ≤ A` for every `t` and `∫⁻_t N(t,τ) ≤ B` for every `τ`, and an
`ℝ≥0∞`-valued measurable density `G` on `ℝ × k*`,

`∫⁻ (∫⁻_{[0,∞)} N(t,τ)·G(τ,k) dτ)² dν(t,k) ≤ ofReal (A·B) · ∫⁻ G² dν`.

This is the shape a `k`-diagonal consumer needs: the mode is a spectator and the Schur constant is
the scalar one. Do **not** re-derive a scalar Schur test — this *is* it, obtained from
`SchurTest.schur_test_l2`'s own `ℝ≥0∞` core. -/
theorem lintegral_diagKernel_sq_le {N : ℝ → ℝ → ℝ}
    (hN : Measurable (Function.uncurry N)) {A B : ℝ} (hA : 0 ≤ A)
    (hrow : ∀ t : ℝ, (∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal (N t τ)) ≤ ENNReal.ofReal A)
    (hcol : ∀ τ : ℝ, (∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (N t τ)) ≤ ENNReal.ofReal B)
    {G : X d → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ p : X d, (∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal (N p.1 τ) * G (τ, p.2)) ^ 2 ∂(ν d))
      ≤ ENNReal.ofReal (A * B) * ∫⁻ p, (G p) ^ 2 ∂(ν d) := by
  have hrow' : RowBound (d := d) (diagKernel N) A := fun t k => by
    rw [rowSum_diagKernel]; exact hrow t
  have hcol' : ColBound (d := d) (diagKernel N) B := fun τ ℓ => by
    rw [colSum_diagKernel]; exact hcol τ
  have h := lintegral_TKbarE_sq_le (measurable_diagKernel hN) hG hA hrow' hcol'
  refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) h
  rw [TKbarE_diagKernel]

/-- Measurability of the `k`-diagonal operator, in the exact shape the consumer integrates. -/
theorem measurable_diagOp {N : ℝ → ℝ → ℝ} (hN : Measurable (Function.uncurry N))
    {G : X d → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : X d => ∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal (N p.1 τ) * G (τ, p.2) := by
  have h := measurable_TKbarE (measurable_diagKernel hN) hG
  have hfun : (fun p : X d => ∫⁻ τ in Set.Ici (0 : ℝ), ENNReal.ofReal (N p.1 τ) * G (τ, p.2))
      = TKbarE (diagKernel N) G := by
    funext p; rw [TKbarE_diagKernel]
  rw [hfun]
  exact h

end SchurTest
