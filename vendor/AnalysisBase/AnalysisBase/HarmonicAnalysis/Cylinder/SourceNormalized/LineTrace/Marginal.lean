import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.EtaDeriv

/-!
# The velocity split, the marginal transform, and the Cauchy–Schwarz core of the line trace

Blueprint items 25.22–25.27 — the analytic engine room of tex B **Thm 7** (uniform Sobolev trace on
lines, `H^{mm}(ℝⁿ) → L²(ℝ ω)` for `mm > (n-1)/2`).  The source statement itself is assembled in
`AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.LineTrace.Trace`.

## Why this file exists at all

Mathlib has **no** Sobolev spaces, **no** trace/restriction theorem and **no** marginal (X-ray)
transform, so tex B Thm 7 is a genuine multi-step analysis proof rather than a wrapper on an
existing isometry.  The five moves, all in the coordinate direction `e₀ = single 0 1`:

1. `velocitySplit` (25.22) — the measure-preserving identification
   `EuclideanSpace ℝ (Fin (m+1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m)`, assembled from
   `PiLp.volume_preserving_ofLp`, `volume_preserving_piFinSuccAbove` at the index `0`, and
   `PiLp.volume_preserving_toLp` on the transverse factor.  Only measure preservation and the norm
   identity `‖v‖² = (v 0)² + ‖v'‖²` are needed — no `LinearIsometryEquiv`.
2. `rotateToDir` (25.23) — the rotation carrying `e₀` to a prescribed unit direction `ω`, obtained
   by extending the orthonormal singleton `{ω}` to an orthonormal basis.  This is the *mechanism*
   that makes tex B Thm 7's "the constant is uniform in the direction `ω`" a theorem rather than an
   assertion: the constant is produced once, before `ω` is quantified.
3. `marginal` (25.24) and `fourier_marginal` (25.25) — the marginal
   `g s = ∫ y, G (s, y)` and the identity `𝓕 g r = 𝓕 G (r • e₀)`, i.e. **the restriction of `𝓕 G`
   to a line is the one-dimensional transform of the marginal**.  That is the content of the trace
   theorem; everything else is estimates.
4. `integral_norm_sq_marginal_le` (25.26) — Cauchy–Schwarz on the transverse slice against the
   Japanese-bracket weight `⟨y⟩^{-mm}`.  The finiteness of `C_trace m mm` is where the source's
   threshold `mm > (n-1)/2` is genuinely used: it is *exactly* the hypothesis of Mathlib's
   `integrable_rpow_neg_one_add_norm_sq` at `E = EuclideanSpace ℝ (Fin m)`, `r = 2 mm`.
5. `integral_norm_sq_fourier_marginal` (25.27) — one-dimensional Plancherel for the marginal.  The
   marginal is **not** known to be Schwartz (proving that would need seminorm estimates Mathlib does
   not have), so this routes through `L¹ ∩ L²` via the repo's own Phase-1 lemma
   `FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral`.

## Disclosed reshaping of blueprint item 25.26

The Cauchy–Schwarz step is carried out in `ℝ≥0∞` (`lintegral_enorm_sq_marginal_le`, off the generic
`lintegral_mul_sq_le`), precisely to avoid an unjustified `Integrable` side condition on the
transverse slice for *every* `s` rather than almost every `s`.  The blueprint's Bochner statement
`integral_norm_sq_marginal_le` is then derived from it, together with `memLp_marginal` and
`integrable_norm_sq_marginal`, which the `ℝ≥0∞` bound supplies for free.  Nothing is weaker: the
`ℝ≥0∞` form implies the Bochner form and additionally certifies that both sides are finite.

The right-hand side `∫ v, ⟨v⟩^{2mm} ‖G v‖²` is genuinely integrable for Schwartz `G`
(`integrable_velocityBracket_pow_mul_norm_sq`), so the Bochner statement is not vacuous — that fact
is proved here by exhibiting the integrand as `‖H‖` for the Schwartz function
`H = G · (⟨·⟩^{2mm} G)`, using that `⟨v⟩^{2mm} = (1 + ‖v‖²)^{mm}` is a polynomial, hence of
temperate growth.

## The `2 * Real.pi` invariant

`Real.pi` does **not** occur in the code of this file: the `𝓕` used throughout is Mathlib's unitary
transform (kernel `e^{-2πi⟪·,·⟫}`), for which every statement here is constant-free, and no source
normalization is applied until `LineTrace/Trace.lean`'s unnormalized duality.  The file nevertheless
lives under `SourceNormalized/`, where the repo-wide confinement of `2 * Real.pi` is lifted.

## Main declarations

* `velocitySplit`, `measurePreserving_velocitySplit`, `norm_sq_velocitySplit_symm` (25.22).
* `rotateToDir` (25.23).
* `marginal`, `integrable_marginal`, `stronglyMeasurable_marginal` (25.24).
* **`fourier_marginal`** (25.25).
* `C_trace`, `C_trace_pos`, `integrable_transverse_bracket`, `lintegral_mul_sq_le`,
  **`lintegral_enorm_sq_marginal_le`**, `memLp_marginal`,
  **`integral_norm_sq_marginal_le`** (25.26).
* **`integral_norm_sq_fourier_marginal`** (25.27).
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap CylinderFourier

variable {m n : ℕ}

/-! ## Item 25.22 — the measure-preserving velocity split -/

noncomputable def velocitySplit (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin m → ℝ))))

theorem velocitySplit_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    velocitySplit m v = (v 0, (WithLp.toLp 2 fun i : Fin m => v i.succ)) := rfl

theorem measurePreserving_velocitySplit (m : ℕ) :
    MeasurePreserving (velocitySplit m) volume volume := by
  have h1 : MeasurePreserving
      (WithLp.ofLp : EuclideanSpace ℝ (Fin (m + 1)) → (Fin (m + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (m + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have h3 : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))
  exact h3.comp (h2.comp h1)

theorem measurePreserving_velocitySplit_symm (m : ℕ) :
    MeasurePreserving (velocitySplit m).symm volume volume :=
  (measurePreserving_velocitySplit m).symm _

theorem norm_sq_velocitySplit (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + ‖(velocitySplit m v).2‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, velocitySplit_apply, norm_sq_eq_sum_sq, Fin.sum_univ_succ]

theorem velocitySplit_symm_apply_zero (m : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    (velocitySplit m).symm p 0 = p.1 := by
  have h := (velocitySplit m).apply_symm_apply p
  rw [velocitySplit_apply] at h
  exact congrArg Prod.fst h

theorem velocitySplit_symm_fst (m : ℕ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (velocitySplit m).symm (s, y) 0 = s :=
  velocitySplit_symm_apply_zero m (s, y)

theorem velocitySplit_symm_snd (m : ℕ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (velocitySplit m ((velocitySplit m).symm (s, y))).2 = y := by
  rw [(velocitySplit m).apply_symm_apply]

theorem norm_sq_velocitySplit_symm (m : ℕ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖(velocitySplit m).symm (s, y)‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_sq_velocitySplit m ((velocitySplit m).symm (s, y)), velocitySplit_symm_fst,
    velocitySplit_symm_snd]

/-! ## Item 25.23 — the rotation carrying `e₀` to a prescribed unit direction -/

theorem rotateToDir {n : ℕ} (ω : EuclideanSpace ℝ (Fin (n + 1))) (hω : ‖ω‖ = 1) :
    ∃ A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      A (EuclideanSpace.single 0 1) = ω := by
  haveI : Unique (({0} : Set (Fin (n + 1))) : Type) := Set.uniqueSingleton 0
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = Fintype.card (Fin (n + 1)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have horth : Orthonormal ℝ
      (Set.restrict ({0} : Set (Fin (n + 1))) (fun _ : Fin (n + 1) => ω)) := by
    constructor
    · intro _; exact hω
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b.repr.symm, ?_⟩
  rw [b.repr_symm_single]
  exact hb 0 rfl

/-! ## Item 25.24 — the marginal (X-ray) transform along `e₀` -/

noncomputable def marginal (m : ℕ) (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) (s : ℝ) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin m), G ((velocitySplit m).symm (s, y))

theorem stronglyMeasurable_comp_velocitySplit_symm (m : ℕ)
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    StronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => G ((velocitySplit m).symm p)) :=
  (G.continuous.measurable.comp (velocitySplit m).symm.measurable).stronglyMeasurable

theorem integrable_comp_velocitySplit_symm (m : ℕ)
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => G ((velocitySplit m).symm p))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) := by
  rw [← Measure.volume_eq_prod]
  exact ((measurePreserving_velocitySplit_symm m).integrable_comp
    G.integrable.aestronglyMeasurable).mpr G.integrable

/-- The measure-preserving split, as an integral transfer principle: an integral over
`EuclideanSpace ℝ (Fin (m+1))` is the product integral of the pulled-back integrand. -/
theorem integral_comp_velocitySplit_symm (m : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : EuclideanSpace ℝ (Fin (m + 1)) → H) :
    ∫ p : ℝ × EuclideanSpace ℝ (Fin m), g ((velocitySplit m).symm p)
        ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m))))
      = ∫ v : EuclideanSpace ℝ (Fin (m + 1)), g v := by
  rw [← Measure.volume_eq_prod]
  exact (measurePreserving_velocitySplit_symm m).integral_comp' g

/-- The `∫⁻` form of the same transfer principle. -/
theorem lintegral_comp_velocitySplit_symm (m : ℕ)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin m), g ((velocitySplit m).symm p)
        ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m))))
      = ∫⁻ v : EuclideanSpace ℝ (Fin (m + 1)), g v := by
  rw [← Measure.volume_eq_prod]
  exact (measurePreserving_velocitySplit_symm m).lintegral_comp hg

theorem stronglyMeasurable_marginal (m : ℕ) (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    StronglyMeasurable (marginal m G) :=
  (stronglyMeasurable_comp_velocitySplit_symm m G).integral_prod_right'

theorem integrable_marginal (m : ℕ) (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    Integrable (marginal m G) :=
  (integrable_comp_velocitySplit_symm m G).integral_prod_left

/-! ## Item 25.25 — restriction of `𝓕 G` to the `e₀`-line is the 1-D transform of the marginal -/

theorem fourier_marginal (m : ℕ) (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) (r : ℝ) :
    𝓕 (marginal m G) r
      = 𝓕 (G : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))) := by
  have hinnerR : ∀ s : ℝ, (inner ℝ s r : ℝ) = s * r := by
    intro s
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul_abs_self, abs_mul_abs_self,
      abs_mul_abs_self]
    ring
  have hinnerE : ∀ p : ℝ × EuclideanSpace ℝ (Fin m),
      (inner ℝ ((velocitySplit m).symm p)
        (r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))) : ℝ) = p.1 * r := by
    intro p
    rw [real_inner_smul_right, inner_single_eq_apply, velocitySplit_symm_apply_zero, mul_comm]
  have hsmeas : StronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        𝐞 (-(p.1 * r)) • G ((velocitySplit m).symm p)) := by
    have hPhase : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => -(p.1 * r)) :=
      (continuous_fst.mul continuous_const).neg
    exact (Real.continuous_fourierChar.comp hPhase).stronglyMeasurable.smul
      (stronglyMeasurable_comp_velocitySplit_symm m G)
  have hint : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        𝐞 (-(p.1 * r)) • G ((velocitySplit m).symm p))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) := by
    refine Integrable.mono' (integrable_comp_velocitySplit_symm m G).norm
      hsmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    simp
  rw [Real.fourier_eq, Real.fourier_eq]
  calc ∫ s : ℝ, 𝐞 (-(inner ℝ s r : ℝ)) • marginal m G s
      = ∫ s : ℝ, ∫ y : EuclideanSpace ℝ (Fin m),
          𝐞 (-(s * r)) • G ((velocitySplit m).symm (s, y)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        change 𝐞 (-(inner ℝ s r : ℝ)) • marginal m G s
          = ∫ y : EuclideanSpace ℝ (Fin m), 𝐞 (-(s * r)) • G ((velocitySplit m).symm (s, y))
        rw [hinnerR s, marginal]
        simp only [Circle.smul_def]
        rw [integral_smul]
    _ = ∫ p : ℝ × EuclideanSpace ℝ (Fin m), 𝐞 (-(p.1 * r)) • G ((velocitySplit m).symm p)
          ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
        (integral_prod _ hint).symm
    _ = ∫ v : EuclideanSpace ℝ (Fin (m + 1)),
          𝐞 (-(inner ℝ v (r • (EuclideanSpace.single 0 1 :
            EuclideanSpace ℝ (Fin (m + 1)))) : ℝ)) • G v := by
        rw [← integral_comp_velocitySplit_symm m
          (fun v : EuclideanSpace ℝ (Fin (m + 1)) =>
            𝐞 (-(inner ℝ v (r • (EuclideanSpace.single 0 1 :
              EuclideanSpace ℝ (Fin (m + 1)))) : ℝ)) • G v)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        change 𝐞 (-(p.1 * r)) • G ((velocitySplit m).symm p)
          = 𝐞 (-(inner ℝ ((velocitySplit m).symm p) (r • (EuclideanSpace.single 0 1 :
              EuclideanSpace ℝ (Fin (m + 1)))) : ℝ)) • G ((velocitySplit m).symm p)
        rw [hinnerE p]

/-! ## Item 25.26 — the Cauchy–Schwarz core -/

theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * (∫⁻ a, g a ^ 2 ∂μ) := by
  have hsq : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x => by
    rw [← ENNReal.rpow_natCast x 2]; norm_num
  have hroot : ∀ X : ℝ≥0∞, (X ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = X := fun X => by
    rw [← ENNReal.rpow_natCast (X ^ (1 / 2 : ℝ)) 2, ← ENNReal.rpow_mul]
    norm_num
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf hg
  simp only [Pi.mul_apply, hsq] at h
  calc (∫⁻ a, f a * g a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = (∫⁻ a, f a ^ 2 ∂μ) * (∫⁻ a, g a ^ 2 ∂μ) := by
        rw [mul_pow, hroot, hroot]

theorem velocityBracket_pow_two_mul (mm : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    velocityBracket v ^ (2 * mm) = (1 + ‖v‖ ^ 2) ^ mm := by
  rw [pow_mul, velocityBracket_sq]

theorem hasTemperateGrowth_velocityBracket_pow (n mm : ℕ) :
    (fun v : EuclideanSpace ℝ (Fin n) => ((velocityBracket v ^ (2 * mm) : ℝ) : ℂ)
      ).HasTemperateGrowth := by
  have heq : (fun v : EuclideanSpace ℝ (Fin n) => ((velocityBracket v ^ (2 * mm) : ℝ) : ℂ))
      = (fun x : ℝ => (x : ℂ)) ∘
        fun v : EuclideanSpace ℝ (Fin n) => (1 + ‖v‖ ^ 2) ^ ((mm : ℕ) : ℝ) := by
    funext v
    simp only [Function.comp_apply]
    rw [Real.rpow_natCast, velocityBracket_pow_two_mul]
  rw [heq]
  exact (ContinuousLinearMap.hasTemperateGrowth Complex.ofRealCLM).comp
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ _)

/-- Multiplication by the velocity-moment weight `⟨v⟩^{2mm}` — a polynomial, hence of temperate
growth — as a continuous linear operator on `𝓢`. -/
noncomputable def bracketMulCLM (n mm : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    fun v : EuclideanSpace ℝ (Fin n) => ((velocityBracket v ^ (2 * mm) : ℝ) : ℂ)

@[simp]
theorem bracketMulCLM_apply (n mm : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) :
    bracketMulCLM n mm g v = ((velocityBracket v ^ (2 * mm) : ℝ) : ℂ) * g v := by
  rw [bracketMulCLM,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_velocityBracket_pow n mm),
    smul_eq_mul]

theorem integrable_velocityBracket_pow_mul_norm_sq (mm : ℕ)
    (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable fun v : EuclideanSpace ℝ (Fin n) =>
      velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2 := by
  set H : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (G : EuclideanSpace ℝ (Fin n) → ℂ) (bracketMulCLM n mm G) with hH
  have hpt : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖H v‖ = velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2 := by
    intro v
    rw [hH, SchwartzMap.smulLeftCLM_apply_apply G.hasTemperateGrowth, smul_eq_mul,
      bracketMulCLM_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (velocityBracket_pos v).le (2 * mm))]
    ring
  exact (H.integrable.norm).congr (Filter.Eventually.of_forall hpt)

noncomputable def C_trace (m mm : ℕ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin m), (1 + ‖y‖ ^ 2) ^ (-(mm : ℝ))

theorem transverse_bracket_pos (mm : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    0 < (1 + ‖y‖ ^ 2) ^ (-(mm : ℝ)) :=
  Real.rpow_pos_of_pos (by positivity) _

theorem integrable_transverse_bracket (m mm : ℕ) (hmm : (m : ℝ) < 2 * mm) :
    Integrable fun y : EuclideanSpace ℝ (Fin m) => (1 + ‖y‖ ^ 2) ^ (-(mm : ℝ)) := by
  have h := integrable_rpow_neg_one_add_norm_sq
    (E := EuclideanSpace ℝ (Fin m)) (μ := volume) (r := 2 * mm)
    (by rw [finrank_euclideanSpace_fin]; exact hmm)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  rw [show -(2 * (mm : ℝ)) / 2 = -(mm : ℝ) by ring]

theorem C_trace_pos (m mm : ℕ) (hmm : (m : ℝ) < 2 * mm) : 0 < C_trace m mm := by
  rw [C_trace, integral_pos_iff_support_of_nonneg
    (fun y => (transverse_bracket_pos mm y).le) (integrable_transverse_bracket m mm hmm)]
  have hsupp : Function.support
      (fun y : EuclideanSpace ℝ (Fin m) => (1 + ‖y‖ ^ 2) ^ (-(mm : ℝ))) = Set.univ := by
    ext y
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (transverse_bracket_pos mm y).ne'
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- The `⟨v⟩^{2mm}`-weighted squared modulus of `G`, in `ℝ≥0∞` — the shape in which the
Cauchy–Schwarz estimate is assembled, so that no integrability side condition is needed until the
very last step. -/
noncomputable def bracketEnormSq (mm : ℕ) (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (velocityBracket v ^ (2 * mm)) * ‖G v‖ₑ ^ 2

theorem measurable_bracketEnormSq (mm : ℕ) (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Measurable (bracketEnormSq mm G) :=
  (((continuous_velocityBracket.measurable).pow_const _).ennreal_ofReal).mul
    ((G.continuous.measurable.enorm).pow_const 2)

theorem bracketEnormSq_eq_ofReal (mm : ℕ) (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (v : EuclideanSpace ℝ (Fin n)) :
    bracketEnormSq mm G v = ENNReal.ofReal (velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2) := by
  rw [bracketEnormSq, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg (velocityBracket_pos v).le _)]

theorem lintegral_bracketEnormSq (mm : ℕ) (G : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∫⁻ v : EuclideanSpace ℝ (Fin n), bracketEnormSq mm G v
      = ENNReal.ofReal (∫ v : EuclideanSpace ℝ (Fin n),
          velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_velocityBracket_pow_mul_norm_sq mm G)
    (Filter.Eventually.of_forall fun v =>
      mul_nonneg (pow_nonneg (velocityBracket_pos v).le _) (sq_nonneg _))]
  exact lintegral_congr fun v => bracketEnormSq_eq_ofReal mm G v

/-- **Item 25.26, per line parameter.**  Cauchy–Schwarz on the transverse slice, against the
Japanese-bracket weight `⟨y⟩^{-mm}`.  This is where the source's threshold `mm > (n-1)/2` is used:
it is exactly the condition making `C_trace m mm` finite. -/
theorem enorm_sq_marginal_le (m mm : ℕ) (hmm : (m : ℝ) < 2 * mm)
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) (s : ℝ) :
    ‖marginal m G s‖ₑ ^ 2
      ≤ ENNReal.ofReal (C_trace m mm)
        * ∫⁻ y : EuclideanSpace ℝ (Fin m),
            bracketEnormSq mm G ((velocitySplit m).symm (s, y)) := by
  have hbase : ∀ y : EuclideanSpace ℝ (Fin m), (0 : ℝ) < 1 + ‖y‖ ^ 2 := fun y => by positivity
  set F : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun y => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(mm : ℝ) / 2)) with hFdef
  set Q : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun y => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ ((mm : ℝ) / 2))
      * ‖G ((velocitySplit m).symm (s, y))‖ₑ with hQdef
  have hFmeas : Measurable F :=
    ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin m) =>
      (1 + ‖y‖ ^ 2) ^ (-(mm : ℝ) / 2))).ennreal_ofReal
  have hQmeas : Measurable Q :=
    (((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin m) =>
      (1 + ‖y‖ ^ 2) ^ ((mm : ℝ) / 2))).ennreal_ofReal).mul
        ((G.continuous.measurable.comp ((velocitySplit m).symm.measurable.comp
          (measurable_const.prodMk measurable_id))).enorm)
  -- the factorization `⟨y⟩^{-mm} · ⟨y⟩^{mm} = 1`
  have hFQ : ∀ y : EuclideanSpace ℝ (Fin m),
      F y * Q y = ‖G ((velocitySplit m).symm (s, y))‖ₑ := by
    intro y
    rw [hFdef, hQdef]
    simp only
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hbase y).le _),
      ← Real.rpow_add (hbase y), neg_div, neg_add_cancel, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
  -- Step 1: modulus of an integral is at most the integral of the modulus
  have hstep1 : ‖marginal m G s‖ₑ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin m), F y * Q y := by
    rw [lintegral_congr hFQ]
    exact enorm_integral_le_lintegral_enorm _
  -- Step 2: `∫⁻ F² = C_trace`
  have hF2 : ∫⁻ y : EuclideanSpace ℝ (Fin m), F y ^ 2 = ENNReal.ofReal (C_trace m mm) := by
    have hpt : ∀ y : EuclideanSpace ℝ (Fin m),
        F y ^ 2 = ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(mm : ℝ))) := by
      intro y
      rw [hFdef]
      simp only
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (hbase y).le _),
        ← Real.rpow_natCast ((1 + ‖y‖ ^ 2) ^ (-(mm : ℝ) / 2)) 2, ← Real.rpow_mul (hbase y).le]
      norm_num
    rw [lintegral_congr hpt, C_trace,
      ofReal_integral_eq_lintegral_ofReal (integrable_transverse_bracket m mm hmm)
        (Filter.Eventually.of_forall fun y => (transverse_bracket_pos mm y).le)]
  -- Step 3: `∫⁻ Q² ≤ ∫⁻` the full weighted density on the slice
  have hQ2 : ∫⁻ y : EuclideanSpace ℝ (Fin m), Q y ^ 2
      ≤ ∫⁻ y : EuclideanSpace ℝ (Fin m),
          bracketEnormSq mm G ((velocitySplit m).symm (s, y)) := by
    refine lintegral_mono fun y => ?_
    have hweight : (1 + ‖y‖ ^ 2) ^ ((mm : ℕ) : ℝ)
        ≤ velocityBracket ((velocitySplit m).symm (s, y)) ^ (2 * mm) := by
      rw [velocityBracket_pow_two_mul, norm_sq_velocitySplit_symm, Real.rpow_natCast]
      exact pow_le_pow_left₀ (hbase y).le (by nlinarith [sq_nonneg s]) mm
    rw [hQdef, bracketEnormSq]
    simp only
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg (hbase y).le _),
      ← Real.rpow_natCast ((1 + ‖y‖ ^ 2) ^ ((mm : ℝ) / 2)) 2, ← Real.rpow_mul (hbase y).le]
    have hexp : (mm : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((mm : ℕ) : ℝ) := by norm_num
    rw [hexp]
    gcongr
  calc ‖marginal m G s‖ₑ ^ 2
      ≤ (∫⁻ y : EuclideanSpace ℝ (Fin m), F y * Q y) ^ 2 := by gcongr
    _ ≤ (∫⁻ y : EuclideanSpace ℝ (Fin m), F y ^ 2)
          * ∫⁻ y : EuclideanSpace ℝ (Fin m), Q y ^ 2 :=
        lintegral_mul_sq_le _ hFmeas.aemeasurable hQmeas.aemeasurable
    _ ≤ ENNReal.ofReal (C_trace m mm)
          * ∫⁻ y : EuclideanSpace ℝ (Fin m),
              bracketEnormSq mm G ((velocitySplit m).symm (s, y)) := by
        rw [hF2]
        gcongr

theorem lintegral_enorm_sq_marginal_le (m mm : ℕ) (hmm : (m : ℝ) < 2 * mm)
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    ∫⁻ s : ℝ, ‖marginal m G s‖ₑ ^ 2
      ≤ ENNReal.ofReal (C_trace m mm
          * ∫ v : EuclideanSpace ℝ (Fin (m + 1)),
              velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2) := by
  have hmeas := measurable_bracketEnormSq mm G
  have hcomp : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
      bracketEnormSq mm G ((velocitySplit m).symm p) :=
    hmeas.comp (velocitySplit m).symm.measurable
  calc ∫⁻ s : ℝ, ‖marginal m G s‖ₑ ^ 2
      ≤ ∫⁻ s : ℝ, ENNReal.ofReal (C_trace m mm)
          * ∫⁻ y : EuclideanSpace ℝ (Fin m),
              bracketEnormSq mm G ((velocitySplit m).symm (s, y)) :=
        lintegral_mono fun s => enorm_sq_marginal_le m mm hmm G s
    _ = ENNReal.ofReal (C_trace m mm)
          * ∫⁻ s : ℝ, ∫⁻ y : EuclideanSpace ℝ (Fin m),
              bracketEnormSq mm G ((velocitySplit m).symm (s, y)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (C_trace m mm)
          * ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin m),
              bracketEnormSq mm G ((velocitySplit m).symm p)
              ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) := by
        rw [lintegral_prod _ hcomp.aemeasurable]
    _ = ENNReal.ofReal (C_trace m mm)
          * ∫⁻ v : EuclideanSpace ℝ (Fin (m + 1)), bracketEnormSq mm G v := by
        rw [lintegral_comp_velocitySplit_symm m hmeas]
    _ = ENNReal.ofReal (C_trace m mm)
          * ENNReal.ofReal (∫ v : EuclideanSpace ℝ (Fin (m + 1)),
              velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2) := by
        rw [lintegral_bracketEnormSq]
    _ = ENNReal.ofReal (C_trace m mm
          * ∫ v : EuclideanSpace ℝ (Fin (m + 1)),
              velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2) :=
        (ENNReal.ofReal_mul (C_trace_pos m mm hmm).le).symm

theorem enorm_norm_sq_marginal (m : ℕ) (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) (s : ℝ) :
    ‖(‖marginal m G s‖ ^ 2)‖ₑ = ‖marginal m G s‖ₑ ^ 2 := by
  rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem integrable_norm_sq_marginal (m mm : ℕ) (hmm : (m : ℝ) < 2 * mm)
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    Integrable fun s : ℝ => ‖marginal m G s‖ ^ 2 := by
  refine ⟨(((stronglyMeasurable_marginal m G).norm).pow 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_congr (enorm_norm_sq_marginal m G)]
  exact lt_of_le_of_lt (lintegral_enorm_sq_marginal_le m mm hmm G) ENNReal.ofReal_lt_top

theorem memLp_marginal (m mm : ℕ) (hmm : (m : ℝ) < 2 * mm)
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    MemLp (marginal m G) 2 :=
  (memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_marginal m G).aestronglyMeasurable).mpr
      (integrable_norm_sq_marginal m mm hmm G)

theorem integral_norm_sq_marginal_le (m mm : ℕ) (hmm : (m : ℝ) < 2 * mm)
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    ∫ s : ℝ, ‖marginal m G s‖ ^ 2
      ≤ C_trace m mm
          * ∫ v : EuclideanSpace ℝ (Fin (m + 1)),
              velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2 := by
  have hI := integrable_norm_sq_marginal m mm hmm G
  have hCnn : (0 : ℝ) ≤ C_trace m mm
      * ∫ v : EuclideanSpace ℝ (Fin (m + 1)), velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2 :=
    mul_nonneg (C_trace_pos m mm hmm).le
      (integral_nonneg fun v => mul_nonneg (pow_nonneg (velocityBracket_pos v).le _) (sq_nonneg _))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun s => sq_nonneg _)
    hI.aestronglyMeasurable]
  have hpt : ∀ s : ℝ,
      ENNReal.ofReal (‖marginal m G s‖ ^ 2) = ‖marginal m G s‖ₑ ^ 2 := by
    intro s
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [lintegral_congr hpt]
  calc (∫⁻ s : ℝ, ‖marginal m G s‖ₑ ^ 2).toReal
      ≤ (ENNReal.ofReal (C_trace m mm
          * ∫ v : EuclideanSpace ℝ (Fin (m + 1)),
              velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_enorm_sq_marginal_le m mm hmm G)
    _ = C_trace m mm
          * ∫ v : EuclideanSpace ℝ (Fin (m + 1)),
              velocityBracket v ^ (2 * mm) * ‖G v‖ ^ 2 := ENNReal.toReal_ofReal hCnn

/-! ## Item 25.27 — 1-D Plancherel for the marginal, via `L¹ ∩ L²` -/

theorem integral_norm_sq_fourier_marginal (m mm : ℕ) (hmm : (m : ℝ) < 2 * mm)
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    ∫ r : ℝ, ‖𝓕 (marginal m G) r‖ ^ 2 = ∫ s : ℝ, ‖marginal m G s‖ ^ 2 := by
  have hint := integrable_marginal m G
  have hL2 := memLp_marginal m mm hmm G
  have hae : ((𝓕 (hL2.toLp (marginal m G)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ)
      =ᵐ[volume] 𝓕 (marginal m G) :=
    FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hint hL2
  calc ∫ r : ℝ, ‖𝓕 (marginal m G) r‖ ^ 2
      = ∫ r : ℝ,
          ‖((𝓕 (hL2.toLp (marginal m G)) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) r‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with r hr
        rw [hr]
    _ = ‖(𝓕 (hL2.toLp (marginal m G)) : Lp ℂ 2 (volume : Measure ℝ))‖ ^ 2 :=
        (normSq_L2_eq_integral _ _).symm
    _ = ‖hL2.toLp (marginal m G)‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ s : ℝ, ‖((hL2.toLp (marginal m G) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) s‖ ^ 2 :=
        normSq_L2_eq_integral _ _
    _ = ∫ s : ℝ, ‖marginal m G s‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hL2.coeFn_toLp] with s hs
        rw [hs]

end CylinderFourier
