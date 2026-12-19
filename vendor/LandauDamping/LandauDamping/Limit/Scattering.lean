import LandauDamping.Limit.ScatteringData
import LandauDamping.Limit.FieldUniform
import LandauDamping.Gevrey.Nonlinear.Trilinear
import LandauDamping.Base.GevreySymbol.GaussAbsorption

/-!
# `prop:P15-scattering` — the profile scatters in `X_scat`

Layer F of the ε-limit packet, stated against the `ScatteringData` bundle (gate **G-2**, branch
(b)) rather than against the limit object `thm:P15-limit` would construct.

## The mechanism, and where the decay comes from

`𝓔_τ(f(τ))` is only **bounded** — it does not decay — so no amount of energy bookkeeping produces
a Cauchy property in time. The decay comes from the *density*: `Rho_ε(∞) ≤ 2K_ρε₀` is a
**weighted `L²_τ`** bound on `‖A(τ)ρ̂(τ)‖_{ℓ²_k}`, and `field_le_streamNorm` converts it into a
bound on the field. Cauchy–Schwarz against the integrable weight `⟨τ⟩^{-b}` then makes the field
`L¹_τ` on tails, with a tail that vanishes, and the Duhamel increment turns that into the Cauchy
property.

`field_le_streamNorm` is therefore `lem:P15-field` Steps 1–3 run **without** absorbing the density
factor into the joint Sobolev norm: it stops at `∑_{k}⟨k⟩‖Ê(k)‖ ≤ C‖Aρ̂(τ)‖_{ℓ²_k}`, which is the
landed `Nonlinear.field_l1_le_one_bracket`, and only then crosses into `W^{1,∞}_{z,v}` through
`phaseSupSobolevNorm_barePullbackField_le` (Step 4). That is the whole content of the estimate.

## Correction C4 (`scattering_tail_integrable`)

The source's own transcription of the Cauchy–Schwarz step bounds an `L^1_τ(0,∞)` quantity by an
`L^2_τ` one **with no weight**, which is false. The repair is the weight `⟨τ⟩^{-b}`: the pair
`(1+τ)⟨τ⟩^{-b}` and `⟨τ⟩^{b}‖Aρ̂(τ)‖` has an integrable first factor exactly because `b > 6`, and
that is what `scattering_tail_integrable` records.

## Finding M4 (`scattering`)

`eq:P15-scattering-concl` displays the prefactor `C_scat·K_ρK_E·ε₀²`, but the proof produces
`C·K_E·ε₀·(tail)^{1/2}` — an extra factor `K_ρε₀` appears in the statement that the proof never
generates. The Lean constant is therefore existentially bound and depends on the fixed data,
`K_E` and `ε₀`; the qualitative conclusion, convergence to `f_∞` in `X_scat`, is unaffected.

## Interval and regime

Everything is on the forward half-line `[0,∞)`; the tail integrals run over `(t,∞)` and the
increment estimates over `(t,t']` with `0 ≤ t ≤ t'`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis
open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-! ## The constant of the scattering field bound

`scatFieldConst`, `half_dim_lt_sigma_sub_one` and the two sign lemmas **moved to
`Limit/ScatteringData.lean` on 2026-09-06**, unchanged, because
`ScatteringData.duhamelIncrement`'s re-contracted right-hand side (`streamFieldEnvelope`) states
its bound at that constant. They are imported from there under the same names; every use in this
file and in `Limit/WeightedScattering/` is unaffected. -/

/-! ## Item 29 — the field, bounded by the density -/

/-- **`prop:P15-scattering`, the density-tracking display.**

    ‖𝓕[f](τ)‖_{W^{1,∞}_{z,v}} ≤ (1+τ)·C(d,σ,C_W)·‖A(τ)ρ̂(τ)‖_{ℓ²_k} .

`lem:P15-field` Steps 1–3 rerun **without** absorbing the density factor into `𝔐`: the mode sum
stops at `Nonlinear.field_l1_le_one_bracket`'s `C_W·latticeBracketConst d (σ−1)·‖Aρ̂(τ)‖`, and
Step 4 (`phaseSupSobolevNorm_barePullbackField_le`) carries it into `W^{1,∞}_{z,v}`. This is what
makes the scattering argument work at merely **bounded** energy: all the decay is in `Aρ̂`. -/
theorem field_le_streamNorm (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ)
      ≤ ENNReal.ofReal
          ((1 + τ) * (scatFieldConst d P C_W * streamDensityNorm P (SD.f τ 0) τ)) := by
  have hσd : (d : ℝ) / 2 < P.sigma - 1 := half_dim_lt_sigma_sub_one P
  have hlam : (0 : ℝ) ≤ lam P τ := (lam_pos P τ).le
  set ρ : LatticeVec d → ℂ := bareTrace (SD.f τ 0) τ with hρdef
  obtain ⟨hsummE, hboundE⟩ :=
    Nonlinear.field_l1_le_one_bracket hσd hlam SD.hCW SD.hgamma τ W ρ SD.hW (SD.hstream τ)
  set K : ℝ := C_W * latticeBracketConst d (P.sigma - 1) * streamDensityNorm P (SD.f τ 0) τ
    with hKdef
  have hK0 : 0 ≤ K := by
    have h2 : 0 < latticeBracketConst d (P.sigma - 1) := latticeBracketConst_pos hσd
    have h3 : 0 ≤ streamDensityNorm P (SD.f τ 0) τ := streamDensityNorm_nonneg P _ _
    have h1 := SD.hCW
    rw [hKdef]
    positivity
  -- each component of the bare field coefficient is dominated by the vector field symbol
  have hcomp : ∀ (j : Fin d) (k : LatticeVec d),
      ‖bareFieldCoeff W (SD.f τ 0) τ k j‖ ≤ ‖fieldSymbol W ρ k‖ := by
    intro j k
    rw [norm_bareFieldCoeff, norm_fieldSymbol]
    have h1 : |(k j : ℝ)| ≤ latticeNorm k := abs_intCast_le_latticeNorm k j
    have hW0 : (0 : ℝ) ≤ ‖W k‖ := norm_nonneg _
    have hρ0 : (0 : ℝ) ≤ ‖ρ k‖ := norm_nonneg _
    have habs : (0 : ℝ) ≤ |(k j : ℝ)| := abs_nonneg _
    have hstep : |(k j : ℝ)| * ‖W k‖ ≤ latticeNorm k * ‖W k‖ :=
      mul_le_mul_of_nonneg_right h1 hW0
    exact mul_le_mul_of_nonneg_right hstep hρ0
  have hK : ∀ j : Fin d, ∑' k : LatticeVec d,
      latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖ ≤ K := by
    intro j
    have hle : ∀ k : LatticeVec d,
        latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖
          ≤ latticeBracket k * ‖fieldSymbol W ρ k‖ := by
      intro k
      rw [Nat.cast_one, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (hcomp j k) (latticeBracket_nonneg k)
    have hnn : ∀ k : LatticeVec d,
        (0 : ℝ) ≤ latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖ :=
      fun k => mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg k) _) (norm_nonneg _)
    have hsl : Summable fun k : LatticeVec d =>
        latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖ :=
      Summable.of_nonneg_of_le hnn hle hsummE
    calc ∑' k : LatticeVec d,
          latticeBracket k ^ ((1 : ℕ) : ℝ) * ‖bareFieldCoeff W (SD.f τ 0) τ k j‖
        ≤ ∑' k : LatticeVec d, latticeBracket k * ‖fieldSymbol W ρ k‖ :=
          Summable.tsum_le_tsum hle hsl hsummE
      _ ≤ K := hboundE
  have hmain := phaseSupSobolevNorm_barePullbackField_le (N := 1) (W := W) (b := SD.f τ 0)
    (t := τ) (K := K) hτ hK0 (SD.hpolysumm τ) hK
  refine le_trans hmain (le_of_eq ?_)
  rw [pow_one, scatFieldConst, hKdef]
  ring_nf

/-! ## Item 30 — correction C4: the Cauchy–Schwarz weight is integrable -/

/-- **`prop:P15-scattering`, the Cauchy–Schwarz weight — correction C4.**

`τ ↦ (1+τ)²⟨τ⟩^{-2b}` is integrable on every tail `(t,∞)`, because `2 − 2b < −1` as soon as
`b > 3/2`, and `ass:P01-params` gives `b > 6`.

**This is what repairs the source's own transcription**, which bounds an `L^1_τ(0,∞)` quantity by
an `L^2_τ` one with no weight at all — false as stated. The weight `⟨τ⟩^{-b}` is the repair, and
`b > 6` is what pays for it. -/
theorem scattering_tail_integrable (P : LDParameters d) (t : ℝ) :
    IntegrableOn (fun τ : ℝ => (1 + τ) ^ 2 * jbr τ ^ (-2 * P.b)) (Set.Ioi t) := by
  have hb := P.hb
  have hexp : (2 : ℝ) - 2 * P.b < -1 := by linarith
  have hdom : Integrable (fun τ : ℝ => 2 * jbr τ ^ (2 - 2 * P.b)) :=
    (integrable_jbr_rpow hexp).const_mul 2
  have hcont : Continuous fun τ : ℝ => (1 + τ) ^ 2 * jbr τ ^ (-2 * P.b) :=
    ((continuous_const.add continuous_id).pow 2).mul (continuous_jbr_rpow _)
  refine (Integrable.mono' hdom hcont.aestronglyMeasurable ?_).integrableOn
  refine Filter.Eventually.of_forall fun τ => ?_
  have hjb : (0 : ℝ) < jbr τ := jbr_pos τ
  have hsq : jbr τ ^ (2 : ℝ) = 1 + τ ^ 2 := by
    rw [jbr_rpow_eq_one_add_sq_rpow]
    norm_num
  have hsplit : jbr τ ^ (2 - 2 * P.b) = jbr τ ^ (2 : ℝ) * jbr τ ^ (-2 * P.b) := by
    rw [← Real.rpow_add hjb]
    congr 1
    ring
  have hpow : (0 : ℝ) < jbr τ ^ (-2 * P.b) := Real.rpow_pos_of_pos hjb _
  have hbase : (1 + τ) ^ 2 ≤ 2 * (1 + τ ^ 2) := by nlinarith [sq_nonneg (1 - τ)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hsplit, hsq]
  nlinarith [hpow.le]

/-! ## The tail quantity -/

/-- The scattering tail `(∫_t^∞ ⟨τ⟩^{2b}‖Aρ̂(τ)‖²_{ℓ²_k} dτ)`, in the junk-free `ℝ≥0∞` form and
then `toReal`. `ScatteringData.rhoTail` bounds it by `(2K_ρε₀)²`, and it vanishes as `t → ∞`. -/
noncomputable def scatTail (P : LDParameters d) (g : ℝ → MixedCoeffField d d) (t : ℝ) : ℝ :=
  (∫⁻ τ in Set.Ioi t,
    ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (g τ) τ ^ 2)).toReal

theorem scatTail_nonneg (P : LDParameters d) (g : ℝ → MixedCoeffField d d) (t : ℝ) :
    0 ≤ scatTail P g t :=
  ENNReal.toReal_nonneg

/-- The tail is bounded by `(2K_ρε₀)²`, uniformly in `t ≥ 0` — the `ℝ≥0∞` form of
`eq:P15-limit-bounds`' density half, carried as `ScatteringData.rhoTail`. -/
theorem scatTail_le (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t : ℝ} (ht : 0 ≤ t) :
    scatTail P (fun τ => SD.f τ 0) t ≤ (2 * KRho * eps0) ^ 2 := by
  have h := SD.rhoTail t ht
  have hfin : ENNReal.ofReal ((2 * KRho * eps0) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_trans (ENNReal.toReal_mono hfin h) ?_
  rw [ENNReal.toReal_ofReal (by positivity)]

/-! ## Item 31 — the field is `L¹` on tails, with a vanishing tail

Stated in `ℝ≥0∞`: `phaseSupSobolevNorm` is `ℝ≥0∞`-valued and the Cauchy–Schwarz step is the
measure-polymorphic `CylinderFourier.lintegral_mul_sq_le`, so no `MemLp` side condition and no
junk branch appears. `ENNReal.toReal` recovers the real display where a consumer wants it. -/

/-- The `ℝ≥0∞` weight `(1+τ)⟨τ⟩^{-b}` whose square is `scattering_tail_integrable`'s integrand. -/
noncomputable def scatWeight (P : LDParameters d) (τ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + τ) * jbr τ ^ (-P.b))

/-- **`prop:P15-scattering`, the `L¹_τ` field bound.**

    ∫_t^{t'} ‖𝓕[f](τ)‖_{W^{1,∞}} dτ
      ≤ C·(∫_t^∞ (1+τ)²⟨τ⟩^{-2b} dτ)^{1/2}·(∫_t^∞ ⟨τ⟩^{2b}‖Aρ̂(τ)‖² dτ)^{1/2} ,

Cauchy–Schwarz on `(t,t']` against the splitting `(1+τ)⟨τ⟩^{-b}·⟨τ⟩^{b}‖Aρ̂(τ)‖`. The first
factor is `scattering_tail_integrable` (correction C4) and is `O(1)` uniformly in `t ≥ 0`; the
second is the tail of `Rho_ε(∞)` and vanishes. -/
theorem field_L1_tail_le (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t t' : ℝ} (ht : 0 ≤ t) :
    (∫⁻ τ in Set.Ioc t t', phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ))
      ≤ ENNReal.ofReal (scatFieldConst d P C_W)
          * (((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
              * ∫⁻ τ in Set.Ioi t,
                  ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (SD.f τ 0) τ ^ 2))
            ^ ((1 : ℝ) / 2)) := by
  classical
  have hCnn : (0 : ℝ) ≤ scatFieldConst d P C_W := scatFieldConst_nonneg P SD.hCW
  set C : ℝ := scatFieldConst d P C_W with hCdef
  set G : ℝ → ℝ := fun τ => streamDensityNorm P (SD.f τ 0) τ with hGdef
  set g : ℝ → ℝ≥0∞ := fun τ => ENNReal.ofReal (jbr τ ^ P.b * G τ) with hgdef
  have hGm : Measurable G := SD.hstreamMeas
  have hwm : AEMeasurable (scatWeight P) (volume.restrict (Set.Ioi t)) := by
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_const.add measurable_id).mul (continuous_jbr_rpow _).measurable
  have hgm : AEMeasurable g (volume.restrict (Set.Ioi t)) := by
    refine Measurable.aemeasurable ?_
    exact ENNReal.measurable_ofReal.comp ((continuous_jbr_rpow _).measurable.mul hGm)
  -- Step 1: enlarge the interval to the tail
  have hstep1 : (∫⁻ τ in Set.Ioc t t', phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ))
      ≤ ∫⁻ τ in Set.Ioi t, phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ) :=
    lintegral_mono_set fun τ hτ => hτ.1
  -- Step 2: the pointwise field bound, split against the Cauchy–Schwarz weight
  have hptw : ∀ τ ∈ Set.Ioi t,
      phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ)
        ≤ ENNReal.ofReal C * (scatWeight P τ * g τ) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) ≤ τ := le_trans ht (le_of_lt hτ)
    have hjb : (0 : ℝ) < jbr τ := jbr_pos τ
    have hG0 : (0 : ℝ) ≤ G τ := streamDensityNorm_nonneg P _ _
    have hw0 : (0 : ℝ) ≤ (1 + τ) * jbr τ ^ (-P.b) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hjb.le _)
    have hg0 : (0 : ℝ) ≤ jbr τ ^ P.b * G τ :=
      mul_nonneg (Real.rpow_nonneg hjb.le _) hG0
    have hcancel : (1 + τ) * G τ
        = ((1 + τ) * jbr τ ^ (-P.b)) * (jbr τ ^ P.b * G τ) := by
      rw [mul_assoc, ← mul_assoc (jbr τ ^ (-P.b)), ← Real.rpow_add hjb]
      norm_num
    have hfac : ENNReal.ofReal C * (scatWeight P τ * g τ)
        = ENNReal.ofReal ((1 + τ) * (C * G τ)) := by
      rw [scatWeight, hgdef, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hCnn]
      congr 1
      rw [← hcancel]; ring
    rw [hfac]
    exact field_le_streamNorm SD hτ0
  have hstep2 := setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Ioi hptw
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hstep2
  -- Step 3: Cauchy–Schwarz in `ℝ≥0∞`, no integrability side condition
  have hCS : (∫⁻ τ in Set.Ioi t, scatWeight P τ * g τ) ^ 2
      ≤ (∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2) * ∫⁻ τ in Set.Ioi t, g τ ^ 2 :=
    CylinderFourier.lintegral_mul_sq_le _ hwm hgm
  have hgsq : (∫⁻ τ in Set.Ioi t, g τ ^ 2)
      = ∫⁻ τ in Set.Ioi t,
          ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (SD.f τ 0) τ ^ 2) := by
    refine lintegral_congr fun τ => ?_
    have hjb : (0 : ℝ) < jbr τ := jbr_pos τ
    have hG0 : (0 : ℝ) ≤ G τ := streamDensityNorm_nonneg P _ _
    have hg0 : (0 : ℝ) ≤ jbr τ ^ P.b * G τ := mul_nonneg (Real.rpow_nonneg hjb.le _) hG0
    have hsq2 : (jbr τ ^ P.b) ^ 2 = jbr τ ^ (2 * P.b) := by
      rw [← Real.rpow_natCast (jbr τ ^ P.b) 2, ← Real.rpow_mul hjb.le]
      congr 1
      push_cast
      ring
    rw [hgdef, ← ENNReal.ofReal_pow hg0, mul_pow, hsq2]
  have hroot : (∫⁻ τ in Set.Ioi t, scatWeight P τ * g τ)
      ≤ ((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
          * ∫⁻ τ in Set.Ioi t, g τ ^ 2) ^ ((1 : ℝ) / 2) := by
    have h2 := ENNReal.rpow_le_rpow hCS (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    have hxx : ((∫⁻ τ in Set.Ioi t, scatWeight P τ * g τ) ^ 2) ^ ((1 : ℝ) / 2)
        = ∫⁻ τ in Set.Ioi t, scatWeight P τ * g τ := by
      rw [← ENNReal.rpow_natCast (∫⁻ τ in Set.Ioi t, scatWeight P τ * g τ) 2,
        ← ENNReal.rpow_mul]
      norm_num
    rwa [hxx] at h2
  calc (∫⁻ τ in Set.Ioc t t', phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ))
      ≤ ∫⁻ τ in Set.Ioi t, phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ) := hstep1
    _ ≤ ENNReal.ofReal C * ∫⁻ τ in Set.Ioi t, scatWeight P τ * g τ := hstep2
    _ ≤ ENNReal.ofReal C * (((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
          * ∫⁻ τ in Set.Ioi t, g τ ^ 2) ^ ((1 : ℝ) / 2)) := by
        gcongr
    _ = ENNReal.ofReal (scatFieldConst d P C_W)
          * (((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
              * ∫⁻ τ in Set.Ioi t,
                  ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (SD.f τ 0) τ ^ 2))
            ^ ((1 : ℝ) / 2)) := by rw [hgsq]

/-! ## The two tails, in `ℝ≥0∞`, and their finiteness -/

/-- The tail mass of the Cauchy–Schwarz weight, `∫_t^∞ (1+τ)²⟨τ⟩^{-2b} dτ`. Finite for every
`t ≥ 0` by `scattering_tail_integrable` (correction C4), and vanishing as `t → ∞`. -/
noncomputable def scatWeightTail (P : LDParameters d) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2

/-- The density tail in `ℝ≥0∞`; `scatTail` is its `toReal`, and `ScatteringData.rhoTail` is the
statement that it is finite. -/
noncomputable def scatTailE (P : LDParameters d) (g : ℝ → MixedCoeffField d d) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ τ in Set.Ioi t, ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (g τ) τ ^ 2)

theorem scatTail_eq_toReal (P : LDParameters d) (g : ℝ → MixedCoeffField d d) (t : ℝ) :
    scatTail P g t = (scatTailE P g t).toReal := rfl

theorem scatTailE_le (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t : ℝ} (ht : 0 ≤ t) :
    scatTailE P (fun τ => SD.f τ 0) t ≤ ENNReal.ofReal ((2 * KRho * eps0) ^ 2) :=
  SD.rhoTail t ht

theorem scatTailE_ne_top (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t : ℝ} (ht : 0 ≤ t) : scatTailE P (fun τ => SD.f τ 0) t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (scatTailE_le SD ht)

/-- The square of the Cauchy–Schwarz weight, on the forward half-line where `1 + τ ≥ 0`. -/
theorem scatWeight_sq_of_nonneg (P : LDParameters d) {τ : ℝ} (hτ : 0 ≤ τ) :
    scatWeight P τ ^ 2 = ENNReal.ofReal ((1 + τ) ^ 2 * jbr τ ^ (-2 * P.b)) := by
  have hjb : (0 : ℝ) < jbr τ := jbr_pos τ
  have h0 : (0 : ℝ) ≤ (1 + τ) * jbr τ ^ (-P.b) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hjb.le _)
  rw [scatWeight, ← ENNReal.ofReal_pow h0]
  congr 1
  rw [mul_pow, ← Real.rpow_natCast (jbr τ ^ (-P.b)) 2, ← Real.rpow_mul hjb.le]
  congr 1
  push_cast
  ring_nf

theorem scatWeightTail_ne_top (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t) :
    scatWeightTail P t ≠ ⊤ := by
  have hI : IntegrableOn (fun τ : ℝ => (1 + τ) ^ 2 * jbr τ ^ (-2 * P.b)) (Set.Ioi t) :=
    scattering_tail_integrable P t
  have hcongr : scatWeightTail P t
      = ∫⁻ τ in Set.Ioi t, ENNReal.ofReal ((1 + τ) ^ 2 * jbr τ ^ (-2 * P.b)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    exact scatWeight_sq_of_nonneg P (le_trans ht (le_of_lt hτ))
  rw [hcongr]
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun τ => ?_) hI.2)
  have h := ENNReal.ofReal_le_ofReal
    (Real.le_norm_self ((1 + τ) ^ 2 * jbr τ ^ (-2 * P.b)))
  rwa [ofReal_norm_eq_enorm] at h

theorem scatWeightTail_mono (P : LDParameters d) {t₀ t : ℝ} (h : t₀ ≤ t) :
    scatWeightTail P t ≤ scatWeightTail P t₀ :=
  lintegral_mono_set (Set.Ioi_subset_Ioi h)

/-! ## The Cauchy–Schwarz step, on the mode-sum envelope -/

/-- **The `L¹_τ` bound on the mode-sum envelope**, with a uniform ceiling `E` on the decay factor
frozen out before Cauchy–Schwarz:

    ∫_t^{t'} Θ_g(τ) dτ ≤ E·C(d,σ,C_W)·(∫_t^∞(1+τ)²⟨τ⟩^{-2b})^{1/2}·(∫_t^∞⟨τ⟩^{2b}‖Aρ̂(τ)‖²)^{1/2} .

This is `field_L1_tail_le`'s Cauchy–Schwarz step run on `streamFieldEnvelope` rather than on
`phaseSupSobolevNorm`: no pointwise field bound is consumed, because the envelope *is* the
right-hand side of `field_le_streamNorm`/`field_le_streamNorm_decay`. The splitting is the same
`(1+τ)⟨τ⟩^{-b}·⟨τ⟩^{b}‖Aρ̂(τ)‖`, and correction C4's weight is what makes the first factor finite.

`scatIncrement_le` uses it at `g = 0`, `E = 1`; `scatIncrement_le_decay` at
`E = e^{−g⟨t⟩^s}`, legitimate by `jbr_le_jbr_of_le_nonneg`. Regime: `t ≥ 0`, any `t'`, any `g`. -/
theorem envelope_L1_tail_le (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t t' g E : ℝ} (ht : 0 ≤ t) (hE0 : 0 ≤ E)
    (hE : ∀ τ : ℝ, t ≤ τ → Real.exp (-(g * jbr τ ^ P.s)) ≤ E) :
    (∫⁻ τ in Set.Ioc t t', ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ))
      ≤ ENNReal.ofReal E * (ENNReal.ofReal (scatFieldConst d P C_W)
          * ((scatWeightTail P t * scatTailE P (fun τ => SD.f τ 0) t) ^ ((1 : ℝ) / 2))) := by
  classical
  have hCnn : (0 : ℝ) ≤ scatFieldConst d P C_W := scatFieldConst_nonneg P SD.hCW
  set C : ℝ := scatFieldConst d P C_W with hCdef
  set G : ℝ → ℝ := fun τ => streamDensityNorm P (SD.f τ 0) τ with hGdef
  set gg : ℝ → ℝ≥0∞ := fun τ => ENNReal.ofReal (jbr τ ^ P.b * G τ) with hggdef
  have hGm : Measurable G := SD.hstreamMeas
  have hwm : AEMeasurable (scatWeight P) (volume.restrict (Set.Ioi t)) := by
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_const.add measurable_id).mul (continuous_jbr_rpow _).measurable
  have hgm : AEMeasurable gg (volume.restrict (Set.Ioi t)) := by
    refine Measurable.aemeasurable ?_
    exact ENNReal.measurable_ofReal.comp ((continuous_jbr_rpow _).measurable.mul hGm)
  set c : ℝ≥0∞ := ENNReal.ofReal C * ENNReal.ofReal E with hcdef
  have hctop : c ≠ ⊤ := by
    rw [hcdef]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- Step 1: enlarge the interval to the tail
  have hstep1 :
      (∫⁻ τ in Set.Ioc t t', ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ))
        ≤ ∫⁻ τ in Set.Ioi t, ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ) :=
    lintegral_mono_set fun τ hτ => hτ.1
  -- Step 2: the envelope, split against the Cauchy–Schwarz weight
  have hptw : ∀ τ ∈ Set.Ioi t,
      ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ) ≤ c * (scatWeight P τ * gg τ) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) ≤ τ := le_trans ht (le_of_lt hτ)
    have hjb : (0 : ℝ) < jbr τ := jbr_pos τ
    have hG0 : (0 : ℝ) ≤ G τ := streamDensityNorm_nonneg P _ _
    have hw0 : (0 : ℝ) ≤ (1 + τ) * jbr τ ^ (-P.b) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hjb.le _)
    have hcancel : (1 + τ) * G τ
        = ((1 + τ) * jbr τ ^ (-P.b)) * (jbr τ ^ P.b * G τ) := by
      rw [mul_assoc, ← mul_assoc (jbr τ ^ (-P.b)), ← Real.rpow_add hjb]
      norm_num
    have hfac : c * (scatWeight P τ * gg τ) = ENNReal.ofReal ((1 + τ) * (C * (E * G τ))) := by
      rw [hcdef, scatWeight, hggdef, ← ENNReal.ofReal_mul hw0,
        mul_assoc, ← ENNReal.ofReal_mul hE0, ← ENNReal.ofReal_mul hCnn]
      congr 1
      rw [← hcancel]
      ring
    rw [hfac, streamFieldEnvelope]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1τ : (0 : ℝ) ≤ 1 + τ := by linarith
    have hmul : Real.exp (-(g * jbr τ ^ P.s)) * G τ ≤ E * G τ :=
      mul_le_mul_of_nonneg_right (hE τ (le_of_lt hτ)) hG0
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul hCnn) h1τ
  have hstep2 :
      (∫⁻ τ in Set.Ioi t, ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ))
        ≤ c * ∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ := by
    have hmono := setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Ioi hptw
    rwa [lintegral_const_mul' _ _ hctop] at hmono
  -- Step 3: Cauchy–Schwarz in `ℝ≥0∞`, no integrability side condition
  have hCS : (∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ) ^ 2
      ≤ (∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2) * ∫⁻ τ in Set.Ioi t, gg τ ^ 2 :=
    CylinderFourier.lintegral_mul_sq_le _ hwm hgm
  have hgsq : (∫⁻ τ in Set.Ioi t, gg τ ^ 2)
      = ∫⁻ τ in Set.Ioi t,
          ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (SD.f τ 0) τ ^ 2) := by
    refine lintegral_congr fun τ => ?_
    have hjb : (0 : ℝ) < jbr τ := jbr_pos τ
    have hG0 : (0 : ℝ) ≤ G τ := streamDensityNorm_nonneg P _ _
    have hg0' : (0 : ℝ) ≤ jbr τ ^ P.b * G τ := mul_nonneg (Real.rpow_nonneg hjb.le _) hG0
    have hsq2 : (jbr τ ^ P.b) ^ 2 = jbr τ ^ (2 * P.b) := by
      rw [← Real.rpow_natCast (jbr τ ^ P.b) 2, ← Real.rpow_mul hjb.le]
      congr 1
      push_cast
      ring
    rw [hggdef, ← ENNReal.ofReal_pow hg0', mul_pow, hsq2]
  have hroot : (∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ)
      ≤ ((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
          * ∫⁻ τ in Set.Ioi t, gg τ ^ 2) ^ ((1 : ℝ) / 2) := by
    have h2 := ENNReal.rpow_le_rpow hCS (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    have hxx : ((∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ) ^ 2) ^ ((1 : ℝ) / 2)
        = ∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ := by
      rw [← ENNReal.rpow_natCast (∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ) 2,
        ← ENNReal.rpow_mul]
      norm_num
    rwa [hxx] at h2
  have hfinal : c * ∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ
      ≤ ENNReal.ofReal E * (ENNReal.ofReal C
          * ((scatWeightTail P t * scatTailE P (fun τ => SD.f τ 0) t) ^ ((1 : ℝ) / 2))) := by
    have hXY : scatWeightTail P t * scatTailE P (fun τ => SD.f τ 0) t
        = (∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2) * ∫⁻ τ in Set.Ioi t, gg τ ^ 2 := by
      rw [scatWeightTail, scatTailE, hgsq]
    rw [hXY, hcdef]
    calc ENNReal.ofReal C * ENNReal.ofReal E * ∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ
        ≤ ENNReal.ofReal C * ENNReal.ofReal E
            * (((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
                * ∫⁻ τ in Set.Ioi t, gg τ ^ 2) ^ ((1 : ℝ) / 2)) := by gcongr
      _ = ENNReal.ofReal E * (ENNReal.ofReal C
            * (((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
                * ∫⁻ τ in Set.Ioi t, gg τ ^ 2) ^ ((1 : ℝ) / 2))) := by ring
  exact le_trans hstep1 (le_trans hstep2 hfinal)

/-! ## Two general facts the increment estimate needs -/

/-- **Tails of a finite lower integral over a half-line vanish.**

If `∫⁻_{(0,∞)} f < ∞` then for every `ε > 0` there is `t₀ ≥ 0` beyond which every tail
`∫⁻_{(t,∞)} f` is `< ε`. Dominated convergence along the integers — `(n,∞)` shrinks to `∅` —
followed by antitonicity of the tail in `t`, which upgrades the sequential statement to the
continuous parameter. -/
theorem exists_setLIntegral_Ioi_lt {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ τ in Set.Ioi (0 : ℝ), f τ) ≠ ⊤) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → (∫⁻ τ in Set.Ioi t, f τ) < ε := by
  classical
  set F : ℕ → ℝ → ℝ≥0∞ := fun n τ => Set.indicator (Set.Ioi (n : ℝ)) f τ with hFdef
  have hval : ∀ n : ℕ, (∫⁻ τ, F n τ ∂(volume.restrict (Set.Ioi (0 : ℝ))))
      = ∫⁻ τ in Set.Ioi (n : ℝ), f τ := by
    intro n
    rw [hFdef, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    congr 1
    rw [Set.Ioi_inter_Ioi, max_eq_left (Nat.cast_nonneg n)]
  have hlim : ∀ᵐ τ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Filter.Tendsto (fun n => F n τ) Filter.atTop (nhds 0) := by
    refine Filter.Eventually.of_forall fun τ => ?_
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop ⌈τ⌉₊] with n hn
    have hτn : τ ≤ (n : ℝ) := le_trans (Nat.le_ceil τ) (by exact_mod_cast hn)
    exact (Set.indicator_of_notMem (by simpa using hτn) f).symm
  have hDCT := tendsto_lintegral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := F) (f := fun _ => (0 : ℝ≥0∞)) f
    (fun n => hf.indicator measurableSet_Ioi)
    (fun n => Filter.Eventually.of_forall fun τ => Set.indicator_le_self _ f τ) hfin hlim
  rw [lintegral_zero] at hDCT
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (∫⁻ τ, F n τ ∂(volume.restrict (Set.Ioi (0 : ℝ)))) < ε := hDCT (Iio_mem_nhds hε)
  obtain ⟨n, hn⟩ := hev.exists
  rw [hval n] at hn
  refine ⟨max 0 (n : ℝ), le_max_left _ _, fun t ht => ?_⟩
  exact lt_of_le_of_lt
    (lintegral_mono_set (Set.Ioi_subset_Ioi (le_trans (le_max_right 0 (n : ℝ)) ht))) hn

/-- A Bochner integral of `toReal` never exceeds the `toReal` of the lower integral, when the
latter is finite — **with no measurability or integrability hypothesis**, because the Bochner
integral of a non-integrable function is the junk value `0`. -/
theorem integral_toReal_le_toReal_setLIntegral {s : Set ℝ} {F : ℝ → ℝ≥0∞}
    (hfin : (∫⁻ τ in s, F τ) ≠ ⊤) :
    (∫ τ in s, (F τ).toReal) ≤ (∫⁻ τ in s, F τ).toReal := by
  by_cases hint : Integrable (fun τ => (F τ).toReal) (volume.restrict s)
  · rw [← ENNReal.ofReal_le_iff_le_toReal hfin,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun τ => ENNReal.toReal_nonneg)]
    refine lintegral_mono fun τ => ?_
    by_cases hτ : F τ = ⊤
    · simp [hτ]
    · rw [ENNReal.ofReal_toReal hτ]
  · rw [integral_undef hint]
    exact ENNReal.toReal_nonneg

/-- **The Bochner integral of the mode-sum envelope, bounded by its lower integral.**

`streamFieldEnvelope` is nonnegative on the forward half-line, so its Bochner integral over
`(t,t']` is the `toReal` of its own `ofReal`-lower integral up to the junk branch, which
`integral_toReal_le_toReal_setLIntegral` absorbs. No integrability hypothesis is needed.
Regime: `t ≥ 0`, any `t'`, any `g`. -/
theorem integral_envelope_le (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t t' g : ℝ} (ht : 0 ≤ t)
    (hfin : (∫⁻ τ in Set.Ioc t t',
      ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ)) ≠ ⊤) :
    (∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (SD.f τ 0) g τ)
      ≤ (∫⁻ τ in Set.Ioc t t',
          ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ)).toReal := by
  have hcongr : (∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (SD.f τ 0) g τ)
      = ∫ τ in Set.Ioc t t',
          (ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ)).toReal := by
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    rw [ENNReal.toReal_ofReal
      (streamFieldEnvelope_nonneg P SD.hCW (SD.f τ 0) g (le_trans ht (le_of_lt hτ.1)))]
  rw [hcongr]
  exact integral_toReal_le_toReal_setLIntegral hfin

/-! ## Items 32–33 — the Cauchy property and the scattering state -/

/-- **The quantitative `X_scat` increment estimate.**

    ‖f(t') − f(t)‖_{X_scat} ≤ C_Duh·C(d,σ,C_W)·(∫_t^∞(1+τ)²⟨τ⟩^{-2b})^{1/2}·(tail)^{1/2}

for `0 ≤ t ≤ t'`. `duhamel_identity_zero` (flag F5) supplies the increment against the mode-sum
envelope at zero decay rate, and `envelope_L1_tail_le` is the Cauchy–Schwarz step on it; the first
tail factor is bounded uniformly in `t` and the second vanishes, which is what `scattering_cauchy`
and `scattering` each use one of.

⚠ The chain no longer runs through `field_L1_tail_le`: since the 2026-09-06 re-contraction of
`ScatteringData.duhamelIncrement` the bundle field already speaks the mode-sum language, so the
pointwise field bound `field_le_streamNorm` is consumed *inside* the envelope rather than here.
The conclusion is unchanged, at the same constant. -/
theorem scatIncrement_le (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
      ≤ CDuh * scatFieldConst d P C_W * Real.sqrt ((scatWeightTail P t).toReal)
          * Real.sqrt (scatTail P (fun τ => SD.f τ 0) t) := by
  set C : ℝ := scatFieldConst d P C_W with hCdef
  have hC0 : 0 ≤ C := scatFieldConst_nonneg P SD.hCW
  set X : ℝ≥0∞ := scatWeightTail P t with hXdef
  set Y : ℝ≥0∞ := scatTailE P (fun τ => SD.f τ 0) t with hYdef
  have hXtop : X ≠ ⊤ := scatWeightTail_ne_top P ht
  have hYtop : Y ≠ ⊤ := scatTailE_ne_top SD ht
  have hprodtop : (X * Y) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hXtop hYtop)
  -- the `ℝ≥0∞` envelope bound on the increment window, at zero decay rate
  have hE : ∀ τ : ℝ, t ≤ τ → Real.exp (-((0 : ℝ) * jbr τ ^ P.s)) ≤ 1 := by
    intro τ _
    simp
  have hL1 : (∫⁻ τ in Set.Ioc t t',
        ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) 0 τ))
      ≤ ENNReal.ofReal (1 : ℝ) * (ENNReal.ofReal C * ((X * Y) ^ ((1 : ℝ) / 2))) :=
    envelope_L1_tail_le SD ht zero_le_one hE
  have hRtop : ENNReal.ofReal (1 : ℝ) * (ENNReal.ofReal C * ((X * Y) ^ ((1 : ℝ) / 2))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hprodtop)
  have hLfin : (∫⁻ τ in Set.Ioc t t',
      ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) 0 τ)) ≠ ⊤ :=
    ne_top_of_le_ne_top hRtop hL1
  -- the Bochner integral of the envelope, bounded by it
  have hBoch : (∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (SD.f τ 0) 0 τ)
      ≤ (ENNReal.ofReal (1 : ℝ) * (ENNReal.ofReal C * ((X * Y) ^ ((1 : ℝ) / 2)))).toReal :=
    le_trans (integral_envelope_le SD ht hLfin) (ENNReal.toReal_mono hRtop hL1)
  -- unwind the right-hand side into real square roots
  have hXr : (0 : ℝ) ≤ X.toReal := ENNReal.toReal_nonneg
  have hYr : (0 : ℝ) ≤ Y.toReal := ENNReal.toReal_nonneg
  have hRHS : (ENNReal.ofReal (1 : ℝ) * (ENNReal.ofReal C * ((X * Y) ^ ((1 : ℝ) / 2)))).toReal
      = C * (Real.sqrt X.toReal * Real.sqrt Y.toReal) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC0, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hXr, one_mul]
  have hduh := SD.duhamel_identity_zero ht htt
  rw [hRHS] at hBoch
  calc xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
      ≤ CDuh * ∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (SD.f τ 0) 0 τ := hduh
    _ ≤ CDuh * (C * (Real.sqrt X.toReal * Real.sqrt Y.toReal)) :=
        mul_le_mul_of_nonneg_left hBoch SD.hCDuh
    _ = CDuh * C * Real.sqrt X.toReal * Real.sqrt Y.toReal := by ring

/-- **`prop:P15-scattering`, the Cauchy clause.**

The `X_scat` increments of `f` vanish uniformly on tails: for every `ε > 0` there is `t₀ ≥ 0`
beyond which every increment is smaller than `ε`. `scatIncrement_le` supplies the quantitative
bound; the Cauchy–Schwarz weight's tail `∫_t^∞(1+τ)²⟨τ⟩^{-2b}` vanishes as `t → ∞` (correction
C4 plus `exists_setLIntegral_Ioi_lt`), while the density tail stays bounded by `(2K_ρε₀)²`. -/
theorem scattering_cauchy (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t t' : ℝ, t₀ ≤ t → t ≤ t' →
      xscatNorm Nscat
          (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α)) < ε := by
  intro ε hε
  set C : ℝ := scatFieldConst d P C_W with hCdef
  have hC0 : 0 ≤ C := scatFieldConst_nonneg P SD.hCW
  have hKR0 : (0 : ℝ) ≤ 2 * KRho * eps0 := by
    have h1 := SD.hKRho; have h2 := SD.heps0; positivity
  set A : ℝ := CDuh * C * (2 * KRho * eps0) with hAdef
  have hA0 : 0 ≤ A := by have := SD.hCDuh; rw [hAdef]; positivity
  set D : ℝ := A + 1 with hDdef
  have hD0 : 0 < D := by rw [hDdef]; linarith
  -- the Cauchy–Schwarz weight's tail is finite at the origin and vanishes
  have hwmeas : Measurable fun τ : ℝ => scatWeight P τ ^ 2 := by
    refine Measurable.pow_const ?_ 2
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_const.add measurable_id).mul (continuous_jbr_rpow _).measurable
  obtain ⟨t₀, ht₀, hsmall⟩ := exists_setLIntegral_Ioi_lt hwmeas
    (scatWeightTail_ne_top P (le_refl (0 : ℝ)))
    (show (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / D) ^ 2) by
      refine ENNReal.ofReal_pos.mpr ?_; positivity)
  refine ⟨t₀, ht₀, fun t t' ht htt => ?_⟩
  have ht0 : 0 ≤ t := le_trans ht₀ ht
  have hXlt : scatWeightTail P t < ENNReal.ofReal ((ε / D) ^ 2) := hsmall t ht
  have hXtop : scatWeightTail P t ≠ ⊤ := scatWeightTail_ne_top P ht0
  have hXr : (scatWeightTail P t).toReal < (ε / D) ^ 2 := by
    have h := (ENNReal.toReal_lt_toReal hXtop ENNReal.ofReal_ne_top).mpr hXlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hsqrtX : Real.sqrt ((scatWeightTail P t).toReal) ≤ ε / D := by
    refine le_trans (Real.sqrt_le_sqrt hXr.le) ?_
    rw [Real.sqrt_sq (by positivity)]
  -- the density tail is bounded
  have hYr : Real.sqrt (scatTail P (fun τ => SD.f τ 0) t) ≤ 2 * KRho * eps0 := by
    have hle := scatTail_le SD ht0
    refine le_trans (Real.sqrt_le_sqrt hle) ?_
    rw [Real.sqrt_sq hKR0]
  have hmain := scatIncrement_le SD ht0 htt
  have hCD0 : (0 : ℝ) ≤ CDuh * C := mul_nonneg SD.hCDuh hC0
  have hstep : CDuh * C * Real.sqrt ((scatWeightTail P t).toReal)
        * Real.sqrt (scatTail P (fun τ => SD.f τ 0) t)
      ≤ A * (ε / D) := by
    have h1 : CDuh * C * Real.sqrt ((scatWeightTail P t).toReal)
          * Real.sqrt (scatTail P (fun τ => SD.f τ 0) t)
        ≤ CDuh * C * Real.sqrt ((scatWeightTail P t).toReal) * (2 * KRho * eps0) := by
      refine mul_le_mul_of_nonneg_left hYr ?_
      exact mul_nonneg hCD0 (Real.sqrt_nonneg _)
    have h2 : CDuh * C * Real.sqrt ((scatWeightTail P t).toReal) * (2 * KRho * eps0)
        ≤ A * (ε / D) := by
      rw [hAdef]
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrtX hCD0) hKR0
      nlinarith [Real.sqrt_nonneg ((scatWeightTail P t).toReal)]
    linarith
  have hlast : A * (ε / D) < ε := by
    rw [hDdef]
    rw [mul_div_assoc'] at *
    have hA1 : A * ε < (A + 1) * ε := by nlinarith
    rw [div_lt_iff₀ (by linarith : (0:ℝ) < A + 1)]
    linarith
  linarith [hmain, hstep, hlast]

/-! ### The `L²` reading of `X_scat`

`sobolevWeight 0` is the constant weight `1`, so each summand of `xscatNorm` is exactly an
`L²(coeffMeasure d d)` norm. That is what makes the scattering state exist: `X_scat` is only a
**seminorm** on bare coefficient fields, and a Cauchy family of those converges in no sense — but
the `Lp` quotient it factors through is complete, and a representative of the limit is a bare
coefficient field again. -/

theorem sobolevWeight_zero_eq_one : (sobolevWeight (0 : ℝ) : MixedWeight d d) = 1 := by
  funext k η
  simp [sobolevWeight]

theorem sobolevNormQ_congr_ae {q : ℝ} {a b : CoeffIndex d d → ℂ}
    (h : a =ᵐ[coeffMeasure d d] b) : sobolevNormQ q a = sobolevNormQ q b := by
  rw [sobolevNormQ, sobolevNormQ, weightedCoeffSq_congr_ae _ h]

theorem weightedCoeffSq_zero_eq_eLpNorm_sq {c : CoeffIndex d d → ℂ}
    (hc : AEStronglyMeasurable c (coeffMeasure d d)) :
    weightedCoeffSq (sobolevWeight (0 : ℝ)) c = eLpNorm c 2 (coeffMeasure d d) ^ 2 := by
  have hW : ∀ k, Measurable ((sobolevWeight (0 : ℝ) : MixedWeight d d) k) :=
    measurable_sobolevWeight 0
  have hWnn : ∀ k η, (0 : ℝ) ≤ (sobolevWeight (0 : ℝ) : MixedWeight d d) k η :=
    fun k η => (sobolevWeight_pos 0 k η).le
  have hfun : (fun p : CoeffIndex d d =>
      (((sobolevWeight (0 : ℝ) : MixedWeight d d) p.1 p.2 : ℝ) : ℂ) * c p) = c := by
    funext p
    simp [sobolevWeight]
  rw [weightedCoeffSq_eq_eLpNorm_sq hW hWnn hc, hfun]

theorem sobolevNormQ_zero_eq_eLpNorm {c : CoeffIndex d d → ℂ}
    (hc : AEStronglyMeasurable c (coeffMeasure d d)) :
    sobolevNormQ 0 c = (eLpNorm c 2 (coeffMeasure d d)).toReal := by
  rw [sobolevNormQ, weightedCoeffSq_zero_eq_eLpNorm_sq hc, ENNReal.toReal_pow,
    Real.sqrt_sq ENNReal.toReal_nonneg]

theorem memLp_two_of_scatteringData
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) (t : ℝ) (α : Fin d → ℕ) :
    MemLp (mixedCoeffUncurry (SD.f t α)) 2 (coeffMeasure d d) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  refine lt_top_iff_ne_top.mpr fun hcon => SD.hfin t α ?_
  rw [weightedCoeffSq_zero_eq_eLpNorm_sq (SD.hmeas t α), hcon]
  simp

/-- **`prop:P15-scattering`, `eq:P15-scattering-concl`.**

There is a scattering state `f_∞` with `‖f(t) − f_∞‖_{X_scat} → 0`, at the explicit rate given by
the density tail.

**Finding M4.** The displayed prefactor of `eq:P15-scattering-concl` is `C_scat·K_ρK_E·ε₀²`, but
the proof produces `C·K_E·ε₀·(tail)^{1/2}`: the factor `K_ρε₀` appears in the statement and is
never generated. The constant is therefore existentially bound here, depending on the fixed data,
`K_E` and `ε₀`; the qualitative conclusion is unaffected.

**How `f_∞` is built.** `X_scat` is a seminorm on bare coefficient fields, so a Cauchy family of
those has no limit as it stands. Each summand of `xscatNorm` is an `L²(coeffMeasure d d)` norm
(`sobolevNormQ_zero_eq_eLpNorm`), so the family factors through `Lp ℂ 2 (coeffMeasure d d)`, which
is complete; `f_∞ α` is a coeFn representative of the `Lp` limit. The continuous parameter is
handled directly — `ℝ` is a `SemilatticeSup`, so `Metric.cauchySeq_iff` applies to `t ↦ u t α`
verbatim and no passage through a sequence is needed. The quantitative clause is
`scatIncrement_le` at fixed `t`, with `t' → ∞`.

## The two `Lp` clauses (added by R6)

**Edit of a landed statement, 2026-09-04, R6.** The last two conjuncts — `MemLp (finf α) 2` and
the convergence read in `ℝ≥0∞` as `eLpNorm (f(t,α) − f_∞ α) → 0` — were added by the weighted
scattering packet. Both are free inside this proof (`finf α` *is* a `coeFn` of an `Lp` element,
and `hL` *is* convergence in `Lp`), but neither is recoverable from the original conclusion,
because `sobolevNormQ` is a `toReal` and so a real bound on it carries no finiteness: the junk
value `0` is exactly what `ScatteringData.hfin` exists to exclude, and `f_∞` has no such field.
`WeightedScattering/Inherit.lean` needs the `ℝ≥0∞` form to reach `TendstoInMeasure` and hence an
a.e.-convergent subsequence, which is what carries the uniform Gevrey bound to the limit.

No consumer was broken: `Limit.scattering`'s only uses in the tree are the re-export
`Book.MainResults.main_scattering` (an `alias`, which inherits the strengthening) and the
`#print axioms` line of `Meta/AxiomsAudit/Limit.lean`. The public result is strictly stronger. -/
theorem scattering (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh) :
    ∃ (Cscat : ℝ) (finf : (Fin d → ℕ) → CoeffIndex d d → ℂ), 0 ≤ Cscat ∧
      (∀ t : ℝ, 0 ≤ t →
        xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
          ≤ Cscat * Real.sqrt (scatTail P (fun τ => SD.f τ 0) t))
      ∧ Filter.Tendsto
          (fun t => xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α))
          Filter.atTop (nhds 0)
      ∧ (∀ α : Fin d → ℕ, MemLp (finf α) 2 (coeffMeasure d d))
      ∧ (∀ α ∈ multiIndexLeDeg d Nscat,
          Filter.Tendsto
            (fun t => eLpNorm (mixedCoeffUncurry (SD.f t α) - finf α) 2 (coeffMeasure d d))
            Filter.atTop (nhds 0)) := by
  classical
  have hmem : ∀ (t : ℝ) (α : Fin d → ℕ),
      MemLp (mixedCoeffUncurry (SD.f t α)) 2 (coeffMeasure d d) := memLp_two_of_scatteringData SD
  set u : ℝ → (Fin d → ℕ) → Lp ℂ 2 (coeffMeasure d d) :=
    fun t α => (hmem t α).toLp _ with hudef
  have hcoe : ∀ (t : ℝ) (α : Fin d → ℕ),
      ⇑(u t α) =ᵐ[coeffMeasure d d] mixedCoeffUncurry (SD.f t α) := by
    intro t α
    rw [hudef]
    exact (hmem t α).coeFn_toLp
  -- the `L²` reading of a single `X_scat` summand
  have hnormsub : ∀ (t : ℝ) (α : Fin d → ℕ) (g : Lp ℂ 2 (coeffMeasure d d)),
      sobolevNormQ 0 (mixedCoeffUncurry (SD.f t α) - ⇑g) = ‖u t α - g‖ := by
    intro t α g
    have haem : AEStronglyMeasurable (mixedCoeffUncurry (SD.f t α) - ⇑g) (coeffMeasure d d) :=
      (SD.hmeas t α).sub (Lp.aestronglyMeasurable g)
    have hae : mixedCoeffUncurry (SD.f t α) - ⇑g =ᵐ[coeffMeasure d d] ⇑(u t α - g) := by
      filter_upwards [Lp.coeFn_sub (u t α) g, hcoe t α] with p h1 h2
      simp only [Pi.sub_apply] at *
      rw [h1, h2]
    rw [sobolevNormQ_zero_eq_eLpNorm haem, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae hae)
  -- the increments, read in `Lp`
  have hincr : ∀ t t' : ℝ,
      xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
        = ∑ α ∈ multiIndexLeDeg d Nscat, ‖u t' α - u t α‖ := by
    intro t t'
    refine Finset.sum_congr rfl fun α _ => ?_
    have hae : mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α)
        =ᵐ[coeffMeasure d d] mixedCoeffUncurry (SD.f t' α) - ⇑(u t α) := by
      filter_upwards [hcoe t α] with p h2
      simp only [Pi.sub_apply] at *
      rw [h2]
    rw [sobolevNormQ_congr_ae hae, hnormsub t' α (u t α)]
  -- each coordinate is Cauchy along `atTop`, hence convergent
  have hcauchy : ∀ α ∈ multiIndexLeDeg d Nscat, CauchySeq fun t : ℝ => u t α := by
    intro α hα
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨t₀, ht₀, hlt⟩ := scattering_cauchy SD ε hε
    refine ⟨t₀, fun m hm n hn => ?_⟩
    have key : ∀ s s' : ℝ, t₀ ≤ s → s ≤ s' → ‖u s' α - u s α‖ < ε := by
      intro s s' hs hss
      have hsum := hlt s s' hs hss
      rw [hincr s s'] at hsum
      have hle : ‖u s' α - u s α‖
          ≤ ∑ β ∈ multiIndexLeDeg d Nscat, ‖u s' β - u s β‖ :=
        Finset.single_le_sum (f := fun β => ‖u s' β - u s β‖)
          (fun β _ => norm_nonneg _) hα
      exact lt_of_le_of_lt hle hsum
    rcases le_total n m with h | h
    · rw [dist_eq_norm]
      exact key n m hn h
    · rw [dist_eq_norm, ← norm_neg, neg_sub]
      exact key m n hm h
  choose! L hL using fun α (hα : α ∈ multiIndexLeDeg d Nscat) =>
    cauchySeq_tendsto_of_complete (hcauchy α hα)
  refine ⟨CDuh * scatFieldConst d P C_W * Real.sqrt ((scatWeightTail P 0).toReal),
    fun α => ⇑(L α), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ CDuh * scatFieldConst d P C_W :=
      mul_nonneg SD.hCDuh (scatFieldConst_nonneg P SD.hCW)
    positivity
  -- the quantitative clause: `t' → ∞` in `scatIncrement_le`
  · intro t ht
    have hrepr : xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - ⇑(L α))
        = ∑ α ∈ multiIndexLeDeg d Nscat, ‖u t α - L α‖ :=
      Finset.sum_congr rfl fun α _ => hnormsub t α (L α)
    have htend : Filter.Tendsto
        (fun t' : ℝ => ∑ α ∈ multiIndexLeDeg d Nscat, ‖u t' α - u t α‖) Filter.atTop
        (nhds (∑ α ∈ multiIndexLeDeg d Nscat, ‖L α - u t α‖)) := by
      refine tendsto_finsetSum _ fun α hα => ?_
      exact ((hL α hα).sub tendsto_const_nhds).norm
    have hbound : ∀ᶠ t' : ℝ in Filter.atTop,
        (∑ α ∈ multiIndexLeDeg d Nscat, ‖u t' α - u t α‖)
          ≤ CDuh * scatFieldConst d P C_W * Real.sqrt ((scatWeightTail P 0).toReal)
              * Real.sqrt (scatTail P (fun τ => SD.f τ 0) t) := by
      filter_upwards [Filter.eventually_ge_atTop t] with t' htt
      rw [← hincr t t']
      refine le_trans (scatIncrement_le SD ht htt) ?_
      have hmono : Real.sqrt ((scatWeightTail P t).toReal)
          ≤ Real.sqrt ((scatWeightTail P 0).toReal) := by
        refine Real.sqrt_le_sqrt (ENNReal.toReal_mono (scatWeightTail_ne_top P (le_refl (0:ℝ))) ?_)
        exact scatWeightTail_mono P ht
      have h0 : (0 : ℝ) ≤ CDuh * scatFieldConst d P C_W :=
        mul_nonneg SD.hCDuh (scatFieldConst_nonneg P SD.hCW)
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmono h0) (Real.sqrt_nonneg (scatTail P (fun τ => SD.f τ 0) t))
      linarith
    have hfin := le_of_tendsto htend hbound
    rw [hrepr]
    refine le_trans (le_of_eq ?_) hfin
    exact Finset.sum_congr rfl fun α _ => by rw [← norm_neg, neg_sub]
  -- the convergence clause
  · have hrepr : ∀ t : ℝ, xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - ⇑(L α))
        = ∑ α ∈ multiIndexLeDeg d Nscat, ‖u t α - L α‖ :=
      fun t => Finset.sum_congr rfl fun α _ => hnormsub t α (L α)
    have htend : Filter.Tendsto
        (fun t : ℝ => ∑ α ∈ multiIndexLeDeg d Nscat, ‖u t α - L α‖) Filter.atTop (nhds 0) := by
      have := tendsto_finsetSum (multiIndexLeDeg d Nscat)
        (f := fun α t => ‖u t α - L α‖) (a := fun _ => (0 : ℝ))
        (fun α hα => by
          have h := (hL α hα).sub (tendsto_const_nhds (x := L α))
          simpa using h.norm)
      simpa using this
    exact Filter.Tendsto.congr (fun t => (hrepr t).symm) htend
  -- R6 clause 1: the limit is an `Lp` element, so it has finite `L²` norm
  · exact fun α => Lp.memLp (L α)
  -- R6 clause 2: the same convergence, read in `ℝ≥0∞`
  · intro α hα
    have hmemsub : ∀ t : ℝ,
        MemLp (mixedCoeffUncurry (SD.f t α) - ⇑(L α)) 2 (coeffMeasure d d) :=
      fun t => (hmem t α).sub (Lp.memLp (L α))
    have hne : ∀ t : ℝ,
        eLpNorm (mixedCoeffUncurry (SD.f t α) - ⇑(L α)) 2 (coeffMeasure d d) ≠ ⊤ :=
      fun t => (hmemsub t).eLpNorm_ne_top
    have hreal : ∀ t : ℝ,
        (eLpNorm (mixedCoeffUncurry (SD.f t α) - ⇑(L α)) 2 (coeffMeasure d d)).toReal
          = ‖u t α - L α‖ := by
      intro t
      rw [← sobolevNormQ_zero_eq_eLpNorm (hmemsub t).aestronglyMeasurable]
      exact hnormsub t α (L α)
    have htend : Filter.Tendsto (fun t : ℝ => ‖u t α - L α‖) Filter.atTop (nhds 0) := by
      have h := (hL α hα).sub (tendsto_const_nhds (x := L α))
      simpa using h.norm
    exact (ENNReal.tendsto_toReal_iff hne ENNReal.zero_ne_top).mp
      (by simpa using Filter.Tendsto.congr (fun t => (hreal t).symm) htend)

end Limit

end LandauDamping
