import Coelestis.SoftMatter.WormLikeChain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Probability.HasLawExists

/-!
# Tests for PS-10 · Worm-like chain (Kratky–Porod)

1. **The hypotheses can hold together** (the statements are not vacuous): the exponential
   correlation `exp(−|s − s'|/P)` itself satisfies the hypothesis of
   `meanSq_of_tangentCorrelation` for every `P`, `L`; so does a function that agrees with it only on
   the square `[0, L]²` (here: `0` outside); and `P = L = 1` satisfy `P > 0`, `L ≥ 0`.
2. **Known answers**:
   * `P = L = 1`: `⟨R²⟩ = 2 − 2(1 − e⁻¹) = 2/e`, and numerically `0.7357 < 2/e < 0.7358`
     (`e⁻¹ ≈ 0.367879`); this lies between the coil value `2PL = 2` and the rod value `L² = 1`
     as it must (`⟨R²⟩ ≤ L²`);
   * `P = 1, L = 2`: `⟨R²⟩ = 4 − 2(1 − e⁻²) = 2 + 2e⁻²`;
   * the double integral of a correlation that agrees with `exp(−|s − s'|)` only on `[0, 1]²`
     is again `2/e`.
-/

namespace Coelestis.SoftMatter.WormLikeChainTest

open Real Coelestis.SoftMatter

/-- Non-vacuity: the exponential tangent correlation satisfies the hypothesis of
`meanSq_of_tangentCorrelation`. -/
private theorem tangentCorrelation_witness (P L : ℝ) :
    ∃ corr : ℝ → ℝ → ℝ, ∀ s ∈ Set.Icc 0 L, ∀ s' ∈ Set.Icc 0 L,
      corr s s' = exp (-|s - s'| / P) :=
  ⟨fun s s' => exp (-|s - s'| / P), fun _ _ _ _ => rfl⟩

/-- Known answer: `⟨R²⟩ = 2/e` for `P = L = 1`. -/
private theorem wlcMeanSq_one_one : wlcMeanSq 1 1 = 2 * exp (-1) := by
  rw [wlcMeanSq_eq one_pos zero_le_one]
  simp only [div_one, one_pow, mul_one]
  ring

/-- Known answer, numerically: `0.7357 < ⟨R²⟩ < 0.7358` for `P = L = 1`. -/
private theorem wlcMeanSq_one_one_numeric : 0.7357 < wlcMeanSq 1 1 ∧ wlcMeanSq 1 1 < 0.7358 := by
  rw [wlcMeanSq_one_one]
  constructor <;> linarith [exp_neg_one_gt_d9, exp_neg_one_lt_d9]

/-- Known answer: `⟨R²⟩ = 2 + 2e⁻²` for `P = 1`, `L = 2`. -/
private theorem wlcMeanSq_one_two : wlcMeanSq 1 2 = 2 + 2 * exp (-2) := by
  rw [wlcMeanSq_eq one_pos zero_le_two]
  simp only [div_one, one_pow, mul_one]
  ring

/-- The correlation only matters on `[0, L]²`: a correlation equal to `exp(−|s − s'|)` there and
`0` elsewhere has the same double integral `2/e` over `[0, 1]²`. -/
private theorem truncatedCorrelation_example :
    ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1,
      (if s ∈ Set.Icc (0 : ℝ) 1 ∧ s' ∈ Set.Icc (0 : ℝ) 1 then exp (-|s - s'| / 1) else 0) =
      2 * exp (-1) := by
  rw [meanSq_of_tangentCorrelation one_pos zero_le_one
    (fun s s' => if s ∈ Set.Icc (0 : ℝ) 1 ∧ s' ∈ Set.Icc (0 : ℝ) 1 then exp (-|s - s'| / 1) else 0)
    (fun s hs s' hs' => if_pos ⟨hs, hs'⟩)]
  simp only [div_one, one_pow, mul_one]
  ring

/-- The bounds `0 ≤ ⟨R²⟩ ≤ L²` at `P = L = 1`, from the general theorems. -/
example : 0 ≤ wlcMeanSq 1 1 ∧ wlcMeanSq 1 1 ≤ 1 ^ 2 :=
  ⟨wlcMeanSq_nonneg one_pos zero_le_one, wlcMeanSq_le_sq one_pos zero_le_one⟩

/-- The limit theorems apply (their hypotheses hold) at `L = 1` and `P = 1`. -/
example : Filter.Tendsto (fun P => wlcMeanSq P 1 / 1 ^ 2) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun L => wlcMeanSq 1 L / (2 * 1 * L)) Filter.atTop (nhds 1) :=
  ⟨wlcMeanSq_rod_limit one_pos, wlcMeanSq_coil_limit one_pos⟩

end Coelestis.SoftMatter.WormLikeChainTest

/-! ### PS-10.7–PS-10.9 · Continuum limit of the freely rotating chain -/

namespace Coelestis.SoftMatter.WormLikeChainLimitTest

open Real Filter Topology MeasureTheory Coelestis.SoftMatter
open scoped RealInnerProductSpace

local notation "ℓ²" => lp (fun _ : ℕ => ℝ) 2

/-- A deterministic unit-bond chain in `ℓ²(ℕ)` with `⟨rᵢ · rⱼ⟩ = c^|i−j|` (the Gram vectors of
the AR(1) correlation): `r₀ = e₀`, `r_{k+1} = c rₖ + √(1 − c²) e_{k+1}`. -/
private noncomputable def arBond (c : ℝ) : ℕ → ℓ²
  | 0 => lp.single 2 0 1
  | k + 1 => c • arBond c k + Real.sqrt (1 - c ^ 2) • lp.single 2 (k + 1) 1

private lemma arBond_apply_of_lt (c : ℝ) : ∀ k m : ℕ, k < m → (arBond c k : ℕ → ℝ) m = 0
  | 0, m, h => by simp [arBond, Nat.pos_iff_ne_zero.1 h]
  | k + 1, m, h => by
    have := arBond_apply_of_lt c k m (by omega)
    simp only [arBond, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      this, lp.coeFn_single, Pi.single_apply, ite_eq_right (show m ≠ k + 1 by omega)]
    ring

private lemma arBond_inner_single (c : ℝ) {k m : ℕ} (h : k < m) :
    ⟪arBond c k, lp.single 2 m (1 : ℝ)⟫ = 0 := by
  rw [lp.inner_single_right]; simp [arBond_apply_of_lt c k m h]

private lemma arBond_inner_self {c : ℝ} (hc : c ^ 2 ≤ 1) : ∀ k, ⟪arBond c k, arBond c k⟫ = 1
  | 0 => by simp [arBond]
  | k + 1 => by
    have ih := arBond_inner_self hc k
    have h0 := arBond_inner_single c (Nat.lt_succ_self k)
    have h0' : ⟪lp.single 2 (k + 1) (1 : ℝ), arBond c k⟫ = 0 := by
      rw [real_inner_comm]; exact h0
    have hs : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
    have hee : ⟪(lp.single 2 (k + 1) (1 : ℝ) : ℓ²), (lp.single 2 (k + 1) (1 : ℝ) : ℓ²)⟫ = 1 := by
      rw [lp.inner_single_left]; simp
    simp only [arBond, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, ih, h0, h0', hee]
    nlinarith [hs]

private lemma arBond_inner_shift {c : ℝ} (hc : c ^ 2 ≤ 1) (k : ℕ) :
    ∀ m, ⟪arBond c (k + m), arBond c k⟫ = c ^ m
  | 0 => by simpa using arBond_inner_self hc k
  | m + 1 => by
    have ih := arBond_inner_shift hc k m
    have h0 : ⟪lp.single 2 (k + m + 1) (1 : ℝ), arBond c k⟫ = 0 := by
      rw [real_inner_comm]; exact arBond_inner_single c (by omega)
    rw [show k + (m + 1) = (k + m) + 1 by ring]
    simp only [arBond, inner_add_left, real_inner_smul_left, ih, h0, mul_zero, add_zero]
    ring

private lemma arBond_inner {c : ℝ} (hc : c ^ 2 ≤ 1) (i j : ℕ) :
    ⟪arBond c i, arBond c j⟫ = c ^ Int.natAbs ((i : ℤ) - j) := by
  rcases le_total j i with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [arBond_inner_shift hc]; congr 1; omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [real_inner_comm, arBond_inner_shift hc]; congr 1; omega

/-- The test family: `b_n = 1/(n+1)`, `c_n = 1 − b_n`, so `b_n/(1 − c_n) = 1 = P`. -/
private noncomputable def bSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma bSeq_pos (n : ℕ) : 0 < bSeq n := by unfold bSeq; positivity

private lemma bSeq_tendsto : Tendsto bSeq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma ratio_tendsto : Tendsto (fun n => bSeq n / (1 - (1 - bSeq n))) atTop (𝓝 1) :=
  tendsto_const_nhds.congr fun n => by rw [sub_sub_cancel, div_self (bSeq_pos n).ne']

private lemma cSeq_sq_le (n : ℕ) : (1 - bSeq n) ^ 2 ≤ 1 := by
  have h0 := bSeq_pos n
  have h1 : bSeq n ≤ 1 := by
    unfold bSeq; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  nlinarith

/-- Test 1 (non-vacuity of PS-10.9): chains of `⌊L/b_n⌋` bonds `b_n · arBond` (point mass `μ`)
satisfy the freely rotating correlation law for every `n`. -/
private theorem arChain_law (L : ℝ) (n : ℕ) :
    (∀ i j : Fin ⌊L / bSeq n⌋₊, Integrable
      (fun _ : Unit => ⟪bSeq n • arBond (1 - bSeq n) i, bSeq n • arBond (1 - bSeq n) j⟫)
      (Measure.dirac ())) ∧
    ∀ i j : Fin ⌊L / bSeq n⌋₊,
      ∫ _ : Unit, ⟪bSeq n • arBond (1 - bSeq n) i, bSeq n • arBond (1 - bSeq n) j⟫
        ∂(Measure.dirac ()) =
        bSeq n ^ 2 * (1 - bSeq n) ^ Int.natAbs ((i : ℤ) - j) := by
  refine ⟨fun _ _ => Integrable.of_finite, fun i j => ?_⟩
  rw [integral_dirac, real_inner_smul_left, real_inner_smul_right,
    arBond_inner (cSeq_sq_le n)]
  ring

/-- Test 1 and known answer: the continuum-limit theorem applies to this family with `P = 1`,
`L = 1`, and the limit is the Kratky–Porod value `2/e`. -/
example : Tendsto (fun n => ∫ _ : Unit,
      ‖∑ i : Fin ⌊1 / bSeq n⌋₊, bSeq n • arBond (1 - bSeq n) i‖ ^ 2 ∂(Measure.dirac ()))
    atTop (𝓝 (2 * exp (-1))) := by
  have h := freelyRotating_meanSq_continuum_limit (μ := Measure.dirac ()) one_pos zero_le_one
    bSeq (fun n => 1 - bSeq n) (Eventually.of_forall bSeq_pos) bSeq_tendsto ratio_tendsto
    (fun n i _ => bSeq n • arBond (1 - bSeq n) i)
    (Eventually.of_forall fun n => arChain_law 1 n)
  rw [wlcMeanSq_eq one_pos zero_le_one] at h
  convert h using 2
  simp only [div_one, one_pow, mul_one]
  ring

/-- Known answer for PS-10.7: with `c = 1 − b`, `P = 1`, `(1 − b)^⌊1/b⌋ → e⁻¹`. -/
example : Tendsto (fun n => (1 - bSeq n) ^ ⌊1 / bSeq n⌋₊) atTop (𝓝 (exp (-1))) := by
  have h := freelyRotating_tangentCorrelation_limit one_pos zero_le_one bSeq
    (fun n => 1 - bSeq n) (Eventually.of_forall bSeq_pos) bSeq_tendsto ratio_tendsto
  simpa using h

/-- Known answer for PS-10.8 at `P = L = 1`: the exact freely rotating values converge to
`2/e`. -/
example : Tendsto (fun n => (⌊1 / bSeq n⌋₊ : ℝ) * bSeq n ^ 2 * (1 + (1 - bSeq n)) /
      (1 - (1 - bSeq n)) - 2 * bSeq n ^ 2 * (1 - bSeq n) * (1 - (1 - bSeq n) ^ ⌊1 / bSeq n⌋₊) /
      (1 - (1 - bSeq n)) ^ 2) atTop (𝓝 (2 * exp (-1))) := by
  have h := freelyRotating_meanSq_formula_limit one_pos zero_le_one bSeq (fun n => 1 - bSeq n)
    (Eventually.of_forall bSeq_pos) bSeq_tendsto ratio_tendsto
  rw [wlcMeanSq_eq one_pos zero_le_one] at h
  convert h using 2
  simp only [div_one, one_pow, mul_one]
  ring

end Coelestis.SoftMatter.WormLikeChainLimitTest

/-! ### PS-10.10 · Worm-like chain from the freely rotating chain model -/

namespace Coelestis.SoftMatter.WormLikeChainModelTest

open MeasureTheory ProbabilityTheory Filter Topology Real Coelestis.SoftMatter
open scoped RealInnerProductSpace

local notation "ℓ²" => lp (fun _ : ℕ => ℝ) 2

/-- Unit vectors of `ℓ²(ℕ)`. -/
private noncomputable def e (k : ℕ) : ℓ² := lp.single 2 k 1

private lemma norm_e (k : ℕ) : ‖e k‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]; simp

private lemma inner_e {a c : ℕ} (h : a ≠ c) : ⟪e a, e c⟫ = 0 := by
  rw [e, e, lp.inner_single_left]; simp [Ne.symm h]

/-- A concrete freely rotating chain in `ℓ²(ℕ)`: bond `i` uses the fresh directions
`e (2i+1)`, `e (2i+2)` as its torsion frame. -/
private noncomputable def chain {Ω : Type*} (φ : ℕ → Ω → ℝ) (b θ : ℝ) : ℕ → Ω → ℓ²
  | 0 => fun _ => b • e 0
  | i + 1 => fun ω => Real.cos θ • chain φ b θ i ω + (b * Real.sin θ) •
      (Real.cos (φ (i + 1) ω) • e (2 * i + 1) + Real.sin (φ (i + 1) ω) • e (2 * i + 2))

private lemma chain_apply_of_lt {Ω : Type*} (φ : ℕ → Ω → ℝ) (b θ : ℝ) (ω : Ω) :
    ∀ i m, 2 * i < m → (chain φ b θ i ω : ℕ → ℝ) m = 0
  | 0, m, h => by
    simp [chain, e, show m ≠ 0 by omega]
  | i + 1, m, h => by
    have ih := chain_apply_of_lt φ b θ ω i m (by omega)
    simp only [chain, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      e, lp.coeFn_single, Pi.single_apply, ih, show m ≠ 2 * i + 1 by omega,
      show m ≠ 2 * i + 2 by omega, ite_false]
    ring

private lemma inner_chain_e {Ω : Type*} (φ : ℕ → Ω → ℝ) (b θ : ℝ) (ω : Ω) {i m : ℕ}
    (h : 2 * i < m) : ⟪chain φ b θ i ω, e m⟫ = 0 := by
  rw [e, lp.inner_single_right]; simp [chain_apply_of_lt φ b θ ω i m h]

private lemma chain_succ {Ω : Type*} (φ : ℕ → Ω → ℝ) (b θ : ℝ) (i : ℕ) :
    chain φ b θ (i + 1) = fun ω => Real.cos θ • chain φ b θ i ω + (b * Real.sin θ) •
      (Real.cos (φ (i + 1) ω) • e (2 * i + 1) + Real.sin (φ (i + 1) ω) • e (2 * i + 2)) := rfl

/-- The natural filtration of the torsion angles. -/
private noncomputable def natF {Ω : Type*} (φ : ℕ → Ω → ℝ) (i : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Set.Iic i, MeasurableSpace.comap (φ j) inferInstance

private lemma chain_isModel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (φ i))
    (hlaw : ∀ i, pdf.IsUniform (φ i) (Set.Ico 0 (2 * Real.pi)) μ) (hind : iIndepFun φ μ)
    {b : ℝ} (hb : 0 ≤ b) (θ : ℝ) :
    IsFreelyRotatingChain μ (natF φ) (chain φ b θ) (fun i _ => e (2 * i + 1))
      (fun i _ => e (2 * i + 2)) φ b θ := by
  have hφF : ∀ i, Measurable[natF φ i] (φ i) := fun i =>
    measurable_iff_comap_le.2 (le_iSup₂ (f := fun j (_ : j ∈ Set.Iic i) =>
      MeasurableSpace.comap (φ j) inferInstance) i (Set.mem_Iic.2 le_rfl))
  have hmono : Monotone (natF φ) := fun i j hij =>
    biSup_mono fun k hk => Set.mem_Iic.2 (le_trans (Set.mem_Iic.1 hk) hij)
  have hsm : ∀ i, StronglyMeasurable[natF φ i] (chain φ b θ i) := by
    intro i
    induction i with
    | zero => exact stronglyMeasurable_const
    | succ i ih =>
      have hc : Measurable[natF φ (i + 1)] (fun ω => Real.cos (φ (i + 1) ω)) :=
        Real.measurable_cos.comp (hφF (i + 1))
      have hs : Measurable[natF φ (i + 1)] (fun ω => Real.sin (φ (i + 1) ω)) :=
        Real.measurable_sin.comp (hφF (i + 1))
      rw [chain_succ]
      have hle : natF φ i ≤ natF φ (i + 1) := hmono (Nat.le_succ i)
      have h0 : StronglyMeasurable[natF φ (i + 1)] (chain φ b θ i) :=
        StronglyMeasurable.mono ih hle
      have h1 : StronglyMeasurable[natF φ (i + 1)] (fun ω => Real.cos θ • chain φ b θ i ω) :=
        (continuous_const_smul _).comp_stronglyMeasurable h0
      have h2 : StronglyMeasurable[natF φ (i + 1)]
          (fun ω => Real.cos (φ (i + 1) ω) • e (2 * i + 1)) :=
        hc.stronglyMeasurable.smul_const _
      have h3 : StronglyMeasurable[natF φ (i + 1)]
          (fun ω => Real.sin (φ (i + 1) ω) • e (2 * i + 2)) :=
        hs.stronglyMeasurable.smul_const _
      have h4 : StronglyMeasurable[natF φ (i + 1)] (fun ω => (b * Real.sin θ) •
          (Real.cos (φ (i + 1) ω) • e (2 * i + 1) + Real.sin (φ (i + 1) ω) • e (2 * i + 2))) :=
        (continuous_const_smul _).comp_stronglyMeasurable (h2.add h3)
      exact h1.add h4
  refine ⟨fun i => iSup₂_le fun j _ => (hmeas j).comap_le, hmono,
    fun i => ⟨hsm i, stronglyMeasurable_const, stronglyMeasurable_const⟩,
    fun ω => by rw [chain, norm_smul, norm_e, Real.norm_eq_abs, abs_of_nonneg hb, mul_one],
    fun i ω => ⟨norm_e _, norm_e _, inner_e (by omega), inner_chain_e φ b θ ω (by omega),
      inner_chain_e φ b θ ω (by omega)⟩, fun i ω => rfl, fun i => ⟨hlaw (i + 1), ?_⟩⟩
  have h := indep_iSup_of_disjoint (m := fun j => MeasurableSpace.comap (φ j) inferInstance)
    (fun j => (hmeas j).comap_le) ((iIndepFun_iff_iIndep _ _ _).1 hind)
    (S := {i + 1}) (T := Set.Iic i)
    (Set.disjoint_singleton_left.2 (by simp))
  simp only [iSup_singleton] at h
  exact h

private instance uniformAngle_prob :
    IsProbabilityMeasure ((volume : Measure ℝ)[|Set.Ico 0 (2 * Real.pi)]) :=
  cond_isProbabilityMeasure_of_finite (by simp [Real.pi_pos]) measure_Ico_lt_top.ne

/-- `b_n = 1/(n+1)` and bond angle `θ_n = arccos(1 − b_n)`, so `b_n/(1 − cos θ_n) = 1`. -/
private noncomputable def bSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma bSeq_pos (n : ℕ) : 0 < bSeq n := by unfold bSeq; positivity

private lemma bSeq_le_one (n : ℕ) : bSeq n ≤ 1 := by
  unfold bSeq; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private lemma cos_arccos_seq (n : ℕ) : Real.cos (Real.arccos (1 - bSeq n)) = 1 - bSeq n :=
  Real.cos_arccos (by linarith [bSeq_le_one n]) (by linarith [bSeq_pos n])

/-- Test (non-vacuity and known answer for PS-10.10): on one probability space carrying i.i.d.
uniform torsion angles, the chain models with `b_n = 1/(n+1)` and `cos θ_n = 1 − b_n` satisfy every
hypothesis with `P = 1`, and for `L = 1` their `⟨R²⟩` tends to the Kratky–Porod value `2/e`. -/
example : ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ _ : IsProbabilityMeasure μ,
    ∃ r : ℕ → ℕ → Ω → ℓ²,
      (∀ n, ∃ F : ℕ → MeasurableSpace Ω, ∃ u v : ℕ → Ω → ℓ², ∃ φ : ℕ → Ω → ℝ,
        IsFreelyRotatingChain μ F (r n) u v φ (bSeq n) (Real.arccos (1 - bSeq n))) ∧
      Tendsto (fun n => ∫ ω, ‖∑ i ∈ Finset.range ⌊1 / bSeq n⌋₊, r n i ω‖ ^ 2 ∂μ) atTop
        (𝓝 (2 * exp (-1))) := by
  obtain ⟨Ω, mΩ, μ, φ, hmeas, hlaw, hind, hprob⟩ :=
    exists_iid ℕ ((volume : Measure ℝ)[|Set.Ico 0 (2 * Real.pi)])
  have hmodel : ∀ n, IsFreelyRotatingChain μ (natF φ) (chain φ (bSeq n) (Real.arccos (1 - bSeq n)))
      (fun i _ => e (2 * i + 1)) (fun i _ => e (2 * i + 2)) φ (bSeq n)
      (Real.arccos (1 - bSeq n)) := fun n =>
    chain_isModel hmeas (fun i => hlaw i) hind (bSeq_pos n).le _
  refine ⟨Ω, mΩ, μ, hprob, fun n => chain φ (bSeq n) (Real.arccos (1 - bSeq n)),
    fun n => ⟨_, _, _, _, hmodel n⟩, ?_⟩
  have hratio : Tendsto (fun n => bSeq n / (1 - Real.cos (Real.arccos (1 - bSeq n)))) atTop
      (𝓝 1) :=
    tendsto_const_nhds.congr fun n => by
      rw [cos_arccos_seq, sub_sub_cancel, div_self (bSeq_pos n).ne']
  have h := wormLikeChain_of_freelyRotatingModel (μ := μ) one_pos zero_le_one bSeq
    (fun n => Real.arccos (1 - bSeq n)) (Eventually.of_forall bSeq_pos)
    tendsto_one_div_add_atTop_nhds_zero_nat hratio (fun _ => natF φ)
    (fun n => chain φ (bSeq n) (Real.arccos (1 - bSeq n))) (fun _ i _ => e (2 * i + 1))
    (fun _ i _ => e (2 * i + 2)) (fun _ => φ) (Eventually.of_forall hmodel)
  rw [wlcMeanSq_eq one_pos zero_le_one] at h
  convert h using 2
  simp only [div_one, one_pow, mul_one]
  ring

end Coelestis.SoftMatter.WormLikeChainModelTest
