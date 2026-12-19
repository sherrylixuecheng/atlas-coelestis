import LandauDamping.Physical.Analysis
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.VelocityMoments

/-!
# Joint integrability of the velocity moments of a physical `H^K_L` function

`LandauDamping/Physical/Analysis.lean` defines the analysis map `physCoeff` as a pair of nested
Bochner integrals, so every statement there holds at the junk value `0` and asserts nothing about
convergence.  This module supplies the convergence, once, in the form every later item of the
R10 physical-uniqueness packet spends:

    `MemPhysHkEll K L u` and `|β| ≤ L` with `d < 2(L − |β|)`  ⟹  `v^β u ∈ L¹(Q_d × ℝ^d)` ,

together with its fibrewise (a.e. in `x`) consequence and an `L¹` bound whose constant is bound
**before** the function (`AGENTS.md`: constants uniform-by-type).

## The one estimate, and why the slack hypothesis is what it is

Everything is a single Cauchy–Schwarz against the velocity bracket `⟨v⟩ = √(1 + ‖v‖²)`
(`CylinderFourier.velocityBracket`, reused from `AnalysisBase` — this module deliberately does
**not** introduce a second copy):

    ∫ ‖v^β u‖ = ∫ ⟨v⟩^{−s} · (⟨v⟩^{L}‖u‖)  ≤  ‖⟨v⟩^{−s}‖_{L²} · ‖⟨v⟩^{L} u‖_{L²} ,  s := L − |β| .

The right factor is finite because `⟨v⟩^{2L}` is dominated by a **finite** combination of the
class's own moments (`velocityBracket_pow_two_mul_le`: no multinomial expansion is needed — the
`d + 1` moments `v^0` and `v_j^{L}` suffice).  The left factor is finite exactly when
`2s > d = dim ℝ^d`, which is the hypothesis `hslack : d < 2 * (L − |β|)`; the position factor
contributes nothing because `CylinderFourier.Internal.TorusBox.boxMeasure` is a **finite**
measure of total mass `(2π)^d`.

## Regime

Every dimension `d`, every pair of orders `K L : ℕ`, every multi-index `β` with `|β| ≤ L` and
`d < 2(L − |β|)`; on the box `Q_d = (0, 2π]^d` times the full velocity space `ℝ^d`.  Nothing here
mentions the Vlasov equation, a field, or a time variable.

## Fidelity

Helpers throughout; no source `label:`.  These are the integrability half of blueprint Layer B
(`_formalization/r10_physical_uniqueness.blueprint.md`, item 19.12).

## Main declarations

* `norm_velMonomial_le_velocityBracket_pow` — `‖v^β‖ ≤ ⟨v⟩^{|β|}`.
* `velocityBracket_pow_two_mul_le` — `⟨v⟩^{2L}` against the `d + 1` coordinate moments.
* `memLp_velocityBracket_pow_mul_of_mem` — `⟨v⟩^{L}‖u‖ ∈ L²`.
* `memLp_velocityBracket_neg_pow` — `⟨v⟩^{−s} ∈ L²` for `2s > d`.
* `integrable_physMoment_of_memPhysHkEll` — **the joint integrability** (item 19.12).
* `ae_integrable_velMonomial_mul_of_memPhysHkEll` — its fibrewise form.
* `exists_bound_integral_physMoment` — the `L¹` bound, constant bound before the function.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The velocity bracket dominates every monomial -/

/-- `v ↦ v^γ` is continuous: a finite product of powers of the (continuous) coordinates. -/
theorem continuous_velMonomial (γ : Fin d → ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) => CylinderFourier.velMonomial γ v) := by
  unfold CylinderFourier.velMonomial
  refine continuous_finsetProd _ fun j _ => ?_
  have hproj : Continuous fun v : EuclideanSpace ℝ (Fin d) => (v j : ℝ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact (Complex.continuous_ofReal.comp hproj).pow (γ j)

/-- `‖v^β‖ = ∏_j |v_j|^{β_j} ≤ ∏_j ⟨v⟩^{β_j} = ⟨v⟩^{|β|}`.

Regime: every `d`, `β`, `v`.  Unconditional. -/
theorem norm_velMonomial_le_velocityBracket_pow (β : Fin d → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖CylinderFourier.velMonomial β v‖ ≤ velocityBracket v ^ (∑ i, β i) := by
  classical
  have h1 : ‖CylinderFourier.velMonomial β v‖ = ∏ j, |v j| ^ β j := by
    unfold CylinderFourier.velMonomial
    rw [norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_velocityBracket v j) _

/-- The elementary power-mean step behind `velocityBracket_pow_two_mul_le`: for nonnegative
`c`, `(1 + ∑_j c_j)^L ≤ (1 + d)^L (1 + ∑_j c_j^L)`.

The `d + 1` on the right is the cardinality of the family `{1} ∪ {c_j}`; the bound is crude and
deliberately so — no later item depends on its value.

Distinct from `FieldTrace.one_add_sum_pow_le_sum_monomials`, which bounds the same left-hand side
by the **full multi-index** sum `∑_{|α| ≤ L} ∏_j c_j^{α_j}`.  Neither implies the other on the
nose: this one has the smaller right-hand side (only the `d + 1` summands `α = 0` and
`α = L·e_j`), which is exactly what keeps `exists_bound_integral_physMoment`'s constant a
`d + 1`-term sum rather than a `card (multiIndexLeDeg d L)`-term one. -/
theorem one_add_sum_pow_le_one_add_sum_pow (L : ℕ) (c : Fin d → ℝ) (hc : ∀ j, 0 ≤ c j) :
    (1 + ∑ j, c j) ^ L ≤ (1 + d : ℝ) ^ L * (1 + ∑ j, c j ^ L) := by
  classical
  have hsum0 : (0 : ℝ) ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => hc j
  have hsumL0 : (0 : ℝ) ≤ ∑ j, c j ^ L := Finset.sum_nonneg fun j _ => pow_nonneg (hc j) L
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp
  · haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty
    set M : ℝ := Finset.univ.sup' hne c with hM
    set r : ℝ := max 1 M with hr
    have hr1 : (1 : ℝ) ≤ r := le_max_left _ _
    have hr0 : (0 : ℝ) ≤ r := le_trans zero_le_one hr1
    have hcr : ∀ j, c j ≤ r := fun j =>
      (Finset.le_sup' c (Finset.mem_univ j)).trans (le_max_right _ _)
    have hsum : 1 + ∑ j, c j ≤ (1 + d : ℝ) * r := by
      have hle : ∑ j, c j ≤ (d : ℝ) * r := by
        calc ∑ j, c j ≤ ∑ _j : Fin d, r := Finset.sum_le_sum fun j _ => hcr j
          _ = (d : ℝ) * r := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [hr1, hle]
    have hrL : r ^ L ≤ 1 + ∑ j, c j ^ L := by
      rcases le_or_gt M 1 with hM1 | hM1
      · have hre : r = 1 := max_eq_left hM1
        rw [hre, one_pow]
        linarith
      · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' hne c
        have hMj : M = c j₀ := hj₀
        have hre : r = c j₀ := by
          rw [hr, hMj]
          exact max_eq_right (le_of_lt (hMj ▸ hM1))
        rw [hre]
        have hsingle : c j₀ ^ L ≤ ∑ j, c j ^ L :=
          Finset.single_le_sum (f := fun j : Fin d => c j ^ L)
            (fun j _ => pow_nonneg (hc j) L) (Finset.mem_univ j₀)
        linarith
    calc (1 + ∑ j, c j) ^ L ≤ ((1 + d : ℝ) * r) ^ L :=
          pow_le_pow_left₀ (by linarith) hsum L
      _ = (1 + d : ℝ) ^ L * r ^ L := by rw [mul_pow]
      _ ≤ (1 + d : ℝ) ^ L * (1 + ∑ j, c j ^ L) := by
          have hbase : (0 : ℝ) ≤ (1 + d : ℝ) ^ L := by positivity
          exact mul_le_mul_of_nonneg_left hrL hbase

/-- **The domination that avoids a multinomial expansion.**  `⟨v⟩^{2L}` is bounded by a fixed
multiple of `1 + ∑_j v_j^{2L}`, i.e. by the squared norms of the `d + 1` velocity monomials
`v^0` and `v_j^{L}` — every one of which is a moment of order `≤ L`, hence controlled by
`MemPhysHkEll K L`.

Regime: every `d`, `L`, `v`.  Unconditional. -/
theorem velocityBracket_pow_two_mul_le (L : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    velocityBracket v ^ (2 * L) ≤ (1 + d : ℝ) ^ L * (1 + ∑ j, v j ^ (2 * L)) := by
  have hsq : velocityBracket v ^ 2 = 1 + ∑ j, v j ^ 2 := by
    rw [velocityBracket_sq, EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hpow : velocityBracket v ^ (2 * L) = (1 + ∑ j, v j ^ 2) ^ L := by
    rw [pow_mul, hsq]
  rw [hpow]
  have hstep := one_add_sum_pow_le_one_add_sum_pow L (fun j => v j ^ 2) fun j => sq_nonneg _
  refine hstep.trans_eq ?_
  congr 2
  exact Finset.sum_congr rfl fun j _ => (pow_mul (v j) 2 L).symm

/-! ## The combinatorial constant -/

/-- The constant of the moment domination `velocityBracket_pow_mul_norm_le`, namely
`√((1 + d)^L)` — the square root of the constant of `velocityBracket_pow_two_mul_le`.
Depends on `d` and `L` only. -/
def physMomentDomConst (d L : ℕ) : ℝ := Real.sqrt ((1 + d : ℝ) ^ L)

theorem physMomentDomConst_pos (d L : ℕ) : 0 < physMomentDomConst d L := by
  rw [physMomentDomConst]
  refine Real.sqrt_pos.mpr ?_
  positivity

theorem physMomentDomConst_nonneg (d L : ℕ) : 0 ≤ physMomentDomConst d L :=
  (physMomentDomConst_pos d L).le

theorem physMomentDomConst_sq (d L : ℕ) :
    physMomentDomConst d L ^ 2 = (1 + d : ℝ) ^ L := by
  rw [physMomentDomConst, Real.sq_sqrt (by positivity)]

/-! ## The `d + 1` dominating moments -/

/-- The pure coordinate moment `L · e_j` has total degree `L`. -/
theorem sum_pi_single_nat_eq (j : Fin d) (L : ℕ) : (∑ i, (Pi.single j L : Fin d → ℕ) i) = L := by
  classical
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- `v^{L e_j} = v_j^L`. -/
theorem velMonomial_pi_single (j : Fin d) (L : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    CylinderFourier.velMonomial (Pi.single j L) v = ((v j : ℝ) : ℂ) ^ L := by
  classical
  unfold CylinderFourier.velMonomial
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)
    (fun i _ hij => by rw [Pi.single_eq_of_ne hij, pow_zero]), Pi.single_eq_same]

/-- **The pointwise moment domination.**  The weighted function `⟨v⟩^{L}‖u‖` is bounded by a
fixed multiple of the sum of the `d + 1` moment norms `‖v^0 u‖` and `‖v_j^{L} u‖`.

Regime: every `d`, `L`, `u`, `p`.  Unconditional (no class membership is used). -/
theorem velocityBracket_pow_mul_norm_le (L : ℕ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (p : X d × EuclideanSpace ℝ (Fin d)) :
    velocityBracket p.2 ^ L * ‖u p.1 p.2‖
      ≤ physMomentDomConst d L
          * (‖physMoment (0 : Fin d → ℕ) u p‖
              + ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖) := by
  classical
  have ha0 : (0 : ℝ) ≤ ‖u p.1 p.2‖ := norm_nonneg _
  have hB0 : (0 : ℝ) ≤ velocityBracket p.2 := (velocityBracket_pos p.2).le
  have hC0 : (0 : ℝ) ≤ physMomentDomConst d L := physMomentDomConst_nonneg d L
  have h0 : ‖physMoment (0 : Fin d → ℕ) u p‖ = ‖u p.1 p.2‖ := by
    rw [physMoment_zero]
  have hj : ∀ j : Fin d,
      ‖physMoment (Pi.single j L) u p‖ = |p.2 j| ^ L * ‖u p.1 p.2‖ := by
    intro j
    rw [physMoment_apply, norm_mul, velMonomial_pi_single, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
  have hx0 : ∀ j : Fin d, (0 : ℝ) ≤ |p.2 j| ^ L := fun j => pow_nonneg (abs_nonneg _) L
  set T : ℝ := ∑ j : Fin d, |p.2 j| ^ L with hT
  have hT0 : (0 : ℝ) ≤ T := Finset.sum_nonneg fun j _ => hx0 j
  -- `∑ x_j² ≤ T²` for the nonnegative family `x_j = |v_j|^L`
  have hsqsum : ∑ j : Fin d, (|p.2 j| ^ L) ^ 2 ≤ T ^ 2 := by
    have hle : ∀ j : Fin d, |p.2 j| ^ L ≤ T := fun j =>
      Finset.single_le_sum (f := fun i : Fin d => |p.2 i| ^ L) (fun i _ => hx0 i)
        (Finset.mem_univ j)
    calc ∑ j : Fin d, (|p.2 j| ^ L) ^ 2
        = ∑ j : Fin d, |p.2 j| ^ L * |p.2 j| ^ L := by
          exact Finset.sum_congr rfl fun j _ => pow_two _
      _ ≤ ∑ j : Fin d, |p.2 j| ^ L * T :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (hx0 j)
      _ = T * T := by rw [← Finset.sum_mul]
      _ = T ^ 2 := (pow_two T).symm
  have hxj : ∀ j : Fin d, (|p.2 j| ^ L) ^ 2 = p.2 j ^ (2 * L) := by
    intro j
    rw [← pow_mul, mul_comm L 2, pow_mul, sq_abs, ← pow_mul]
  -- the scalar bound `⟨v⟩^L ≤ C (1 + T)`
  have hkey : velocityBracket p.2 ^ L ≤ physMomentDomConst d L * (1 + T) := by
    have hlhs : (0 : ℝ) ≤ velocityBracket p.2 ^ L := pow_nonneg hB0 L
    have hrhs : (0 : ℝ) ≤ physMomentDomConst d L * (1 + T) :=
      mul_nonneg hC0 (by linarith)
    have hsq1 : (velocityBracket p.2 ^ L) ^ 2
        ≤ (physMomentDomConst d L * (1 + T)) ^ 2 := by
      have h1 : (velocityBracket p.2 ^ L) ^ 2 = velocityBracket p.2 ^ (2 * L) := by
        rw [← pow_mul, mul_comm]
      have h2 : velocityBracket p.2 ^ (2 * L)
          ≤ (1 + d : ℝ) ^ L * (1 + ∑ j, p.2 j ^ (2 * L)) :=
        velocityBracket_pow_two_mul_le L p.2
      have h3 : (∑ j : Fin d, p.2 j ^ (2 * L)) ≤ T ^ 2 := by
        refine le_trans (le_of_eq ?_) hsqsum
        exact (Finset.sum_congr rfl fun j _ => (hxj j).symm)
      have h4 : (physMomentDomConst d L * (1 + T)) ^ 2
          = (1 + d : ℝ) ^ L * (1 + T) ^ 2 := by
        rw [mul_pow, physMomentDomConst_sq]
      rw [h1, h4]
      refine h2.trans ?_
      have hd0 : (0 : ℝ) ≤ (1 + d : ℝ) ^ L := by positivity
      refine mul_le_mul_of_nonneg_left ?_ hd0
      nlinarith [hT0, h3]
    have hsqrt := Real.sqrt_le_sqrt hsq1
    rwa [Real.sqrt_sq hlhs, Real.sqrt_sq hrhs] at hsqrt
  have hrewrite : (∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖) = T * ‖u p.1 p.2‖ := by
    rw [hT, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hj j
  rw [h0, hrewrite]
  calc velocityBracket p.2 ^ L * ‖u p.1 p.2‖
      ≤ physMomentDomConst d L * (1 + T) * ‖u p.1 p.2‖ :=
        mul_le_mul_of_nonneg_right hkey ha0
    _ = physMomentDomConst d L * (‖u p.1 p.2‖ + T * ‖u p.1 p.2‖) := by ring

/-! ## The two `L²` facts -/

/-- Each moment of order `≤ L` of a class member is itself in `L²` — the `j = 0` case of
`MemPhysHkEll.memLp`, with `iteratedFDeriv ℝ 0` peeled off. -/
theorem memLp_physMoment {K L : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysHkEll K L u) {γ : Fin d → ℕ} (hγ : (∑ i, γ i) ≤ L) :
    MemLp (physMoment γ u) 2 (physProdMeasure d) := by
  have hmem := hu.memLp (mem_multiIndexLeDeg.mpr hγ) (Nat.zero_le K)
  have hcont : Continuous (physMoment γ u) := by
    have hu' : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) :=
      hu.contDiff.continuous
    exact ((continuous_velMonomial γ).comp continuous_snd).mul hu'
  refine hmem.of_le hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  exact le_of_eq (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := physMoment γ u) (x := p)).symm

/-- **The weighted function is in `L²`.**  `⟨v⟩^{L}‖u‖ ∈ L²(Q_d × ℝ^d)` for every member of
`H^K_L`, by the `d + 1`-term domination `velocityBracket_pow_mul_norm_le`.

Regime: every `d`, `K`, `L`, every `u ∈ H^K_L`. -/
theorem memLp_velocityBracket_pow_mul_of_mem {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 (physProdMeasure d) := by
  classical
  have h0 : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖physMoment (0 : Fin d → ℕ) u p‖) 2 (physProdMeasure d) :=
    (memLp_physMoment hu (γ := (0 : Fin d → ℕ)) (by simp)).norm
  have hjs : ∀ j : Fin d, MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖physMoment (Pi.single j L) u p‖) 2 (physProdMeasure d) := fun j =>
    (memLp_physMoment hu (γ := (Pi.single j L : Fin d → ℕ))
      (le_of_eq (sum_pi_single_nat_eq j L))).norm
  have hsum : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖) 2 (physProdMeasure d) :=
    memLp_finsetSum _ fun j _ => hjs j
  have hdom : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      physMomentDomConst d L * (‖physMoment (0 : Fin d → ℕ) u p‖
        + ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖)) 2 (physProdMeasure d) :=
    (h0.add hsum).const_mul _
  have hmeas : AEStronglyMeasurable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) (physProdMeasure d) := by
    have hu' : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) :=
      hu.contDiff.continuous
    exact ((((continuous_velocityBracket.comp continuous_snd).pow L)).mul
      hu'.norm).aestronglyMeasurable
  refine hdom.of_le hmeas (Filter.Eventually.of_forall fun p => ?_)
  have hlhs0 : (0 : ℝ) ≤ velocityBracket p.2 ^ L * ‖u p.1 p.2‖ :=
    mul_nonneg (pow_nonneg (velocityBracket_pos p.2).le L) (norm_nonneg _)
  have hrhs0 : (0 : ℝ) ≤ physMomentDomConst d L * (‖physMoment (0 : Fin d → ℕ) u p‖
      + ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖) :=
    mul_nonneg (physMomentDomConst_nonneg d L)
      (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs0, abs_of_nonneg hrhs0]
  exact velocityBracket_pow_mul_norm_le L u p

/-- **The negative power is in `L²`.**  `⟨v⟩^{−s} ∈ L²(Q_d × ℝ^d)` exactly under `2s > d`: the
position factor is a finite measure, so the whole content is Mathlib's
`integrable_one_add_norm` at the exponent `2s > d = dim ℝ^d`.

Regime: every `d`, every `s` with `d < 2s`. -/
theorem memLp_velocityBracket_neg_pow (d : ℕ) {s : ℕ} (hs : d < 2 * s) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) => (velocityBracket p.2 ^ s : ℝ)⁻¹)
      2 (physProdMeasure d) := by
  have hcontv : Continuous
      (fun v : EuclideanSpace ℝ (Fin d) => (velocityBracket v ^ s : ℝ)⁻¹) :=
    (continuous_velocityBracket.pow s).inv₀ fun v =>
      (pow_pos (velocityBracket_pos v) s).ne'
  have hmeas : AEStronglyMeasurable
      (fun p : X d × EuclideanSpace ℝ (Fin d) => (velocityBracket p.2 ^ s : ℝ)⁻¹)
      (physProdMeasure d) := (hcontv.comp continuous_snd).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hsqeq : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      ((velocityBracket p.2 ^ s : ℝ)⁻¹) ^ 2 = ((1 + ‖p.2‖ ^ 2) ^ s)⁻¹ := by
    intro p
    rw [inv_pow, ← pow_mul, mul_comm s 2, pow_mul, velocityBracket_sq]
  simp_rw [hsqeq]
  rw [physProdMeasure_def]
  -- the velocity-space integrability, from Mathlib's Japanese-bracket estimate
  have hrank : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℕ) : ℝ) < ((2 * s : ℕ) : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hs
  have hbase : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) => (1 + ‖v‖) ^ (-((2 * s : ℕ) : ℝ))) volume :=
    integrable_one_add_norm hrank
  have hcont2 : Continuous
      (fun v : EuclideanSpace ℝ (Fin d) => ((1 + ‖v‖ ^ 2) ^ s)⁻¹) := by
    refine (((continuous_const.add (continuous_norm.pow 2))).pow s).inv₀ fun v => ?_
    have : (0 : ℝ) < (1 + ‖v‖ ^ 2) ^ s := by positivity
    exact this.ne'
  have hvel : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) => ((1 + ‖v‖ ^ 2) ^ s)⁻¹) volume := by
    refine Integrable.mono (hbase.const_mul ((2 : ℝ) ^ s)) hcont2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have hn0 : (0 : ℝ) ≤ ‖v‖ := norm_nonneg v
    have hB : (0 : ℝ) < (1 + ‖v‖ ^ 2) ^ s := by positivity
    have hrpow : (1 + ‖v‖) ^ (-((2 * s : ℕ) : ℝ)) = ((1 + ‖v‖) ^ (2 * s))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hcmp : (1 + ‖v‖) ^ (2 * s) ≤ (2 : ℝ) ^ s * (1 + ‖v‖ ^ 2) ^ s := by
      have hstep : ((1 + ‖v‖) ^ 2) ^ s ≤ (2 * (1 + ‖v‖ ^ 2)) ^ s := by
        refine pow_le_pow_left₀ (by positivity) ?_ s
        nlinarith [sq_nonneg (1 - ‖v‖)]
      calc (1 + ‖v‖) ^ (2 * s) = ((1 + ‖v‖) ^ 2) ^ s := by rw [pow_mul]
        _ ≤ (2 * (1 + ‖v‖ ^ 2)) ^ s := hstep
        _ = (2 : ℝ) ^ s * (1 + ‖v‖ ^ 2) ^ s := by rw [mul_pow]
    have hA : (0 : ℝ) < (1 + ‖v‖) ^ (2 * s) := by positivity
    have key : ((1 + ‖v‖ ^ 2) ^ s)⁻¹ ≤ (2 : ℝ) ^ s * ((1 + ‖v‖) ^ (2 * s))⁻¹ := by
      rw [← sub_nonneg]
      have hid : (2 : ℝ) ^ s * ((1 + ‖v‖) ^ (2 * s))⁻¹ - ((1 + ‖v‖ ^ 2) ^ s)⁻¹
          = ((2 : ℝ) ^ s * (1 + ‖v‖ ^ 2) ^ s - (1 + ‖v‖) ^ (2 * s))
            * (((1 + ‖v‖ ^ 2) ^ s)⁻¹ * ((1 + ‖v‖) ^ (2 * s))⁻¹) := by
        field_simp
      rw [hid]
      exact mul_nonneg (by linarith) (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_of_lt (inv_pos.mpr hB)),
      hrpow, abs_of_nonneg (by positivity : (0:ℝ) ≤ (2 : ℝ) ^ s * ((1 + ‖v‖) ^ (2 * s))⁻¹)]
    exact key
  exact hvel.comp_snd _

/-! ## The joint integrability -/

/-- **Blueprint item 19.12.  The joint integrability every later item spends.**

For `u ∈ H^K_L` and a multi-index `β` with `|β| ≤ L` leaving slack `d < 2(L − |β|)`, the moment
`v^β u` is integrable on `Q_d × ℝ^d`.  Cauchy–Schwarz between
`memLp_velocityBracket_neg_pow` at `s = L − |β|` and `memLp_velocityBracket_pow_mul_of_mem`.

Regime: every `d`, `K`, `L`, `β` with `|β| ≤ L` and `d < 2(L − |β|)`. -/
theorem integrable_physMoment_of_memPhysHkEll {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} {β : Fin d → ℕ}
    (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i))
    (hu : MemPhysHkEll K L u) :
    Integrable (physMoment β u) (physProdMeasure d) := by
  classical
  have hw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹) 2 (physProdMeasure d) :=
    memLp_velocityBracket_neg_pow d hslack
  have hG : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 (physProdMeasure d) :=
    memLp_velocityBracket_pow_mul_of_mem hu
  have hmul : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹
        * ((velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖)) 1 (physProdMeasure d) :=
    hw.fun_mul hG
  have hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹
        * ((velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖)) (physProdMeasure d) :=
    memLp_one_iff_integrable.mp hmul
  have hcont : Continuous (physMoment β u) := by
    have hu' : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) :=
      hu.contDiff.continuous
    exact ((continuous_velMonomial β).comp continuous_snd).mul hu'
  refine hint.mono hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have hB0 : (0 : ℝ) < velocityBracket p.2 := velocityBracket_pos p.2
  have hsplit : (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹ * velocityBracket p.2 ^ L
      = velocityBracket p.2 ^ (∑ i, β i) := by
    have hpow : velocityBracket p.2 ^ L
        = velocityBracket p.2 ^ (L - ∑ i, β i) * velocityBracket p.2 ^ (∑ i, β i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_pos hB0 _).ne', one_mul]
  have hrhs0 : (0 : ℝ) ≤ (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹
      * ((velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) := by
    have := (pow_pos hB0 (L - ∑ i, β i)).le
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hrhs0, ← mul_assoc, hsplit, physMoment_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_velMonomial_le_velocityBracket_pow β p.2) (norm_nonneg _)

/-- **The fibrewise form**, which is how the analysis map consumes item 19.12: for a.e. position
`x` in the box, the velocity integrand `v ↦ v^β u(x, v)` is Lebesgue integrable, so
`Limit.velocityAnalysis` at that `x` is not the junk value.

Regime: as `integrable_physMoment_of_memPhysHkEll`. -/
theorem ae_integrable_velMonomial_mul_of_memPhysHkEll {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} {β : Fin d → ℕ}
    (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i))
    (hu : MemPhysHkEll K L u) :
    ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β v * u x v) volume := by
  have h := integrable_physMoment_of_memPhysHkEll hβ hslack hu
  rw [physProdMeasure_def] at h
  exact h.prod_right_ae

/-! ## The `L¹` bound, constant bound before the function -/

/-- The `L²` norm of the weighted function `⟨v⟩^{L}‖u‖`, against the class norm.  The constant
`physMomentDomConst d L * (d + 1)` depends on `d` and `L` only.

Regime: every `d`, `K`, `L`, every `u ∈ H^K_L`. -/
theorem toReal_eLpNorm_velocityBracket_pow_mul_le {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u) :
    (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 (physProdMeasure d)).toReal
      ≤ physMomentDomConst d L * ((d : ℝ) + 1) * physHkEllNorm K L u := by
  classical
  set μ : Measure (X d × EuclideanSpace ℝ (Fin d)) := physProdMeasure d with hμ
  -- the `d + 1` moments and their `L²` norms
  have hm0 : MemLp (physMoment (0 : Fin d → ℕ) u) 2 μ :=
    memLp_physMoment hu (γ := (0 : Fin d → ℕ)) (by simp)
  have hmj : ∀ j : Fin d, MemLp (physMoment (Pi.single j L) u) 2 μ := fun j =>
    memLp_physMoment hu (γ := (Pi.single j L : Fin d → ℕ)) (le_of_eq (sum_pi_single_nat_eq j L))
  -- each `L²` norm is at most the class norm
  have hbound : ∀ γ : Fin d → ℕ, (∑ i, γ i) ≤ L →
      (eLpNorm (physMoment γ u) 2 μ).toReal ≤ physHkEllNorm K L u := by
    intro γ hγ
    have hcongr : eLpNorm (physMoment γ u) 2 μ
        = eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ 0 (physMoment γ u) p) 2 μ :=
      eLpNorm_congr_norm_ae (memLp_physMoment hu hγ).aestronglyMeasurable
        (hu.memLp (mem_multiIndexLeDeg.mpr hγ) (Nat.zero_le K)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p =>
        (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := physMoment γ u) (x := p)).symm)
    rw [hcongr]
    exact eLpNorm_le_physHkEllNorm hu (mem_multiIndexLeDeg.mpr hγ) (Nat.zero_le K)
  -- the pointwise domination, at the level of `eLpNorm`
  have hstep : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 μ
      ≤ ENNReal.ofReal (physMomentDomConst d L)
          * (eLpNorm (physMoment (0 : Fin d → ℕ) u) 2 μ
              + ∑ j : Fin d, eLpNorm (physMoment (Pi.single j L) u) 2 μ) := by
    have hmono : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 μ
        ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            physMomentDomConst d L * (‖physMoment (0 : Fin d → ℕ) u p‖
              + ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖)) 2 μ := by
      refine eLpNorm_mono (memLp_velocityBracket_pow_mul_of_mem hu).aestronglyMeasurable
        fun p => ?_
      have hlhs0 : (0 : ℝ) ≤ velocityBracket p.2 ^ L * ‖u p.1 p.2‖ :=
        mul_nonneg (pow_nonneg (velocityBracket_pos p.2).le L) (norm_nonneg _)
      have hrhs0 : (0 : ℝ) ≤ physMomentDomConst d L * (‖physMoment (0 : Fin d → ℕ) u p‖
          + ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖) :=
        mul_nonneg (physMomentDomConst_nonneg d L) (by positivity)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs0, abs_of_nonneg hrhs0]
      exact velocityBracket_pow_mul_norm_le L u p
    refine hmono.trans ?_
    have hsmul : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        physMomentDomConst d L * (‖physMoment (0 : Fin d → ℕ) u p‖
          + ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖))
        = physMomentDomConst d L • (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            ‖physMoment (0 : Fin d → ℕ) u p‖
              + ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖) := rfl
    rw [hsmul, eLpNorm_const_smul,
      Real.enorm_eq_ofReal (physMomentDomConst_nonneg d L)]
    refine mul_le_mul' le_rfl ?_
    have htri : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖physMoment (0 : Fin d → ℕ) u p‖
          + ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖) 2 μ
        ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            ‖physMoment (0 : Fin d → ℕ) u p‖) 2 μ
          + eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖) 2 μ :=
      eLpNorm_add_le one_le_two
    refine htri.trans ?_
    have hsum : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖) 2 μ
        ≤ ∑ j : Fin d, eLpNorm (physMoment (Pi.single j L) u) 2 μ := by
      have heq : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ∑ j : Fin d, ‖physMoment (Pi.single j L) u p‖)
          = ∑ j : Fin d, (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              ‖physMoment (Pi.single j L) u p‖) := by
        funext p
        simp
      rw [heq]
      have := eLpNorm_sum_le (μ := μ) (p := 2)
        (f := fun (j : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) =>
          ‖physMoment (Pi.single j L) u p‖)
        (s := (Finset.univ : Finset (Fin d))) one_le_two
      have hnorm (j : Fin d) := eLpNorm_norm (p := 2) (physMoment (Pi.single j L) u)
        (hmj j).aestronglyMeasurable
      simpa only [hnorm] using this
    rw [eLpNorm_norm _ hm0.aestronglyMeasurable]
    exact add_le_add le_rfl hsum
  -- take `toReal`
  have hfin0 : eLpNorm (physMoment (0 : Fin d → ℕ) u) 2 μ ≠ ⊤ := hm0.eLpNorm_ne_top
  have hfinj : ∀ j : Fin d, eLpNorm (physMoment (Pi.single j L) u) 2 μ ≠ ⊤ := fun j =>
    (hmj j).eLpNorm_ne_top
  have hsumfin : (∑ j : Fin d, eLpNorm (physMoment (Pi.single j L) u) 2 μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => hfinj j
  have hrhsfin : ENNReal.ofReal (physMomentDomConst d L)
      * (eLpNorm (physMoment (0 : Fin d → ℕ) u) 2 μ
          + ∑ j : Fin d, eLpNorm (physMoment (Pi.single j L) u) 2 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hfin0, hsumfin⟩)
  have htoReal := ENNReal.toReal_mono hrhsfin hstep
  refine htoReal.trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (physMomentDomConst_nonneg d L),
    ENNReal.toReal_add hfin0 hsumfin, ENNReal.toReal_sum fun j _ => hfinj j]
  have hn0 : (eLpNorm (physMoment (0 : Fin d → ℕ) u) 2 μ).toReal ≤ physHkEllNorm K L u :=
    hbound _ (by simp)
  have hnj : ∀ j : Fin d,
      (eLpNorm (physMoment (Pi.single j L) u) 2 μ).toReal ≤ physHkEllNorm K L u := fun j =>
    hbound _ (le_of_eq (sum_pi_single_nat_eq j L))
  have hsumle : (∑ j : Fin d, (eLpNorm (physMoment (Pi.single j L) u) 2 μ).toReal)
      ≤ (d : ℝ) * physHkEllNorm K L u := by
    calc (∑ j : Fin d, (eLpNorm (physMoment (Pi.single j L) u) 2 μ).toReal)
        ≤ ∑ _j : Fin d, physHkEllNorm K L u := Finset.sum_le_sum fun j _ => hnj j
      _ = (d : ℝ) * physHkEllNorm K L u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCd : (0 : ℝ) ≤ physMomentDomConst d L := physMomentDomConst_nonneg d L
  nlinarith [hCd, hn0, hsumle, physHkEllNorm_nonneg K L u]

/-- **The `L¹` bound of item 19.12.**  The `L¹` norm of `v^β u` on `Q_d × ℝ^d` is at most a
constant — depending on `d`, `K`, `L`, `β` only, **never on `u`** (`AGENTS.md`: constants
uniform-by-type) — times the class norm `physHkEllNorm K L u`.

The constant exhibited by the proof is
`‖⟨v⟩^{−(L−|β|)}‖_{L²} · physMomentDomConst d L · (d + 1)`.

Regime: every `d`, `K`, `L`, `β` with `|β| ≤ L` and `d < 2(L − |β|)`. -/
theorem exists_bound_integral_physMoment {K L : ℕ} {β : Fin d → ℕ}
    (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ, MemPhysHkEll K L u →
      ∫ p, ‖physMoment β u p‖ ∂(physProdMeasure d) ≤ C * physHkEllNorm K L u := by
  classical
  have hw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹) 2 (physProdMeasure d) :=
    memLp_velocityBracket_neg_pow d hslack
  refine ⟨(eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹) 2 (physProdMeasure d)).toReal
        * (physMomentDomConst d L * ((d : ℝ) + 1)), ?_, ?_⟩
  · have : (0 : ℝ) ≤ physMomentDomConst d L := physMomentDomConst_nonneg d L
    positivity
  intro u hu
  have hG : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 (physProdMeasure d) :=
    memLp_velocityBracket_pow_mul_of_mem hu
  have hpm : Integrable (physMoment β u) (physProdMeasure d) :=
    integrable_physMoment_of_memPhysHkEll hβ hslack hu
  -- the `L¹` norm as an `eLpNorm`
  have hstep1 : ∫ p, ‖physMoment β u p‖ ∂(physProdMeasure d)
      = (eLpNorm (physMoment β u) 1 (physProdMeasure d)).toReal := by
    rw [integral_norm_eq_lintegral_enorm hpm.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hpm.aestronglyMeasurable]
  -- Cauchy–Schwarz
  have hstep2 : eLpNorm (physMoment β u) 1 (physProdMeasure d)
      ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹) 2 (physProdMeasure d)
        * eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 (physProdMeasure d) := by
    refine le_trans (eLpNorm_mono hpm.aestronglyMeasurable fun p => ?_)
      (eLpNorm_smul_le_mul_eLpNorm (r := 1) hw.aestronglyMeasurable hG.aestronglyMeasurable)
    have hB0 : (0 : ℝ) < velocityBracket p.2 := velocityBracket_pos p.2
    have hsplit : (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹ * velocityBracket p.2 ^ L
        = velocityBracket p.2 ^ (∑ i, β i) := by
      have hpow : velocityBracket p.2 ^ L
          = velocityBracket p.2 ^ (L - ∑ i, β i) * velocityBracket p.2 ^ (∑ i, β i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_pos hB0 _).ne', one_mul]
    have hrhs0 : (0 : ℝ) ≤ (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹
        * ((velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) := by
      have := (pow_pos hB0 (L - ∑ i, β i)).le
      positivity
    change ‖physMoment β u p‖ ≤ ‖(velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹
      * ((velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖)‖
    rw [Real.norm_eq_abs, abs_of_nonneg hrhs0, ← mul_assoc, hsplit, physMoment_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_velMonomial_le_velocityBracket_pow β p.2) (norm_nonneg _)
  have hfinw : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹) 2 (physProdMeasure d) ≠ ⊤ :=
    hw.eLpNorm_ne_top
  have hfinG : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 (physProdMeasure d) ≠ ⊤ :=
    hG.eLpNorm_ne_top
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfinw hfinG) hstep2
  rw [ENNReal.toReal_mul] at htoReal
  rw [hstep1]
  refine htoReal.trans ?_
  have hGle := toReal_eLpNorm_velocityBracket_pow_mul_le (K := K) hu
  have hw0 : (0 : ℝ) ≤ (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹) 2 (physProdMeasure d)).toReal :=
    ENNReal.toReal_nonneg
  calc (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹) 2 (physProdMeasure d)).toReal
      * (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 (physProdMeasure d)).toReal
      ≤ (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹) 2 (physProdMeasure d)).toReal
        * (physMomentDomConst d L * ((d : ℝ) + 1) * physHkEllNorm K L u) :=
        mul_le_mul_of_nonneg_left hGle hw0
    _ = (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ (L - ∑ i, β i) : ℝ)⁻¹) 2 (physProdMeasure d)).toReal
        * (physMomentDomConst d L * ((d : ℝ) + 1)) * physHkEllNorm K L u := by ring

end

end Limit

end LandauDamping
