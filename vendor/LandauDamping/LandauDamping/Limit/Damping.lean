import LandauDamping.Limit.Scattering
import LandauDamping.Limit.FieldModeSum
import AnalysisBase.FunctionSpaces.LipschitzTailDecay

/-!
# `thm:P15-damping` — Landau damping of the physical density and field

Layer G of the ε-limit packet, stated against the `ScatteringData` bundle (gate **G-2**, branch
(b)).

## The three steps, and where each ingredient comes from

1. **`⟨k⟩^q ≤ A(t;k,kt)`** (`bareDensityHNorm_le_streamDensityNorm`): the streaming symbol
   dominates the plain Sobolev weight as soon as `q ≤ σ` and `λ(t) ≥ 0`, both landed. So
   `‖ρ(t)‖_{H^q} ≤ ‖Aρ̂(t)‖_{ℓ²_k}`, and the whole weighted-`L²_τ` bound `Rho_ε(∞) ≤ 2K_ρε₀`
   applies to `‖ρ(t)‖_{H^q}` directly. The field half is
   `bareFieldHNorm_le_mul_bareDensityHNorm`: `|k||Ŵ(k)| ≤ C_W·2^{γ_W/2}⟨k⟩^{-γ_W}` and
   `γ_W ≥ 1` absorb the extra derivative of `E = −∇W ∗ ρ`.
2. **`t ↦ ‖ρ(t)‖_{H^q}` is Lipschitz**, with constant `2C₁K_Eε₀` — this is
   `lem:P15-current-bound` (`current_bound`) integrated in time.
3. **`lem:P15-lip-decay`** (`FunctionSpaces.lipschitz_tail_decay`, landed in `AnalysisBase`)
   converts the weighted `L²_τ` bound plus the Lipschitz bound into the pointwise rate
   `⟨t⟩^{-2b/3}`.

## `rem:P15-bounded-not-decaying`

`current_bound` is a bound **uniform in `t`**, not a decay estimate, and that is exactly why the
final rate is `⟨t⟩^{-2b/3}` rather than `⟨t⟩^{-b}`. Do not "strengthen" it: recovering
`⟨t⟩^{-b+θ}` needs a *decaying* weighted bound on `∂_tρ`, i.e. differentiating `eq:P10-D-duhamel`
once and re-running P07–P12 one derivative higher, which the source itself prices as a full
additional packet (flag F1).

## Divergences, disclosed

* **The rate.** `thm:P15-damping` is proved at the fixed rate `⟨t⟩^{-2b/3}` determined by the
  fixed data, in place of the source's first-pass "`⟨t⟩^{-b+θ}` for arbitrarily small `θ`". The
  loss is the price of a bounded rather than decaying bound on `∂_tρ`; the theorem is
  unconditional on any hypothesis about the data, and since `b > 6` the rate still exceeds four
  powers of polynomial decay.
* **The Lipschitz hypothesis — discharged since P17, and still a hypothesis here.** Step 2 passes
  from the pointwise bound on `∂_tρ` (`current_bound`) to a Lipschitz bound on
  `t ↦ ‖ρ(t)‖_{H^q_x}`. This note used to say that the passage is the fundamental theorem of
  calculus **in `H^q_x`** and that the repository cannot state it at the coefficient carrier, so
  that `hlip` had to be a hypothesis. That reason was **too pessimistic**: no Minkowski integral
  inequality and no integrability of `dtTrace` in time are needed.
  `Limit.lipschitz_bareDensityHNorm`
  (`Limit/DampingLipschitz.lean`) proves it — the mean-value inequality in the *finite-dimensional*
  Hilbert space `EuclideanSpace ℂ ↥S` for each finite mode set `S`, all with the **same** modulus
  `current_bound`'s right-hand side, and then the full norm is the supremum of those partial ones
  and inherits the common modulus. `hlip` nevertheless stays a hypothesis of `damping`, because a
  consumer holding a Lipschitz bound from some other source should still be able to use it;
  `Limit.damping_of_scatteringData` is the discharged wrapper, with one hypothesis fewer.
* **The constant.** The conclusion carries `dampConst · ε₀`, which is the source's
  `C_damp = (1+C_W)(64C₁K_EK_ρ²)^{1/3}` with the honest `2^{γ_W/2}` of the potential comparison
  in place of the bare `1 + C_W`. The source's display multiplies by a further
  `max(K_ρ,K_E) ≥ 1`; omitting it makes the Lean bound strictly sharper.

## Interval and regime

The forward half-line `[0,∞)` throughout; the rate is asserted for every `t ≥ 0`, with no
restriction to large `t`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox
open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-! ## Item 35 — `eq:P15-admissible` -/

/-- **`eq:P15-admissible`.** The Sobolev orders at which `thm:P15-damping` is asserted:
`0 ≤ q ≤ σ − d/2 − 1`. The upper bound is what leaves `d/2 + 1` derivatives for the trace
embedding of `lem:P15-current-bound`. -/
def qAdmissible (P : LDParameters d) (q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ P.sigma - (d : ℝ) / 2 - 1

theorem qAdmissible.nonneg {P : LDParameters d} {q : ℝ} (h : qAdmissible P q) : 0 ≤ q := h.1

/-- `q ≤ σ`, the form step 1 of `thm:P15-damping` uses. -/
theorem qAdmissible.le_sigma {P : LDParameters d} {q : ℝ} (h : qAdmissible P q) :
    q ≤ P.sigma := by
  have hd : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have := h.2
  linarith

/-- The admissible range is nonempty: `q = 0` is always admissible, since `σ > b + d + 10`. -/
theorem qAdmissible_zero (P : LDParameters d) : qAdmissible P 0 := by
  refine ⟨le_refl 0, ?_⟩
  have hb := P.hb
  have hs := P.hsigma
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

/-! ## Step 1 — the two weight comparisons -/

/-- **Step 1, density half.** `‖ρ(t)‖_{H^q_x} ≤ ‖A(t)ρ̂(t)‖_{ℓ²_k}` for `0 ≤ t` and `q ≤ σ`:
the streaming symbol dominates the plain Sobolev weight, because `⟨k⟩ ≤ ⟨k,kt⟩` and the Gevrey
exponential is `≥ 1` (`λ(t) > 0`). This is what lets the whole weighted-`L²_τ` density bound be
read as a bound on `‖ρ(t)‖_{H^q}`. -/
theorem bareDensityHNorm_le_streamDensityNorm (P : LDParameters d) {q : ℝ}
    (hq0 : 0 ≤ q) (hqσ : q ≤ P.sigma) (b : MixedCoeffField d d) (t : ℝ)
    (hsum : Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
        * ‖bareTrace b t k‖) ^ 2) :
    bareDensityHNorm q b t ≤ streamDensityNorm P b t := by
  have hlam : (0 : ℝ) ≤ lam P t := (lam P t |> fun _ => (lam_pos P t).le)
  have hptw : ∀ k : LatticeVec d,
      (latticeBracket k ^ q * ‖bareTrace b t k‖) ^ 2
        ≤ (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
            * ‖bareTrace b t k‖) ^ 2 := by
    intro k
    have h1 : latticeBracket k ^ q ≤ latticeBracket k ^ P.sigma :=
      Real.rpow_le_rpow_of_exponent_le (one_le_latticeBracket k) hqσ
    have h2 : latticeBracket k ^ P.sigma
        ≤ sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k) :=
      Background.latticeBracket_rpow_le_sobolevGevreyWeight_onLine
        (le_trans hq0 hqσ) hlam t k
    have h0 : (0 : ℝ) ≤ latticeBracket k ^ q * ‖bareTrace b t k‖ :=
      mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg k) _) (norm_nonneg _)
    have hle : latticeBracket k ^ q * ‖bareTrace b t k‖
        ≤ sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
            * ‖bareTrace b t k‖ :=
      mul_le_mul_of_nonneg_right (le_trans h1 h2) (norm_nonneg _)
    exact pow_le_pow_left₀ h0 hle 2
  have hsub : Summable fun k : LatticeVec d => (latticeBracket k ^ q * ‖bareTrace b t k‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hptw hsum
  refine Real.sqrt_le_sqrt ?_
  calc ∑' k : {k : LatticeVec d // k ≠ 0}, (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2
      ≤ ∑' k : LatticeVec d, (latticeBracket k ^ q * ‖bareTrace b t k‖) ^ 2 :=
        Summable.tsum_subtype_le
          (fun k : LatticeVec d => (latticeBracket k ^ q * ‖bareTrace b t k‖) ^ 2)
          {k : LatticeVec d | k ≠ 0} (fun k => sq_nonneg _) hsub
    _ ≤ ∑' k : LatticeVec d,
          (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
            * ‖bareTrace b t k‖) ^ 2 := Summable.tsum_le_tsum hptw hsub hsum

/-- **Step 1, field half.** `‖E(t)‖_{H^{q+1}_x} ≤ C_W·2^{γ_W/2}·‖ρ(t)‖_{H^q_x}`.

`|k||Ŵ(k)| ≤ C_W|k|^{-γ_W} ≤ C_W·2^{γ_W/2}⟨k⟩^{-γ_W}` off the origin (the source's own comparison
runs the wrong way; `latticeNorm_rpow_neg_le` is the correct one), and `γ_W ≥ 1` absorbs the extra
bracket of `E = −∇W ∗ ρ`. -/
theorem bareFieldHNorm_le_mul_bareDensityHNorm {q : ℝ}
    (hCW : 0 < C_W) (hgamma : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (b : MixedCoeffField d d) (t : ℝ)
    (hsum : Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2) :
    bareFieldHNorm q W b t ≤ C_W * 2 ^ (gamma / 2) * bareDensityHNorm q b t := by
  set c : ℝ := C_W * 2 ^ (gamma / 2) with hcdef
  have hc0 : 0 ≤ c := by
    have : (0 : ℝ) < 2 ^ (gamma / 2) := Real.rpow_pos_of_pos (by norm_num) _
    rw [hcdef]; positivity
  have hptw : ∀ k : {k : LatticeVec d // k ≠ 0},
      (latticeBracket k.1 ^ (q + 1) * ‖fieldSymbol W (bareTrace b t) k.1‖) ^ 2
        ≤ c ^ 2 * (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2 := by
    rintro ⟨k, hk⟩
    have hlb1 : (1 : ℝ) ≤ latticeBracket k := one_le_latticeBracket k
    have hlbpos : (0 : ℝ) < latticeBracket k := lt_of_lt_of_le zero_lt_one hlb1
    have hlnpos : (0 : ℝ) < latticeNorm k :=
      lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
    -- `|k|‖Ŵ(k)‖ ≤ C_W·2^{γ/2}⟨k⟩^{-γ}`
    have hmul : latticeNorm k * latticeNorm k ^ (-(1 + gamma)) = latticeNorm k ^ (-gamma) := by
      have hsplit := Real.rpow_add hlnpos 1 (-(1 + gamma))
      rw [Real.rpow_one] at hsplit
      rw [← hsplit]
      congr 1
      ring
    have hkey : latticeNorm k * ‖W k‖ ≤ c * latticeBracket k ^ (-gamma) := by
      calc latticeNorm k * ‖W k‖
          ≤ latticeNorm k * (C_W * latticeNorm k ^ (-(1 + gamma))) :=
            mul_le_mul_of_nonneg_left (hW k hk) hlnpos.le
        _ = C_W * latticeNorm k ^ (-gamma) := by rw [← hmul]; ring
        _ ≤ C_W * (2 ^ (gamma / 2) * latticeBracket k ^ (-gamma)) :=
            mul_le_mul_of_nonneg_left
              (latticeNorm_rpow_neg_le hk (by linarith)) hCW.le
        _ = c * latticeBracket k ^ (-gamma) := by rw [hcdef]; ring
    -- and `⟨k⟩^{q+1-γ} ≤ ⟨k⟩^{q}` because `γ ≥ 1`
    have hexp : latticeBracket k ^ (q + 1) * latticeBracket k ^ (-gamma)
        ≤ latticeBracket k ^ q := by
      rw [← Real.rpow_add hlbpos]
      exact Real.rpow_le_rpow_of_exponent_le hlb1 (by linarith)
    have hnorm : ‖fieldSymbol W (bareTrace b t) k‖
        = latticeNorm k * ‖W k‖ * ‖bareTrace b t k‖ := norm_fieldSymbol _ _ k
    have hbound : latticeBracket k ^ (q + 1) * ‖fieldSymbol W (bareTrace b t) k‖
        ≤ c * (latticeBracket k ^ q * ‖bareTrace b t k‖) := by
      rw [hnorm]
      calc latticeBracket k ^ (q + 1) * (latticeNorm k * ‖W k‖ * ‖bareTrace b t k‖)
          ≤ latticeBracket k ^ (q + 1)
              * ((c * latticeBracket k ^ (-gamma)) * ‖bareTrace b t k‖) := by
            have h0 : (0 : ℝ) ≤ latticeBracket k ^ (q + 1) :=
              Real.rpow_nonneg hlbpos.le _
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hkey (norm_nonneg _)) h0
        _ = c * ((latticeBracket k ^ (q + 1) * latticeBracket k ^ (-gamma))
              * ‖bareTrace b t k‖) := by ring
        _ ≤ c * (latticeBracket k ^ q * ‖bareTrace b t k‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hc0
            exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
    have h0 : (0 : ℝ) ≤ latticeBracket k ^ (q + 1) * ‖fieldSymbol W (bareTrace b t) k‖ :=
      mul_nonneg (Real.rpow_nonneg hlbpos.le _) (norm_nonneg _)
    calc (latticeBracket k ^ (q + 1) * ‖fieldSymbol W (bareTrace b t) k‖) ^ 2
        ≤ (c * (latticeBracket k ^ q * ‖bareTrace b t k‖)) ^ 2 :=
          pow_le_pow_left₀ h0 hbound 2
      _ = c ^ 2 * (latticeBracket k ^ q * ‖bareTrace b t k‖) ^ 2 := by ring
  have hsumF : Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      (latticeBracket k.1 ^ (q + 1) * ‖fieldSymbol W (bareTrace b t) k.1‖) ^ 2 :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hptw (hsum.mul_left _)
  rw [bareFieldHNorm, bareDensityHNorm, ← Real.sqrt_mul_self hc0,
    ← Real.sqrt_mul (mul_nonneg hc0 hc0)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑' k : {k : LatticeVec d // k ≠ 0},
        (latticeBracket k.1 ^ (q + 1) * ‖fieldSymbol W (bareTrace b t) k.1‖) ^ 2
      ≤ ∑' k : {k : LatticeVec d // k ≠ 0},
          c ^ 2 * (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2 :=
        Summable.tsum_le_tsum hptw hsumF (hsum.mul_left _)
    _ = c ^ 2 * ∑' k : {k : LatticeVec d // k ≠ 0},
          (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2 := tsum_mul_left
    _ = c * c * ∑' k : {k : LatticeVec d // k ≠ 0},
          (latticeBracket k.1 ^ q * ‖bareTrace b t k.1‖) ^ 2 := by ring

/-! ## Item 36 — `lem:P15-current-bound` -/

/-- **The constant `C₁` of `eq:P15-current-bound`**, `√d · C_q(d)`: the `ℝ^d` Cauchy–Schwarz
factor times the Sobolev sup-embedding constant at velocity-moment order `qsup`. -/
noncomputable def currentSupConst (d qsup : ℕ) : ℝ := Real.sqrt (d : ℝ) * CqCore d qsup

theorem currentSupConst_pos (d qsup : ℕ) (hd : 0 < d) (hq : d < 2 * qsup) :
    0 < currentSupConst d qsup := by
  have h1 : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have h2 : 0 < CqCore d qsup := CqCore_pos d qsup hq
  rw [currentSupConst]
  positivity

theorem currentSupConst_nonneg (d qsup : ℕ) : 0 ≤ currentSupConst d qsup := by
  have h2 : (0 : ℝ) ≤ CqCore d qsup := by
    rw [CqCore]; exact Real.sqrt_nonneg _
  rw [currentSupConst]
  positivity

/-! ### The four ingredients of `lem:P15-current-bound`

The route is settled: the Sobolev sup-embedding at the moving point `η = kt`, read through the
velocity moments at the **shifted** base index `e_j`; the weight comparison `⟨k⟩^{q+1} ≤ B(t,k,ξ)`
that lets the `k`-weight be absorbed into the Gevrey functional; the `ℝ≥0∞`-to-`ℝ` passage of the
`k`-sum; and Cauchy–Schwarz in `ℝ^d` over the components of the current. -/

/-- `S3RegX` is antitone in the order: regularity at order `q'` gives it at every `q ≤ q'`. -/
theorem S3RegX_mono {q q' : ℕ} (h : q ≤ q') {g : X d → ℂ} (hg : S3RegX q' g) : S3RegX q g :=
  ⟨CoordSobolev.contDiff_of_natLe hg.1 (by omega),
    fun β hβ => hg.2.1 β (le_trans hβ h), fun β hβ => hg.2.2 β (le_trans hβ h)⟩

/-- The `k`-fibre of the Gevrey functional `weightedCoeffSq B`, in `ℝ≥0∞`.

`∑'_k fibreGevrey P t b k = weightedCoeffSq (sobolevGevreyWeight (σ+1) (lam P t) P.s)
(mixedCoeffUncurry b)` holds by `rfl`, which is what makes the `k`-sum bookkeeping below
mechanical. -/
noncomputable def fibreGevrey (P : LDParameters d) (t : ℝ) (b : MixedCoeffField d d)
    (k : LatticeVec d) : ℝ≥0∞ :=
  ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ) ^ 2 * ‖b k ξ‖ₑ ^ 2

theorem tsum_fibreGevrey (P : LDParameters d) (t : ℝ) (b : MixedCoeffField d d) :
    ∑' k : LatticeVec d, fibreGevrey P t b k
      = weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
          (mixedCoeffUncurry b) := rfl

/-- `⟨k⟩^{q+1} ≤ B(t,k,ξ)` for `0 ≤ q ≤ σ` — the comparison that absorbs the `k`-weight of
`‖∂_tρ‖_{H^q}` into the Gevrey functional. Two steps: `⟨k⟩ ≤ ⟨k,ξ⟩` raised to `q+1 ≤ σ+1`, then
the Gevrey exponential is `≥ 1` because `λ(t) > 0`. -/
theorem bracket_rpow_le_symbolB (P : LDParameters d) (t : ℝ) {q : ℝ} (hq0 : 0 ≤ q)
    (hqσ : q ≤ P.sigma) (k : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) :
    latticeBracket k ^ (q + 1)
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ := by
  have h1 : latticeBracket k ^ (q + 1) ≤ mixedBracket k ξ ^ (P.sigma + 1) :=
    Nonlinear.latticeBracket_rpow_le_mixedBracket_rpow (by linarith) (by linarith) k ξ
  have hz : (0 : ℝ) ≤ lam P t * mixedBracket k ξ ^ P.s :=
    mul_nonneg (lam_pos P t).le (Real.rpow_nonneg (mixedBracket_nonneg k ξ) _)
  have hexp : (1 : ℝ) ≤ Real.exp (lam P t * mixedBracket k ξ ^ P.s) := by
    simpa using Real.exp_le_exp.mpr hz
  have hbase : (0 : ℝ) ≤ mixedBracket k ξ ^ (P.sigma + 1) :=
    Real.rpow_nonneg (mixedBracket_nonneg k ξ) _
  exact le_trans h1 (le_mul_of_one_le_right hbase hexp)

/-- The weighted `k`-fibre dominates the plain one, at the `H^{q+1}` weight:

    ⟨k⟩^{2(q+1)}·∫ ‖b(k,·)‖² ≤ fibreGevrey P t b k .

The left integral is over the sup-normed carrier `X d`; the transport to `EuclideanSpace` is free
(`xToEuclidean_measurePreserving`). -/
theorem fibreGevrey_le_of_bracket (P : LDParameters d) (t : ℝ) {q : ℝ} (hq0 : 0 ≤ q)
    (hqσ : q ≤ P.sigma) (b : MixedCoeffField d d) (k : LatticeVec d)
    (hint : Integrable (fun ζ : X d => ‖b k (xToEuclidean ζ)‖ ^ 2)) :
    ENNReal.ofReal (latticeBracket k ^ (2 * (q + 1))
        * ∫ ζ : X d, ‖b k (xToEuclidean ζ)‖ ^ 2)
      ≤ fibreGevrey P t b k := by
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hE : (∫ ζ : X d, ‖b k (xToEuclidean ζ)‖ ^ 2)
      = ∫ ξ : EuclideanSpace ℝ (Fin d), ‖b k ξ‖ ^ 2 :=
    (xToEuclidean_measurePreserving d).integral_comp hemb
      (fun ξ : EuclideanSpace ℝ (Fin d) => ‖b k ξ‖ ^ 2)
  have hintE : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖b k ξ‖ ^ 2) :=
    ((xToEuclidean_measurePreserving d).integrable_comp_emb hemb).mp hint
  have hlb : (0 : ℝ) ≤ latticeBracket k ^ (2 * (q + 1)) :=
    Real.rpow_nonneg (latticeBracket_nonneg k) _
  rw [hE, ENNReal.ofReal_mul hlb,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintE
      (Filter.Eventually.of_forall fun ξ => by positivity),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun ξ => ?_
  have hkey : latticeBracket k ^ (q + 1)
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ :=
    bracket_rpow_le_symbolB P t hq0 hqσ k ξ
  have hsplit : latticeBracket k ^ (2 * (q + 1)) = (latticeBracket k ^ (q + 1)) ^ 2 := by
    rw [← Real.rpow_natCast (latticeBracket k ^ (q + 1)) 2,
      ← Real.rpow_mul (latticeBracket_nonneg k)]
    norm_num
    ring_nf
  have hw : ENNReal.ofReal (latticeBracket k ^ (2 * (q + 1)))
      ≤ ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ) ^ 2 := by
    rw [hsplit, ENNReal.ofReal_pow (Real.rpow_nonneg (latticeBracket_nonneg k) _)]
    gcongr
  have hnorm : ENNReal.ofReal (‖b k ξ‖ ^ 2) = ‖b k ξ‖ₑ ^ 2 := by
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hnorm]
  gcongr

/-- The `ℝ≥0∞`-to-`ℝ` passage for the `k`-sum of the Gevrey fibres: under the bundle's `hfinB`
the real fibres are summable and their sum is the functional's real value. Mirrors
`summable_fibreSq_and_tsum` at the Gevrey weight. -/
theorem summable_fibreGevrey (P : LDParameters d) (t : ℝ) (b : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry b) ≠ ⊤) :
    Summable (fun k : LatticeVec d => (fibreGevrey P t b k).toReal)
      ∧ ∑' k : LatticeVec d, (fibreGevrey P t b k).toReal
          = gevreyNormB P t (mixedCoeffUncurry b) ^ 2 := by
  have htop : ∑' k : LatticeVec d, fibreGevrey P t b k ≠ ⊤ := by
    rw [tsum_fibreGevrey]; exact hfin
  have hFtop : ∀ k : LatticeVec d, fibreGevrey P t b k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top htop (ENNReal.le_tsum k)
  refine ⟨ENNReal.summable_toReal htop, ?_⟩
  rw [← ENNReal.tsum_toReal_eq hFtop, tsum_fibreGevrey, gevreyNormB_def,
    Real.sq_sqrt ENNReal.toReal_nonneg]

/-- The moment sum at a **shifted** base index is dominated by the energy at that time.

The map `β ↦ e_j + β` injects `multiIndexLeDeg d qsup` into `multiIndexLeDeg d ⌊m⌋` as soon as
`qsup + 1 ≤ ⌊m⌋`, which is exactly what the `hqm` hypothesis of `current_bound` is for. -/
theorem sum_shifted_gevreyNormB_le (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {qsup : ℕ} (hqm : qsup + 1 ≤ Nat.floor P.m) (j : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    ∑ β ∈ multiIndexLeDeg d qsup,
        gevreyNormB P t (mixedCoeffUncurry (SD.f t (Pi.single j 1 + β)))
      ≤ 2 * KEner * eps0 := by
  classical
  set G : (Fin d → ℕ) → ℝ :=
    fun γ => gevreyNormB P t (mixedCoeffUncurry (SD.f t γ)) with hG
  set shift : (Fin d → ℕ) → (Fin d → ℕ) := fun β => Pi.single j 1 + β with hshift
  have hinj : ∀ β₁ ∈ multiIndexLeDeg d qsup, ∀ β₂ ∈ multiIndexLeDeg d qsup,
      shift β₁ = shift β₂ → β₁ = β₂ := by
    intro β₁ _ β₂ _ h
    exact add_left_cancel h
  have hshiftsum : ∀ β : Fin d → ℕ, (∑ i, shift β i) = 1 + ∑ i, β i := by
    intro β
    have hpt : ∀ i : Fin d, shift β i = (Pi.single j 1 : Fin d → ℕ) i + β i := by
      intro i; rw [hshift]; rfl
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_pi_single']
    simp
  have himg : (multiIndexLeDeg d qsup).image shift ⊆ multiIndexLeDeg d (Nat.floor P.m) := by
    intro γ hγ
    rw [Finset.mem_image] at hγ
    obtain ⟨β, hβ, rfl⟩ := hγ
    rw [mem_multiIndexLeDeg, hshiftsum]
    have hβ' : (∑ i, β i) ≤ qsup := mem_multiIndexLeDeg.mp hβ
    omega
  have hstep : ∑ β ∈ multiIndexLeDeg d qsup, G (shift β)
      = ∑ γ ∈ (multiIndexLeDeg d qsup).image shift, G γ := by
    rw [Finset.sum_image hinj]
  have hsub : ∑ γ ∈ (multiIndexLeDeg d qsup).image shift, G γ
      ≤ ∑ γ ∈ multiIndexLeDeg d (Nat.floor P.m), G γ :=
    Finset.sum_le_sum_of_subset_of_nonneg himg (fun γ _ _ => gevreyNormB_nonneg _ _ _)
  exact le_trans (le_trans (le_of_eq hstep) hsub) (SD.enerPointwise t ht)

/-- The pointwise trace bound at the **shifted** base index `e_j`: the Sobolev sup-embedding at
the moving point `η = t·k`, read through the velocity moments by the bundle's naming
equation `hvelAll`, at `|α| + |β| = 1 + |β| ≤ 1 + qsup ≤ ⌊m⌋` — which is why `hqm` is spent twice
here, once for `S3RegX_mono` and once for `hvelAll`'s retained range.

The constant is `CqCore d qsup` and there is **no** Leibniz factor, because the weight is not
differentiated — which is why `currentSupConst` carries no `Csup`. -/
theorem trace_shift_le (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {qsup : ℕ} (hqsup : d < 2 * qsup) (hqm : qsup + 1 ≤ mrange)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin d) (k : LatticeVec d) :
    ‖bareTrace (SD.f t (Pi.single j 1)) t k‖
      ≤ CqCore d qsup * Real.sqrt (∑ β ∈ multiIndexLeDeg d qsup,
          ∫ ζ : X d, ‖SD.f t (Pi.single j 1 + β) k (xToEuclidean ζ)‖ ^ 2) := by
  have hone : (∑ i, (Pi.single j 1 : Fin d → ℕ) i) = 1 := by simp
  have hreg : S3RegX qsup (fun ζ : X d => SD.f t (Pi.single j 1) k (xToEuclidean ζ)) :=
    S3RegX_mono (by omega) (SD.hreg t ht (Pi.single j 1) (by omega) k)
  have hemb := sobolev_sup_embedding qsup hqsup hreg
    (euclideanToX (t • latticeToEuclidean k))
  rw [xToEuclidean_euclideanToX] at hemb
  refine le_trans hemb (mul_le_mul_of_nonneg_left (le_of_eq ?_) (CqCore_pos d qsup hqsup).le)
  rw [etaSobolevNorm_def, etaSobolevNormSq_def]
  congr 1
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hbud : (∑ i, (Pi.single j 1 : Fin d → ℕ) i) + (∑ i, β i) ≤ mrange := by
    have hβ' : (∑ i, β i) ≤ qsup := mem_multiIndexLeDeg.mp hβ
    omega
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  rw [SD.hvelAll t ht (Pi.single j 1) β hbud k]
  simp

/-- **`lem:P15-current-bound`, `eq:P15-current-bound`.**

    ‖∂_t ρ(t)‖_{H^q_x} ≤ C₁(d)·2K_Eε₀ ,    C₁(d) = √d·C_q(d) ,

uniformly in `t ≥ 0`. The route is `continuity_equation` (the current's coefficients are the
`α = e_j` members of the moment family), then Cauchy–Schwarz in `ℝ^d`, then the Sobolev
sup-embedding at the moving point `η = kt` against the joint energy.

**`rem:P15-bounded-not-decaying`: this is a uniform bound, not decay.** It is the reason
`thm:P15-damping`'s rate is `⟨t⟩^{-2b/3}` and not `⟨t⟩^{-b}`.

**The proof, and the two bundle fields it spends.** `trace_shift_le` is the Sobolev sup-embedding
at the moving point `η = kt` (constant `CqCore d qsup`, and **no** Leibniz factor — which is why
`currentSupConst` carries no `Csup`), read through the velocity moments by `hvelAll` at the
**shifted** base index `α = e_j` and on its retained range `|α| + |β| ≤ ⌊m⌋`.
`fibreGevrey_le_of_bracket` absorbs the `k`-weight into the Gevrey functional via
`⟨k⟩^{q+1} ≤ B(t,k,ξ)`, which is where `qAdmissible.le_sigma` is spent.
`sum_shifted_gevreyNormB_le` injects `β ↦ e_j + β` from `multiIndexLeDeg d qsup` into
`multiIndexLeDeg d ⌊P.m⌋` — this is what `hqm` is for — so that the moment sum lands inside
`enerFun`. Cauchy–Schwarz in `ℝ^d` over `j` supplies the `√d` of `currentSupConst`.

Two of the bundle's fields are spent here and nowhere else, both of the "junk-free form of a
landed bound" character that `rhoTail` has: `enerPointwise` (because `Ener_eps` is an `sSup` and
carries no pointwise information) and `hfinB` (because the bundle's `hfin` is at `sobolevWeight 0`
and `hreg`'s `MemLp` is unweighted, while `B(t,k,·)` is unbounded in `η`). See
`Limit/ScatteringData.lean`'s divergence note.

`damping` below does **not** depend on this lemma: it takes the Lipschitz bound as the hypothesis
`hlip`, whose right-hand side is exactly this lemma's. `damping_of_scatteringData`
(`Limit/DampingLipschitz.lean`) does, and discharges `hlip` from it.

**Why this is stated as a conjunction.** The `k`-summability of the weighted current family is
produced by the very same domination that produces the bound — and it is *not* a consequence of
the bound, because `tsum` returns the junk value `0` off the summable set, so a real-valued bound
on the `tsum` carries no finiteness at all (the same trap `rhoTail` and `enerPointwise` fix on the
bundle side). `Limit.lipschitz_partialDensityHNorm` needs the summability in order to put a
*finite partial* sum below the `tsum`, so it is exported here rather than re-derived. The two
projections `summable_dtTrace_bracket_sq` and `current_bound` are the named forms; every consumer
uses one of those and not this. -/
theorem current_bound_aux (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {q : ℝ} (hq : qAdmissible P q) {qsup : ℕ} (hqsup : d < 2 * qsup)
    (hqm : qsup + 1 ≤ mrange) {t : ℝ} (ht : 0 ≤ t) :
    (Summable fun k : LatticeVec d => (latticeBracket k ^ q * ‖SD.dtTrace t k‖) ^ 2)
      ∧ Real.sqrt (∑' k : {k : LatticeVec d // k ≠ 0},
          (latticeBracket k.1 ^ q * ‖SD.dtTrace t k.1‖) ^ 2)
        ≤ currentSupConst d qsup * (2 * KEner * eps0) := by
  classical
  set E : ℝ := 2 * KEner * eps0 with hEdef
  have hE0 : 0 ≤ E := by
    have h1 := SD.hKEner
    have h2 := SD.heps0
    rw [hEdef]; positivity
  set Cq : ℝ := CqCore d qsup with hCqdef
  have hCq0 : 0 ≤ Cq := (CqCore_pos d qsup hqsup).le
  -- the per-mode moment mass at the shifted base index `e_j`
  set cf : Fin d → LatticeVec d → ℝ := fun j k =>
    ∑ β ∈ multiIndexLeDeg d qsup,
      ∫ ζ : X d, ‖SD.f t (Pi.single j 1 + β) k (xToEuclidean ζ)‖ ^ 2 with hcfdef
  have hcf0 : ∀ (j : Fin d) (k : LatticeVec d), 0 ≤ cf j k := fun j k =>
    Finset.sum_nonneg fun β _ => integral_nonneg fun ζ => by positivity
  -- every moment fibre is square-integrable, from the bundle's standing regularity
  have hintg : ∀ α : Fin d → ℕ, (∑ i, α i) ≤ mrange → ∀ k : LatticeVec d,
      Integrable (fun ζ : X d => ‖SD.f t α k (xToEuclidean ζ)‖ ^ 2) := by
    intro α hα k
    have hL2 := (SD.hreg t ht α hα k).2.2 (0 : Fin d → ℕ) (by simp)
    rw [show iteratedCoordDerivX (0 : Fin d → ℕ)
        (fun ζ : X d => SD.f t α k (xToEuclidean ζ))
        = (fun ζ : X d => SD.f t α k (xToEuclidean ζ)) from iteratedCoordDerivX_zero _] at hL2
    exact (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
  -- the weighted fibre bound, in `ℝ`
  have hfibre : ∀ α : Fin d → ℕ, (∑ i, α i) ≤ mrange → ∀ k : LatticeVec d,
      latticeBracket k ^ (2 * (q + 1)) * (∫ ζ : X d, ‖SD.f t α k (xToEuclidean ζ)‖ ^ 2)
        ≤ (fibreGevrey P t (SD.f t α) k).toReal := by
    intro α hα k
    have htop : ∑' k' : LatticeVec d, fibreGevrey P t (SD.f t α) k' ≠ ⊤ := by
      rw [tsum_fibreGevrey]; exact SD.hfinB t α
    have hne : fibreGevrey P t (SD.f t α) k ≠ ⊤ :=
      ne_top_of_le_ne_top htop (ENNReal.le_tsum k)
    exact (ENNReal.ofReal_le_iff_le_toReal hne).mp
      (fibreGevrey_le_of_bracket P t hq.nonneg hq.le_sigma (SD.f t α) k (hintg α hα k))
  have hcfle : ∀ (j : Fin d) (k : LatticeVec d),
      latticeBracket k ^ (2 * (q + 1)) * cf j k
        ≤ ∑ β ∈ multiIndexLeDeg d qsup,
            (fibreGevrey P t (SD.f t (Pi.single j 1 + β)) k).toReal := by
    intro j k
    rw [hcfdef]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun β hβ => hfibre _ ?_ k
    have hβ' : (∑ i, β i) ≤ qsup := mem_multiIndexLeDeg.mp hβ
    have hone : (∑ i, (Pi.single j 1 : Fin d → ℕ) i) = 1 := by simp
    have hsum : (∑ i, (Pi.single j 1 + β : Fin d → ℕ) i)
        = (∑ i, (Pi.single j 1 : Fin d → ℕ) i) + ∑ i, β i := by
      simp [Finset.sum_add_distrib]
    omega
  -- the `k`-sums, per shifted multi-index and then per component
  have hsummβ : ∀ (j : Fin d) (β : Fin d → ℕ),
      Summable (fun k : LatticeVec d =>
        (fibreGevrey P t (SD.f t (Pi.single j 1 + β)) k).toReal) := fun j β =>
    (summable_fibreGevrey P t (SD.f t (Pi.single j 1 + β)) (SD.hfinB t _)).1
  have htsumβ : ∀ (j : Fin d) (β : Fin d → ℕ),
      ∑' k : LatticeVec d, (fibreGevrey P t (SD.f t (Pi.single j 1 + β)) k).toReal
        = gevreyNormB P t (mixedCoeffUncurry (SD.f t (Pi.single j 1 + β))) ^ 2 := fun j β =>
    (summable_fibreGevrey P t (SD.f t (Pi.single j 1 + β)) (SD.hfinB t _)).2
  have hsummsum : ∀ j : Fin d, Summable (fun k : LatticeVec d =>
      ∑ β ∈ multiIndexLeDeg d qsup,
        (fibreGevrey P t (SD.f t (Pi.single j 1 + β)) k).toReal) := fun j =>
    summable_finsetSum _ (fun β _ => hsummβ j β)
  have hsummcf : ∀ j : Fin d,
      Summable (fun k : LatticeVec d => latticeBracket k ^ (2 * (q + 1)) * cf j k) := by
    intro j
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => hcfle j k) (hsummsum j)
    exact mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg k) _) (hcf0 j k)
  have hcfsum : ∀ j : Fin d,
      ∑' k : LatticeVec d, latticeBracket k ^ (2 * (q + 1)) * cf j k ≤ E ^ 2 := by
    intro j
    refine le_trans (Summable.tsum_le_tsum (fun k => hcfle j k) (hsummcf j) (hsummsum j)) ?_
    rw [Summable.tsum_finsetSum (fun β _ => hsummβ j β)]
    have hstep : ∑ β ∈ multiIndexLeDeg d qsup,
        ∑' k : LatticeVec d, (fibreGevrey P t (SD.f t (Pi.single j 1 + β)) k).toReal
        = ∑ β ∈ multiIndexLeDeg d qsup,
            gevreyNormB P t (mixedCoeffUncurry (SD.f t (Pi.single j 1 + β))) ^ 2 :=
      Finset.sum_congr rfl fun β _ => htsumβ j β
    rw [hstep]
    refine le_trans (Finset.sum_sq_le_sq_sum_of_nonneg
      (fun β _ => gevreyNormB_nonneg _ _ _)) ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => gevreyNormB_nonneg _ _ _)
      (sum_shifted_gevreyNormB_le SD (by have := SD.hmrange; omega) j ht) 2
  -- the pointwise bound: continuity equation, Cauchy–Schwarz in `ℝ^d`, and the embedding
  have hptw : ∀ k : LatticeVec d,
      (latticeBracket k ^ q * ‖SD.dtTrace t k‖) ^ 2
        ≤ Cq ^ 2 * ∑ j : Fin d, latticeBracket k ^ (2 * (q + 1)) * cf j k := by
    intro k
    have hlbpos : (0 : ℝ) < latticeBracket k :=
      lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
    set A : Fin d → ℝ := fun j => ‖bareTrace (SD.f t (Pi.single j 1)) t k‖ with hAdef
    have hA0 : ∀ j, 0 ≤ A j := fun j => norm_nonneg _
    have hdt : ‖SD.dtTrace t k‖ ≤ ∑ j : Fin d, |(k j : ℝ)| * A j := by
      rw [SD.hcurrent t ht k]
      calc ‖Complex.I * ∑ j : Fin d, (k j : ℂ) * bareTrace (SD.f t (Pi.single j 1)) t k‖
          = ‖∑ j : Fin d, (k j : ℂ) * bareTrace (SD.f t (Pi.single j 1)) t k‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ ∑ j : Fin d, ‖(k j : ℂ) * bareTrace (SD.f t (Pi.single j 1)) t k‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin d, |(k j : ℝ)| * A j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, hAdef]
            congr 1
            rw [show ((k j : ℤ) : ℂ) = ((k j : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs]
    have hCS : (∑ j : Fin d, |(k j : ℝ)| * A j) ^ 2
        ≤ (∑ j : Fin d, |(k j : ℝ)| ^ 2) * ∑ j : Fin d, (A j) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hknorm : (∑ j : Fin d, |(k j : ℝ)| ^ 2) = latticeNorm k ^ 2 := by
      rw [latticeNorm_sq]
      exact Finset.sum_congr rfl fun j _ => sq_abs _
    have hAsq : ∀ j : Fin d, (A j) ^ 2 ≤ Cq ^ 2 * cf j k := by
      intro j
      calc (A j) ^ 2 ≤ (Cq * Real.sqrt (cf j k)) ^ 2 :=
            pow_le_pow_left₀ (hA0 j) (trace_shift_le SD hqsup hqm ht j k) 2
        _ = Cq ^ 2 * cf j k := by rw [mul_pow, Real.sq_sqrt (hcf0 j k)]
    have hdtsq : ‖SD.dtTrace t k‖ ^ 2 ≤ latticeNorm k ^ 2 * (Cq ^ 2 * ∑ j : Fin d, cf j k) := by
      calc ‖SD.dtTrace t k‖ ^ 2 ≤ (∑ j : Fin d, |(k j : ℝ)| * A j) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hdt 2
        _ ≤ (∑ j : Fin d, |(k j : ℝ)| ^ 2) * ∑ j : Fin d, (A j) ^ 2 := hCS
        _ = latticeNorm k ^ 2 * ∑ j : Fin d, (A j) ^ 2 := by rw [hknorm]
        _ ≤ latticeNorm k ^ 2 * ∑ j : Fin d, Cq ^ 2 * cf j k := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hAsq j) ?_
            positivity
        _ = latticeNorm k ^ 2 * (Cq ^ 2 * ∑ j : Fin d, cf j k) := by
            rw [← Finset.mul_sum]
    have hsq : (latticeBracket k ^ q) ^ 2 = latticeBracket k ^ (2 * q) := by
      rw [← Real.rpow_natCast (latticeBracket k ^ q) 2,
        ← Real.rpow_mul (latticeBracket_nonneg k)]
      congr 1
      push_cast
      ring
    have hbr : latticeBracket k ^ (2 * q) * latticeNorm k ^ 2
        ≤ latticeBracket k ^ (2 * (q + 1)) := by
      have h1 : latticeNorm k ^ 2 ≤ latticeBracket k ^ 2 := by
        have h := latticeNorm_le_latticeBracket k
        have h0 := latticeNorm_nonneg k
        nlinarith
      have h2 : latticeBracket k ^ (2 * q) * latticeBracket k ^ 2
          = latticeBracket k ^ (2 * (q + 1)) := by
        rw [← Real.rpow_natCast (latticeBracket k) 2, ← Real.rpow_add hlbpos]
        congr 1
        push_cast
        ring
      calc latticeBracket k ^ (2 * q) * latticeNorm k ^ 2
          ≤ latticeBracket k ^ (2 * q) * latticeBracket k ^ 2 := by
            refine mul_le_mul_of_nonneg_left h1 ?_
            exact Real.rpow_nonneg (latticeBracket_nonneg k) _
        _ = latticeBracket k ^ (2 * (q + 1)) := h2
    have hcfsum0 : (0 : ℝ) ≤ ∑ j : Fin d, cf j k :=
      Finset.sum_nonneg fun j _ => hcf0 j k
    calc (latticeBracket k ^ q * ‖SD.dtTrace t k‖) ^ 2
        = latticeBracket k ^ (2 * q) * ‖SD.dtTrace t k‖ ^ 2 := by rw [mul_pow, hsq]
      _ ≤ latticeBracket k ^ (2 * q)
            * (latticeNorm k ^ 2 * (Cq ^ 2 * ∑ j : Fin d, cf j k)) := by
          refine mul_le_mul_of_nonneg_left hdtsq ?_
          exact Real.rpow_nonneg (latticeBracket_nonneg k) _
      _ = (latticeBracket k ^ (2 * q) * latticeNorm k ^ 2)
            * (Cq ^ 2 * ∑ j : Fin d, cf j k) := by ring
      _ ≤ latticeBracket k ^ (2 * (q + 1)) * (Cq ^ 2 * ∑ j : Fin d, cf j k) := by
          refine mul_le_mul_of_nonneg_right hbr ?_
          positivity
      _ = Cq ^ 2 * ∑ j : Fin d, latticeBracket k ^ (2 * (q + 1)) * cf j k := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  -- assemble the `k`-sum
  have hmaj : Summable (fun k : LatticeVec d =>
      Cq ^ 2 * ∑ j : Fin d, latticeBracket k ^ (2 * (q + 1)) * cf j k) :=
    (summable_finsetSum Finset.univ (fun j _ => hsummcf j)).mul_left (Cq ^ 2)
  have hsummgoal : Summable (fun k : LatticeVec d =>
      (latticeBracket k ^ q * ‖SD.dtTrace t k‖) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) hptw hmaj
  refine ⟨hsummgoal, ?_⟩
  have hgoal : ∑' k : LatticeVec d, (latticeBracket k ^ q * ‖SD.dtTrace t k‖) ^ 2
      ≤ Cq ^ 2 * ((d : ℝ) * E ^ 2) := by
    refine le_trans (Summable.tsum_le_tsum hptw hsummgoal hmaj) ?_
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ => hsummcf j)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ j : Fin d, ∑' k : LatticeVec d, latticeBracket k ^ (2 * (q + 1)) * cf j k
        ≤ ∑ _j : Fin d, E ^ 2 := Finset.sum_le_sum fun j _ => hcfsum j
      _ = (d : ℝ) * E ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsub : ∑' k : {k : LatticeVec d // k ≠ 0},
      (latticeBracket k.1 ^ q * ‖SD.dtTrace t k.1‖) ^ 2
      ≤ ∑' k : LatticeVec d, (latticeBracket k ^ q * ‖SD.dtTrace t k‖) ^ 2 :=
    Summable.tsum_subtype_le _ {k : LatticeVec d | k ≠ 0} (fun k => sq_nonneg _) hsummgoal
  refine le_trans (Real.sqrt_le_sqrt (le_trans hsub hgoal)) (le_of_eq ?_)
  rw [currentSupConst, ← hCqdef, Real.sqrt_mul (by positivity), Real.sqrt_sq hCq0,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hE0]
  ring

/-- **The `k`-summability half of `lem:P15-current-bound`'s proof**, named.

`∑_k ⟨k⟩^{2q}‖∂_tρ̂(t,k)‖² < ∞` at every `t ≥ 0`. This does **not** follow from `current_bound`:
`tsum` takes the junk value `0` off the summable set, so a real-valued bound on it carries no
finiteness. It is the domination by the Gevrey fibre sums inside `current_bound_aux` that gives
it, and `Limit.lipschitz_partialDensityHNorm` needs exactly this in order to bound a *finite
partial* sum by the `tsum` that `current_bound` controls. -/
theorem summable_dtTrace_bracket_sq
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {q : ℝ} (hq : qAdmissible P q) {qsup : ℕ} (hqsup : d < 2 * qsup)
    (hqm : qsup + 1 ≤ mrange) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun k : LatticeVec d => (latticeBracket k ^ q * ‖SD.dtTrace t k‖) ^ 2 :=
  (current_bound_aux SD hq hqsup hqm ht).1

/-- **`lem:P15-current-bound`, `eq:P15-current-bound`** — the estimate half of
`current_bound_aux`, which is where its proof and its provenance are documented.

    ‖∂_t ρ(t)‖_{H^q_x} ≤ C₁(d)·2K_Eε₀ ,    C₁(d) = √d·C_q(d) ,

uniformly in `t ≥ 0`. **`rem:P15-bounded-not-decaying`: this is a uniform bound, not decay**, and
it is the reason `thm:P15-damping`'s rate is `⟨t⟩^{-2b/3}` and not `⟨t⟩^{-b}`. -/
theorem current_bound (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {q : ℝ} (hq : qAdmissible P q) {qsup : ℕ} (hqsup : d < 2 * qsup)
    (hqm : qsup + 1 ≤ mrange) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (∑' k : {k : LatticeVec d // k ≠ 0},
        (latticeBracket k.1 ^ q * ‖SD.dtTrace t k.1‖) ^ 2)
      ≤ currentSupConst d qsup * (2 * KEner * eps0) :=
  (current_bound_aux SD hq hqsup hqm ht).2

/-! ## Item 38 — `thm:P15-damping` -/

/-- **The constant of `eq:P15-damping-concl`.**

`C_damp = (1 + C_W·2^{γ_W/2})·(64·C₁·K_E·K_ρ²)^{1/3}` — the source's constant with the honest
`2^{γ_W/2}` of the punctured-lattice potential comparison in place of the bare `1 + C_W`. -/
noncomputable def dampConst (d qsup : ℕ) (C_W gamma KRho KEner : ℝ) : ℝ :=
  (1 + C_W * 2 ^ (gamma / 2))
    * (64 * currentSupConst d qsup * KEner * KRho ^ 2) ^ ((1 : ℝ) / 3)

/-- **`thm:P15-damping`, `eq:P15-damping-concl`.**

    ‖ρ(t)‖_{H^q_x} + ‖E(t)‖_{H^{q+1}_x} ≤ C_damp · ε₀ · ⟨t⟩^{-2b/3}     for every t ≥ 0 .

Steps 1–3 of the module docstring: the two weight comparisons, the Lipschitz hypothesis `hlip`
(which is `current_bound` integrated in time — see the module docstring's second divergence), and
`FunctionSpaces.lipschitz_tail_decay`.

**Rate divergence.** `⟨t⟩^{-2b/3}` is the fixed rate the fixed data determine, in place of the
source's first-pass `⟨t⟩^{-b+θ}` for arbitrarily small `θ`. The loss is the price of a bounded
rather than decaying bound on `∂_tρ` (`rem:P15-bounded-not-decaying`); the theorem is
unconditional on any hypothesis about the data, and `b > 6` still leaves more than four powers of
polynomial decay. -/
theorem damping (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {q : ℝ} (hq : qAdmissible P q) {qsup : ℕ}
    (hM0 : 0 ≤ 2 * currentSupConst d qsup * KEner * eps0)
    (hlip : ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' →
      |bareDensityHNorm q (SD.f t 0) t - bareDensityHNorm q (SD.f t' 0) t'|
        ≤ (2 * currentSupConst d qsup * KEner * eps0) * |t - t'|)
    (hsum : ∀ s : ℝ, Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      (latticeBracket k.1 ^ q * ‖bareTrace (SD.f s 0) s k.1‖) ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    bareDensityHNorm q (SD.f t 0) t + bareFieldHNorm q W (SD.f t 0) t
      ≤ dampConst d qsup C_W gamma KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3) := by
  classical
  set A : ℝ := 2 * KRho * eps0 with hAdef
  set M : ℝ := 2 * currentSupConst d qsup * KEner * eps0 with hMdef
  set hfun : ℝ → ℝ := fun s => bareDensityHNorm q (SD.f s 0) s with hhdef
  have hb0 : (0 : ℝ) < P.b := by have := P.hb; linarith
  have hnn : ∀ s : ℝ, 0 ≤ hfun s := fun s => bareDensityHNorm_nonneg _ _ _
  -- Step 1: the density norm is dominated by the streaming density norm, at every time
  have hstep1 : ∀ s : ℝ, hfun s ≤ streamDensityNorm P (SD.f s 0) s := fun s =>
    bareDensityHNorm_le_streamDensityNorm P hq.nonneg hq.le_sigma _ _ (SD.hstream s)
  -- Step 2: the weighted `L²_τ` bound, transported from `rhoTail`
  have hint : (∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + τ ^ 2) ^ P.b * hfun τ ^ 2))
      ≤ ENNReal.ofReal (A ^ 2) := by
    refine le_trans (lintegral_mono fun τ => ?_) (SD.rhoTail 0 le_rfl)
    refine ENNReal.ofReal_le_ofReal ?_
    have hjb : jbr τ ^ (2 * P.b) = (1 + τ ^ 2) ^ P.b := by
      rw [jbr_rpow_eq_one_add_sq_rpow]
      congr 1
      ring
    rw [hjb]
    have hw0 : (0 : ℝ) ≤ (1 + τ ^ 2) ^ P.b := Real.rpow_nonneg (by positivity) _
    have h1 := hstep1 τ
    have h2 := hnn τ
    have hsq : hfun τ ^ 2 ≤ streamDensityNorm P (SD.f τ 0) τ ^ 2 :=
      pow_le_pow_left₀ h2 h1 2
    exact mul_le_mul_of_nonneg_left hsq hw0
  -- Step 3: `lem:P15-lip-decay`
  have hdecay := FunctionSpaces.lipschitz_tail_decay (h := hfun) (M := M) (A := A)
    (b := P.b) hb0 hM0 hnn hlip hint ht
  -- the rate, and the constant
  have hrate : (1 + t ^ 2) ^ (-P.b / 3) = jbr t ^ (-2 * P.b / 3) := by
    rw [jbr_rpow_eq_one_add_sq_rpow]
    congr 1
    ring
  have hC1 : (0 : ℝ) ≤ 64 * currentSupConst d qsup * KEner * KRho ^ 2 := by
    have h1 : (0 : ℝ) ≤ currentSupConst d qsup := currentSupConst_nonneg d qsup
    have h2 : (0 : ℝ) ≤ KEner := SD.hKEner
    positivity
  have hconst : (8 * M * A ^ 2) ^ ((1 : ℝ) / 3)
      = (64 * currentSupConst d qsup * KEner * KRho ^ 2) ^ ((1 : ℝ) / 3) * eps0 := by
    have h0 : (0 : ℝ) ≤ eps0 := SD.heps0
    have hprod : 8 * M * A ^ 2
        = (64 * currentSupConst d qsup * KEner * KRho ^ 2) * eps0 ^ 3 := by
      rw [hMdef, hAdef]; ring
    rw [hprod, Real.mul_rpow hC1 (by positivity)]
    congr 1
    rw [← Real.rpow_natCast eps0 3, ← Real.rpow_mul h0]
    norm_num
  have hfield := bareFieldHNorm_le_mul_bareDensityHNorm SD.hCW SD.hgamma SD.hW
    (SD.f t 0) t (hsum t)
  have hc0 : (0 : ℝ) ≤ 1 + C_W * 2 ^ (gamma / 2) := by
    have h1 : (0 : ℝ) < 2 ^ (gamma / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 := SD.hCW
    positivity
  have hdecay' : bareDensityHNorm q (SD.f t 0) t
      ≤ (8 * M * A ^ 2) ^ ((1 : ℝ) / 3) * (1 + t ^ 2) ^ (-P.b / 3) := hdecay
  calc bareDensityHNorm q (SD.f t 0) t + bareFieldHNorm q W (SD.f t 0) t
      ≤ bareDensityHNorm q (SD.f t 0) t
          + C_W * 2 ^ (gamma / 2) * bareDensityHNorm q (SD.f t 0) t := by linarith [hfield]
    _ = (1 + C_W * 2 ^ (gamma / 2)) * bareDensityHNorm q (SD.f t 0) t := by ring
    _ ≤ (1 + C_W * 2 ^ (gamma / 2)) * ((8 * M * A ^ 2) ^ ((1 : ℝ) / 3)
          * (1 + t ^ 2) ^ (-P.b / 3)) := mul_le_mul_of_nonneg_left hdecay' hc0
    _ = dampConst d qsup C_W gamma KRho KEner * eps0 * jbr t ^ (-2 * P.b / 3) := by
        rw [hconst, hrate, dampConst]; ring

end Limit

end LandauDamping
