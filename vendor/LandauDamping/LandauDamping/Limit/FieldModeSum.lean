import LandauDamping.Limit.FieldUniform
import LandauDamping.Limit.Classes
import LandauDamping.Base.GevreySymbol.MomentSup

/-!
# `lem:P15-field` Steps 1–3 — the ε-uniform mode sum

The quantitative half of the packet's central field bound:

    ∑_{k} ⟨k⟩^N ‖Ê[u](t,k)_j‖ ≤ C_{N,P} · ∑_{|α| ≤ q} ‖⟨∇_z,∇_v⟩^P (v^α u)‖_{L²} ,

with `C_{N,P} = fieldSumConst d q N P C_W γ_W` depending on `(d,q,N,P,C_W,γ_W)` and on **nothing
else** — not on `t`, not on `ε`, not on the horizon. Composed with `lem:P15-field` Step 4
(`phaseSupSobolevNorm_barePullbackField_le`) this is `eq:P15-field-concl`.

## The source's Step 2, and why the Lean hypothesis is a moment family

`lem:P15-field`'s Step 2 reads: "since `p = d/2+1 > d/2`, the Sobolev embedding
`H^p(ℝ^d) ↪ L^∞(ℝ^d)` gives `|û_k(η₀)| ≤ C_Sob‖û_k‖_{H^p_η} = C_Sob√(c_k)`", with
`c_k := ∫⟨η⟩^{2p}|û_k(η)|²dη`.

**The identification `‖û_k‖_{H^p_η} = √(c_k)` is not correct**, and the gap is not cosmetic: the
Sobolev embedding into `L^∞` controls a supremum by the `L²` norms of the function's **η-
derivatives**, whereas `c_k` is an `L²` norm of the function itself against an η-**weight**. A
weighted `L²` bound controls no supremum at all (a tall narrow spike has small weighted `L²` norm
and large sup), so the hypothesis `eq:P15-field-hyp` alone does not give Step 2.

The repair is the one the packet already carries everywhere else: `∂_η^α û_k = i^{|α|}(v^α u)^_k`,
so the `H^q_η` norm of `û_k` **is** the joint `L²` norm of the velocity moments `v^α u`, `|α| ≤ q`
— which is exactly what `𝓔_t` sums over and what `IsVelocityMomentFamily` names. The Lean
statement therefore hypothesizes the joint Sobolev bound for **every** member of the moment family
up to order `q`, not only for `α = 0`. In the applications (`cor:P15-field-appl`) that is free:
`𝓔_t` already carries all of `|α| ≤ ⌊m⌋`.

Two consequences, both recorded on the module page: the Lean hypothesis is strictly stronger than
the source's, and the finiteness condition is correspondingly **weaker** — `d/2 < P + γ_W − N`
rather than the source's `N + d + 1 − γ_W < P`, because the moment reading spends no `p` in the
`k`-exponent.

## Interval and regime

Every `t ∈ ℝ` and every `j`, with no horizon and no regularization parameter anywhere in the
statement. The trace is evaluated at the moving point `η = t·k`, which is legitimate because
`fiber_sup_le_moment_sum` is pointwise in `η` rather than an `sSup`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-! ## Two elementary summability facts -/

/-- A finite sum of summable real families is summable. Stated locally because the ambient type of
Mathlib's `summable_sum` is not determined by a bare application here. -/
theorem summable_finsetSum {ι κ : Type*} {F : ι → κ → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Summable (F i)) : Summable (fun k => ∑ i ∈ s, F i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
      have hall : ∀ j ∈ s, Summable (F j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
      have hi : Summable (F i) := h i (Finset.mem_insert_self i s)
      have := hi.add (ih hall)
      simpa only [Finset.sum_insert his] using this

/-! ## The Gevrey-free slice of the symbol weight

At `μ = 0` and `s = 0` the Sobolev–Gevrey weight collapses to the bare Sobolev weight, which is
what lets `fiber_sup_le_moment_sum` — stated for `sobolevGevreyWeight r μ p` — be read at
`⟨k,η⟩^P`. -/

theorem sobolevGevreyWeight_zero_zero (Pw : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight Pw 0 0 k η = sobolevWeight Pw k η := by
  rw [sobolevGevreyWeight, sobolevWeight_apply, zero_mul, Real.exp_zero, mul_one]

/-! ## The per-mode fibre `L²` mass -/

/-- `s_α(k) := ‖⟨k,·⟩^P a_α(k,·)‖_{L²_η}`, the quantity `fiber_sup_le_moment_sum` produces. -/
noncomputable def fibreSq (Pw : ℝ) (b : MixedCoeffField d d) (k : LatticeVec d) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d), (sobolevWeight Pw k ξ * ‖b k ξ‖) ^ 2

theorem fibreSq_nonneg (Pw : ℝ) (b : MixedCoeffField d d) (k : LatticeVec d) :
    0 ≤ fibreSq Pw b k :=
  integral_nonneg fun ξ => by positivity

/-- The `ℝ≥0∞` fibre of `weightedCoeffSq` is `ENNReal.ofReal` of the real fibre, once the fibre is
integrable. -/
theorem lintegral_fibre_eq (Pw : ℝ) (b : MixedCoeffField d d) (k : LatticeVec d)
    (hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevWeight Pw k ξ * ‖b k ξ‖) ^ 2)) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevWeight Pw k η) ^ 2 * ‖mixedCoeffUncurry b (k, η)‖ₑ ^ 2)
      = ENNReal.ofReal (fibreSq Pw b k) := by
  rw [fibreSq, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun ξ => by positivity)]
  refine lintegral_congr fun η => ?_
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (sobolevWeight_pos Pw k η).le, ← ENNReal.ofReal_mul (sq_nonneg _),
    mul_pow]
  rfl

/-- The `k`-sum of the real fibres **is** `weightedCoeffSq`'s real value, and it is summable. -/
theorem summable_fibreSq_and_tsum (Pw : ℝ) (b : MixedCoeffField d d)
    (hint : ∀ k : LatticeVec d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevWeight Pw k ξ * ‖b k ξ‖) ^ 2))
    (hfin : weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry b) ≠ ⊤) :
    Summable (fun k : LatticeVec d => fibreSq Pw b k)
      ∧ ∑' k : LatticeVec d, fibreSq Pw b k
          = (weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry b)).toReal := by
  set F : LatticeVec d → ℝ≥0∞ := fun k => ∫⁻ η : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (sobolevWeight Pw k η) ^ 2 * ‖mixedCoeffUncurry b (k, η)‖ₑ ^ 2 with hF
  have hFeq : ∀ k, F k = ENNReal.ofReal (fibreSq Pw b k) := fun k =>
    lintegral_fibre_eq Pw b k (hint k)
  have hsumF : ∑' k : LatticeVec d, F k
      = weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry b) := rfl
  have htop : ∑' k : LatticeVec d, F k ≠ ⊤ := by rw [hsumF]; exact hfin
  have hFtop : ∀ k, F k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top htop (ENNReal.le_tsum k)
  have hsumm : Summable fun k : LatticeVec d => (F k).toReal := ENNReal.summable_toReal htop
  have htoReal : ∀ k, (F k).toReal = fibreSq Pw b k := by
    intro k
    rw [hFeq k, ENNReal.toReal_ofReal (fibreSq_nonneg Pw b k)]
  constructor
  · simpa only [htoReal] using hsumm
  · rw [← hsumF, ENNReal.tsum_toReal_eq hFtop]
    exact (tsum_congr htoReal).symm

/-! ## `lem:P15-field` Step 2 — the pointwise trace bound at the moving point -/

/-- **`lem:P15-field` Step 2**, the pointwise trace bound at the moving point `η = t·k`:

    ⟨k⟩^{P}·‖â₀(k, tk)‖ ≤ C_sup(d,q,P)·∑_{|α| ≤ q} √(fibre L² mass of a_α at k) .

`fiber_sup_le_moment_sum` at `mu = 0`, `p = 0`, `r = Pw`, prefixed by `⟨k⟩ ≤ ⟨k, tk⟩` (which is
where `hPw : 0 ≤ Pw` is spent, and the only place it is spent).

This is the `htrace` slot of `bareFieldCoeff_mode_sum_le_of_trace` at the **bare** datum `b = a 0`.
It is exported rather than left inline because three consumers need it undivided: the landed
`bareFieldCoeff_mode_sum_le` below, the `ℓ²`-in-`k` route of `eq:P15a-aniso-Hq0`
(`Limit/CauchyRepair/FieldXlow.lean`), and the regularized trace bound
`Limit.trace_bound_Jeps` (`Limit/RegFieldModeSum.lean`), which upgrades it from `η = t·k` to every
`η` and then averages against `Θ_ε`.

Regime: every `Pw ≥ 0`, every `t ∈ ℝ`, every `k`; no horizon, no regularization, no sign condition
on `t`.

⚠ **`hvel` is the naming equation on the retained range only** — spelled out here because this
module sits below `Limit/Profile/Solution.lean`, but it is definitionally
`Limit.IsVelocityMomentFamilyOn (multiIndexLeDeg d q) a`, and that is how callers pass it.
Widened from the full `IsVelocityMomentFamily` on 2026-09-06
(`MATH-R9-limit-class-membership` item (b1)): the difference of two members of a finite-regularity
class names its moments only on the retained range, so the full predicate is not available there.
It is also all `FieldTrace.fiber_sup_le_moment_sum_on` reads. A caller holding the full predicate
supplies `Limit.isVelocityMomentFamilyOn_of_full _ h`; the conclusion is unchanged. -/
theorem bracket_rpow_mul_norm_bareTrace_le
    {q : ℕ} (hq : d < 2 * q) {Pw : ℝ} (hPw : 0 ≤ Pw)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ α ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ))
        = fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ))
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight Pw 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (t : ℝ) (k : LatticeVec d) :
    latticeBracket k ^ Pw * ‖bareTrace (a 0) t k‖
      ≤ Csup d q 0 0 Pw * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq Pw (a α) k) := by
  have hfib := fiber_sup_le_moment_sum_on q hq (le_refl (0 : ℝ)) (zero_le_one) a
    (fun α hα k' => hvel α hα k') hreg k (hL2 k) (t • latticeToEuclidean k)
  simp only [sobolevGevreyWeight_zero_zero] at hfib
  have hleft : latticeBracket k ^ Pw * ‖bareTrace (a 0) t k‖
      ≤ sobolevWeight Pw k (t • latticeToEuclidean k) * ‖bareTrace (a 0) t k‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    -- `⟨k⟩ ≤ ⟨k, tk⟩`, then raise to the nonnegative power `P`
    have hlbm : latticeBracket k ≤ mixedBracket k (t • latticeToEuclidean k) := by
      rw [latticeBracket_eq_sqrt]
      simp only [mixedBracket]
      exact Real.sqrt_le_sqrt
        (by nlinarith [sq_nonneg ‖(t • latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖])
    exact Real.rpow_le_rpow (latticeBracket_nonneg k) hlbm hPw
  exact le_trans hleft hfib

/-- **`lem:P15-field`, Steps 1–3, at an arbitrary trace.** The `⟨k⟩^N`-weighted mode sum of the
bare field coefficient of an arbitrary coefficient field `b`, bounded by the joint Sobolev norm of
a velocity-moment family `a` — with the link between the two supplied as the hypothesis `htrace`
rather than derived from `b = a 0`.

**Why the generalization.** `bareFieldCoeff_mode_sum_le` (below, the landed statement) proves
`htrace` internally at `b := a 0` from `fiber_sup_le_moment_sum`, and everything after that step —
the symbol bound, the `ℓ²` Cauchy–Schwarz in `k`, the lattice series — is about `W`, `k` and the
right-hand sum only. Promoting the step to a hypothesis therefore costs no proof line and buys the
*regularized* field: `Limit.trace_bound_Jeps` (`Limit/RegFieldModeSum.lean`) discharges `htrace` at
`b := Jeps ε (a 0)` **with the same constant and no `ε`**, because `Θ_ε ≥ 0` has unit mass and
`|Π_ε| ≤ 1`, so the heat average and the mode cutoff cost nothing. `hvel` and `hreg` are consumed
entirely by that step and are absent here.

`hL2` is the fibrewise `L²` hypothesis and `hfin` the finiteness that makes the `ℝ≥0∞`-to-`ℝ`
passage in `sobolevNormQ` lossless; both are about `a`, not about `b`.

## Interval and regime

Every `t ∈ ℝ`, every component `j`, every real `Pw` and every `γ_W ≥ 1`, with the sharp strict
lattice condition `d/2 < Pw + γ_W − N`. No horizon, no regularization parameter, no sign condition
on `t`. The landed statement's `hPw : 0 ≤ Pw` is **not** carried: it is spent entirely on
`⟨k⟩ ≤ ⟨k, tk⟩` inside the trace step, which is now the caller's obligation. -/
theorem bareFieldCoeff_mode_sum_le_of_trace
    {q N : ℕ} (hq : d < 2 * q) {Pw C_W gamma : ℝ}
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hsum : (d : ℝ) / 2 < Pw + gamma - (N : ℝ))
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d) (b : MixedCoeffField d d)
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d q,
      weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (t : ℝ) (j : Fin d)
    (htrace : ∀ k : LatticeVec d, latticeBracket k ^ Pw * ‖bareTrace b t k‖
      ≤ Csup d q 0 0 Pw * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq Pw (a α) k)) :
    Summable (fun k : LatticeVec d =>
        latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W b t k j‖)
      ∧ ∑' k : LatticeVec d, latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W b t k j‖
          ≤ fieldSumConst d q N Pw C_W gamma
              * ∑ α ∈ multiIndexLeDeg d q, sobolevNormQ Pw (mixedCoeffUncurry (a α)) := by
  classical
  have hgam0 : (0 : ℝ) ≤ gamma := by linarith
  set r : ℝ := Pw + gamma - (N : ℝ) with hrdef
  have hrq : (d : ℝ) / 2 < r := hsum
  set C : ℝ := C_W * 2 ^ (gamma / 2) * Csup d q 0 0 Pw with hCdef
  have hCsup0 : 0 < Csup d q 0 0 Pw := Csup_pos d q hq 0 0 Pw
  have hC0 : 0 ≤ C := by
    have h2 : (0 : ℝ) < 2 ^ (gamma / 2) := Real.rpow_pos_of_pos (by norm_num) _
    rw [hCdef]; positivity
  -- the fibre `L²` masses, and the two facts about them
  set Sk : LatticeVec d → ℝ :=
    fun k => ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq Pw (a α) k) with hSkdef
  have hSk0 : ∀ k, 0 ≤ Sk k := fun k =>
    Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  have hint : ∀ α ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevWeight Pw k ξ * ‖a α k ξ‖) ^ 2) := by
    intro α hα k
    simpa only [sobolevGevreyWeight_zero_zero] using hL2 k α hα
  -- Step 2: the pointwise trace bound at the moving point `η = t·k`, hypothesized
  have hstep2 : ∀ k : LatticeVec d,
      latticeBracket k ^ Pw * ‖bareTrace b t k‖ ≤ Csup d q 0 0 Pw * Sk k := htrace
  -- Step 3: the symbol, and the assembled `⟨k⟩^{P+γ}` bound
  have hstep3 : ∀ k : LatticeVec d,
      latticeBracket k ^ (Pw + gamma) * ‖bareFieldCoeff W b t k j‖ ≤ C * Sk k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [bareFieldCoeff_zero]
      simp only [Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg hC0 (hSk0 0)
    · have hbpos : (0 : ℝ) < latticeBracket k :=
        lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
      have hnpos : (0 : ℝ) < latticeNorm k := latticeNorm_pos hk
      -- the symbol factor
      have hsym : |(k j : ℝ)| * ‖W k‖ ≤ C_W * 2 ^ (gamma / 2) * latticeBracket k ^ (-gamma) := by
        have h1 : |(k j : ℝ)| ≤ latticeNorm k := abs_intCast_le_latticeNorm k j
        have h2 : ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)) := hW k hk
        have hx : latticeNorm k * latticeNorm k ^ (-(1 + gamma))
            = latticeNorm k ^ (-gamma) := by
          nth_rewrite 1 [show latticeNorm k = latticeNorm k ^ (1 : ℝ) from
            (Real.rpow_one _).symm]
          rw [← Real.rpow_add hnpos]
          congr 1
          ring
        have h3 : latticeNorm k * (C_W * latticeNorm k ^ (-(1 + gamma)))
            = C_W * latticeNorm k ^ (-gamma) := by
          calc latticeNorm k * (C_W * latticeNorm k ^ (-(1 + gamma)))
              = C_W * (latticeNorm k * latticeNorm k ^ (-(1 + gamma))) := by ring
            _ = C_W * latticeNorm k ^ (-gamma) := by rw [hx]
        calc |(k j : ℝ)| * ‖W k‖
            ≤ latticeNorm k * (C_W * latticeNorm k ^ (-(1 + gamma))) :=
              mul_le_mul h1 h2 (norm_nonneg _) (latticeNorm_nonneg k)
          _ = C_W * latticeNorm k ^ (-gamma) := h3
          _ ≤ C_W * (2 ^ (gamma / 2) * latticeBracket k ^ (-gamma)) :=
              mul_le_mul_of_nonneg_left (latticeNorm_rpow_neg_le hk hgam0) hCW.le
          _ = C_W * 2 ^ (gamma / 2) * latticeBracket k ^ (-gamma) := by ring
      have hexp : latticeBracket k ^ (Pw + gamma) * latticeBracket k ^ (-gamma)
          = latticeBracket k ^ Pw := by
        rw [← Real.rpow_add hbpos]; ring_nf
      calc latticeBracket k ^ (Pw + gamma) * ‖bareFieldCoeff W b t k j‖
          = latticeBracket k ^ (Pw + gamma)
              * (|(k j : ℝ)| * ‖W k‖ * ‖bareTrace b t k‖) := by
            rw [norm_bareFieldCoeff]
        _ ≤ latticeBracket k ^ (Pw + gamma)
              * ((C_W * 2 ^ (gamma / 2) * latticeBracket k ^ (-gamma))
                  * ‖bareTrace b t k‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hbpos.le _)
            exact mul_le_mul_of_nonneg_right hsym (norm_nonneg _)
        _ = (C_W * 2 ^ (gamma / 2))
              * (latticeBracket k ^ Pw * ‖bareTrace b t k‖) := by
            rw [← hexp]; ring
        _ ≤ (C_W * 2 ^ (gamma / 2)) * (Csup d q 0 0 Pw * Sk k) := by
            refine mul_le_mul_of_nonneg_left (hstep2 k) ?_
            have h2 : (0 : ℝ) < 2 ^ (gamma / 2) := Real.rpow_pos_of_pos (by norm_num) _
            positivity
        _ = C * Sk k := by rw [hCdef]; ring
  -- Step 4: the Cauchy--Schwarz factorisation `⟨k⟩^N = ⟨k⟩^{-r}·⟨k⟩^{P+γ}`
  set f : LatticeVec d → ℝ := fun k => latticeBracket k ^ (-r) with hfdef
  set g : (Fin d → ℕ) → LatticeVec d → ℝ :=
    fun α k => Real.sqrt (fibreSq Pw (a α) k) with hgdef
  have hf0 : ∀ k, 0 ≤ f k := fun k => Real.rpow_nonneg (latticeBracket_nonneg k) _
  have hg0 : ∀ α k, 0 ≤ g α k := fun α k => Real.sqrt_nonneg _
  have hf2 : Summable fun k : LatticeVec d => f k ^ 2 := by
    have hpt : ∀ k : LatticeVec d, f k ^ 2 = latticeBracket k ^ (-(2 * r)) := by
      intro k
      rw [hfdef, ← Real.rpow_natCast (latticeBracket k ^ (-r)) 2,
        ← Real.rpow_mul (latticeBracket_nonneg k)]
      norm_num
      ring_nf
    simpa only [hpt] using summable_latticeBracket_rpow_neg (d := d) hrq
  have hg2 : ∀ α ∈ multiIndexLeDeg d q, Summable fun k : LatticeVec d => g α k ^ 2 := by
    intro α hα
    have hpt : ∀ k : LatticeVec d, g α k ^ 2 = fibreSq Pw (a α) k := fun k =>
      Real.sq_sqrt (fibreSq_nonneg Pw (a α) k)
    simpa only [hpt] using
      (summable_fibreSq_and_tsum Pw (a α) (hint α hα) (hfin α hα)).1
  have hCS : ∀ α ∈ multiIndexLeDeg d q,
      Summable (fun k : LatticeVec d => |f k * g α k|)
        ∧ ∑' k : LatticeVec d, |f k * g α k|
            ≤ latticeBracketConst d r * sobolevNormQ Pw (mixedCoeffUncurry (a α)) := by
    intro α hα
    obtain ⟨hsum1, hle1⟩ :=
      DiscreteConvolution.tsum_abs_mul_le_sqrt_tsum_sq f (g α) hf2 (hg2 α hα)
    refine ⟨hsum1, le_trans hle1 (le_of_eq ?_)⟩
    have hc1 : Real.sqrt (∑' k : LatticeVec d, f k ^ 2) = latticeBracketConst d r := by
      rw [latticeBracketConst]
      refine congrArg Real.sqrt (tsum_congr fun k => ?_)
      rw [hfdef, ← Real.rpow_natCast (latticeBracket k ^ (-r)) 2,
        ← Real.rpow_mul (latticeBracket_nonneg k)]
      norm_num
      ring_nf
    have hc2 : Real.sqrt (∑' k : LatticeVec d, g α k ^ 2)
        = sobolevNormQ Pw (mixedCoeffUncurry (a α)) := by
      have hpt : ∀ k : LatticeVec d, g α k ^ 2 = fibreSq Pw (a α) k := fun k =>
        Real.sq_sqrt (fibreSq_nonneg Pw (a α) k)
      rw [tsum_congr hpt, (summable_fibreSq_and_tsum Pw (a α) (hint α hα) (hfin α hα)).2]
      rfl
    rw [hc1, hc2]
  -- the pointwise majorant, and summability of the left-hand side
  have hmaj : ∀ k : LatticeVec d,
      latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W b t k j‖
        ≤ C * ∑ α ∈ multiIndexLeDeg d q, |f k * g α k| := by
    intro k
    have hbpos : (0 : ℝ) < latticeBracket k :=
      lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
    have hsplit : latticeBracket k ^ (N : ℝ)
        = latticeBracket k ^ (-r) * latticeBracket k ^ (Pw + gamma) := by
      rw [← Real.rpow_add hbpos, hrdef]; ring_nf
    have hfin1 : latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W b t k j‖
        ≤ latticeBracket k ^ (-r) * (C * Sk k) := by
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep3 k) (Real.rpow_nonneg hbpos.le _)
    refine le_trans hfin1 (le_of_eq ?_)
    have habs : ∀ α : Fin d → ℕ,
        |f k * g α k| = latticeBracket k ^ (-r) * Real.sqrt (fibreSq Pw (a α) k) := by
      intro α
      rw [hfdef, hgdef]
      exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg k) _)
        (Real.sqrt_nonneg _))
    calc latticeBracket k ^ (-r) * (C * Sk k)
        = C * (latticeBracket k ^ (-r)
            * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq Pw (a α) k)) := by
          rw [show Sk k = ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq Pw (a α) k) from rfl]
          ring
      _ = C * ∑ α ∈ multiIndexLeDeg d q,
            latticeBracket k ^ (-r) * Real.sqrt (fibreSq Pw (a α) k) := by
          rw [Finset.mul_sum]
      _ = C * ∑ α ∈ multiIndexLeDeg d q, |f k * g α k| := by
          congr 1
          exact Finset.sum_congr rfl fun α _ => (habs α).symm
  have hsummsum : Summable fun k : LatticeVec d =>
      ∑ α ∈ multiIndexLeDeg d q, |f k * g α k| := by
    refine summable_finsetSum (F := fun α (k : LatticeVec d) => |f k * g α k|)
      (multiIndexLeDeg d q) ?_
    intro α hα
    exact (hCS α hα).1
  have hmajsumm : Summable fun k : LatticeVec d =>
      C * ∑ α ∈ multiIndexLeDeg d q, |f k * g α k| :=
    hsummsum.mul_left C
  have hlhs0 : ∀ k : LatticeVec d,
      0 ≤ latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W b t k j‖ := fun k =>
    mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg k) _) (norm_nonneg _)
  have hsummL : Summable fun k : LatticeVec d =>
      latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W b t k j‖ :=
    Summable.of_nonneg_of_le hlhs0 hmaj hmajsumm
  refine ⟨hsummL, ?_⟩
  calc ∑' k : LatticeVec d, latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W b t k j‖
      ≤ ∑' k : LatticeVec d, C * ∑ α ∈ multiIndexLeDeg d q, |f k * g α k| :=
        Summable.tsum_le_tsum hmaj hsummL hmajsumm
    _ = C * ∑ α ∈ multiIndexLeDeg d q, ∑' k : LatticeVec d, |f k * g α k| := by
        rw [tsum_mul_left, Summable.tsum_finsetSum (fun α hα => (hCS α hα).1)]
    _ ≤ C * ∑ α ∈ multiIndexLeDeg d q,
          latticeBracketConst d r * sobolevNormQ Pw (mixedCoeffUncurry (a α)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        exact Finset.sum_le_sum fun α hα => (hCS α hα).2
    _ = fieldSumConst d q N Pw C_W gamma
          * ∑ α ∈ multiIndexLeDeg d q, sobolevNormQ Pw (mixedCoeffUncurry (a α)) := by
        rw [fieldSumConst_def, hCdef, hrdef, ← Finset.mul_sum]
        ring

/-- **`lem:P15-field`, Steps 1–3.** The `⟨k⟩^N`-weighted mode sum of the bare field coefficient,
bounded ε-uniformly by the joint Sobolev norm of the velocity-moment family.

`hreg` and `hL2` are the standing regularity and fibrewise `L²` hypotheses that
`fiber_sup_le_moment_sum` needs; `hfin` is the finiteness that makes the `ℝ≥0∞`-to-`ℝ` passage in
`sobolevNormQ` lossless.

Since 2026-08-30 this is the `b := a 0` instance of `bareFieldCoeff_mode_sum_le_of_trace`, whose
`htrace` slot is discharged here by `fiber_sup_le_moment_sum` prefixed by `⟨k⟩ ≤ ⟨k, tk⟩` — the
Step-2 argument that used to sit inside this proof, verbatim and unchanged. **The statement is
untouched**; only the proof moved. -/
theorem bareFieldCoeff_mode_sum_le
    {q N : ℕ} (hq : d < 2 * q) {Pw C_W gamma : ℝ}
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (hPw : 0 ≤ Pw)
    (hsum : (d : ℝ) / 2 < Pw + gamma - (N : ℝ))
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight Pw 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d q,
      weightedCoeffSq (sobolevWeight Pw) (mixedCoeffUncurry (a α)) ≠ ⊤)
    (t : ℝ) (j : Fin d) :
    Summable (fun k : LatticeVec d =>
        latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t k j‖)
      ∧ ∑' k : LatticeVec d, latticeBracket k ^ (N : ℝ) * ‖bareFieldCoeff W (a 0) t k j‖
          ≤ fieldSumConst d q N Pw C_W gamma
              * ∑ α ∈ multiIndexLeDeg d q, sobolevNormQ Pw (mixedCoeffUncurry (a α)) :=
  bareFieldCoeff_mode_sum_le_of_trace hq hCW hgam hsum W hW a (a 0) hL2 hfin t j
    (bracket_rpow_mul_norm_bareTrace_le hq hPw a (fun α _ k => hvel α k) hreg hL2 t)

end Limit

end LandauDamping
