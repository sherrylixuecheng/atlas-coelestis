import Mathlib
import LandauDamping.Base.FieldTrace.Defs
import LandauDamping.Gevrey.Background.Equilibrium.Bounds
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.GevreyTails
import LandauDamping.Limit.FieldUniform

/-!
# R8 Stage 1 — the joint Gevrey weight, and what it buys the reconstruction

The R8 blueprint's first "must be checked, not assumed" item is whether the mixed weight
`mixedBracket` used throughout this project controls the lattice mode `k` and the velocity
frequency `η` **jointly**, or only `η` at each fixed `k` — the answer decides whether continuity
of the reconstruction in `x` (a lattice series) is free or needs its own estimate.

**It is joint, and this module is the record of that.**  `CylinderFourier.mixedBracket` is

    ⟨k, η⟩ = √(1 + |k|² + ‖η‖²)                (`AnalysisBase`, `Multiplier/Bracket.lean:145`)

with `|k| = latticeNorm k` the source's `ℓ²` lattice norm, so a single Gevrey bound
`‖a k η‖ ≤ C e^{-λ⟨k,η⟩^s}` dominates **both** `e^{-(λ/2)⟨k⟩^s}` and `e^{-(λ/2)⟨η⟩^s}` at once
(`HasMixedGevreyDecay.norm_le_split`).  Consequently one hypothesis supplies

* velocity-side integrability of every polynomial moment of every lattice fibre
  (`HasMixedGevreyDecay.integrable_fiber`) — the input `Real.contDiff_fourier` consumes, and hence
  the whole `v`-smoothness of the reconstruction; and
* lattice-side summability of the fibre `L¹` masses (`HasMixedGevreyDecay.summable_fiberMass`) —
  the input the `x`-continuity of the lattice series consumes.

So the `x`-direction needs **no separate estimate**: it is the same bound read in the other slot.

## The Gevrey exponent is `s`, not `1`, and that is forced

`HasMixedGevreyDecay a C lam s` carries the Gevrey order as a parameter, with `0 < s` the only
restriction.  It is stated that way because the analytic endpoint `s = 1` is **not available** at
the object the reconstruction is applied to: `LDParameters` forces `P.s < P.sstar ≤ 1` strictly
(`hs`, `hsstar`), so the project's own Gevrey weight `e^{λ(t)⟨k,η⟩^{P.s}}` — and hence the
pointwise bound `EpsilonLimitSetup.norm_limitCoeffRep_gevrey_le` extracted from it — is
sub-exponential, never exponential.  The `s`-exponent tail facts this needs are
`ClassicalReconstruction/GevreyTails.lean`; the `s = 1` facts below
(`summable_exp_neg_mul_latticeNorm`, `integrable_pow_norm_mul_exp_neg_mul_jbr`) are retained as the
analytic endpoint of record, the first of them being strictly sharper than its `s = 1` sibling
there (it is at `|k|`, not at `⟨k⟩`).

The two `s = 1` facts are new here and neither is in Mathlib:

* `summable_exp_neg_mul_latticeNorm` — `∑_{k ∈ ℤ^d} e^{-c|k|} < ∞`.  The landed lattice sums of
  this repo (`FieldBound/LatticeSummability.lean`) are all **Gaussian** in `|k|`, which is the
  wrong direction for a comparison, so this is genuinely new; the proof is the same `Fin.consEquiv`
  induction, run against `∑ⱼ|kⱼ| ≤ d|k|` instead of `|k|² = ∑ⱼkⱼ²`.
* `integrable_pow_norm_mul_exp_neg_mul_jbr` — `∫ ‖η‖ⁿ e^{-c⟨η⟩} dη < ∞`, by
  `Real.pow_div_factorial_le_exp` against half the exponent, on top of the landed
  `Background.integrable_exp_neg_mul_jbr`.

**Scope note.**  This module states the decay as a *hypothesis class*; it is discharged at the
landed `ε`-limit in `ClassicalReconstruction.lean`
(`EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep`), which is what closed the deferral register
entry `MATH-R8-limitCoeffRep-pointwise-decay`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace MeasureTheory PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## `∑_{k ∈ ℤ^d} e^{-c|k|} < ∞` -/

/-- The one-dimensional two-sided exponential `n ↦ e^{-c|n|}` is summable over `ℤ`, for `c > 0`.

`summable_int_iff_summable_nat_and_neg` splits the lattice into its two halves; on each half the
summand is `e^{-c·n}` with `n : ℕ`, which is `Real.summable_exp_nat_mul_of_ge`. -/
theorem summable_exp_neg_mul_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * |(n : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * |(n : ℝ)|)) := by
    refine Real.summable_exp_nat_mul_of_ge (by linarith : -c < 0) (fun i => ?_)
    exact le_of_eq (abs_of_nonneg (Nat.cast_nonneg i)).symm
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact hnat.congr (fun n => by rw [Int.cast_natCast])
  · refine hnat.congr (fun n => ?_)
    congr 1
    rw [Int.cast_neg, Int.cast_natCast, abs_neg]

/-- The lattice exponential of the `ℓ¹` norm, `k ↦ e^{-c∑ⱼ|kⱼ|}`, is summable over `ℤ^d`.

Induction on `d`, reindexing along `(Fin (d+1) → ℤ) ≃ ℤ × (Fin d → ℤ)`: the exponent is a sum,
hence the summand a product, and `Summable.mul_of_nonneg` applies.  Same skeleton as the landed
Gaussian `summable_exp_neg_mul_sumSq`, run against the `ℓ¹` exponent. -/
theorem summable_exp_neg_mul_sumAbs {c : ℝ} (hc : 0 < c) (d : ℕ) :
    Summable (fun k : Fin d → ℤ => Real.exp (-c * ∑ j : Fin d, |(k j : ℝ)|)) := by
  induction d with
  | zero =>
    haveI : Subsingleton (Fin 0 → ℤ) := ⟨fun a b => funext fun i => i.elim0⟩
    exact Summable.of_finite
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).summable_iff]
    refine (Summable.mul_of_nonneg (summable_exp_neg_mul_abs_int hc) ih
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr (fun p => ?_)
    simp only [Function.comp_apply, Fin.consEquiv_apply]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, Real.exp_add]

/-- Each lattice coordinate is dominated by the `ℓ²` lattice norm. -/
theorem abs_coord_le_latticeNorm (k : LatticeVec d) (j : Fin d) :
    |(k j : ℝ)| ≤ latticeNorm k := by
  have hsingle : ((k j : ℝ)) ^ 2 ≤ ∑ i, ((k i : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin d => ((k i : ℝ)) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  have hsq : ((k j : ℝ)) ^ 2 ≤ latticeNorm k ^ 2 := by
    rw [latticeNorm_sq]; exact hsingle
  calc |(k j : ℝ)| = Real.sqrt (((k j : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (latticeNorm k ^ 2) := Real.sqrt_le_sqrt hsq
    _ = latticeNorm k := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (latticeNorm_nonneg k)]

/-- The `ℓ¹` lattice norm is at most `d` times the `ℓ²` one — the crude "max dominates the
average" bound, which is all the summability comparison needs. -/
theorem sumAbs_le_dim_mul_latticeNorm (k : LatticeVec d) :
    (∑ j : Fin d, |(k j : ℝ)|) ≤ (d : ℝ) * latticeNorm k := by
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin d))
    (fun j => |(k j : ℝ)|) (latticeNorm k) (fun j _ => abs_coord_le_latticeNorm k j)
  simpa [Finset.card_univ, nsmul_eq_mul] using h

/-- **`∑_{k ∈ ℤ^d} e^{-c|k|} < ∞` for `c > 0`.**

Absent from Mathlib and from this repo, whose landed lattice sums
(`FieldBound.summable_exp_neg_mul_latticeNormSq`) are Gaussian in `|k|` and therefore give no
comparison in the direction needed here.  Proved by comparison with the `ℓ¹` exponential through
`sumAbs_le_dim_mul_latticeNorm`. -/
theorem summable_exp_neg_mul_latticeNorm {c : ℝ} (hc : 0 < c) :
    Summable (fun k : LatticeVec d => Real.exp (-(c * latticeNorm k))) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    haveI : Subsingleton (Fin 0 → ℤ) := ⟨fun a b => funext fun i => i.elim0⟩
    exact Summable.of_finite
  · have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hcd : 0 < c / (d : ℝ) := by positivity
    refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_)
      (summable_exp_neg_mul_sumAbs (d := d) hcd)
    have hle : (c / (d : ℝ)) * (∑ j : Fin d, |(k j : ℝ)|) ≤ c * latticeNorm k := by
      have h := sumAbs_le_dim_mul_latticeNorm k
      have hmul : (c / (d : ℝ)) * (∑ j : Fin d, |(k j : ℝ)|)
          ≤ (c / (d : ℝ)) * ((d : ℝ) * latticeNorm k) := by
        exact mul_le_mul_of_nonneg_left h hcd.le
      calc (c / (d : ℝ)) * (∑ j : Fin d, |(k j : ℝ)|)
          ≤ (c / (d : ℝ)) * ((d : ℝ) * latticeNorm k) := hmul
        _ = c * latticeNorm k := by field_simp
    exact Real.exp_le_exp.2 (by linarith)

/-! ## `∫ ‖η‖ⁿ e^{-c⟨η⟩} dη < ∞` -/

/-- The elementary polynomial-versus-exponential bound, in the shape the dominated-convergence
argument below wants: `xⁿ e^{-2ax} ≤ (n!/aⁿ) e^{-ax}` for `x ≥ 0` and `a > 0`.

`Real.pow_div_factorial_le_exp` applied at `ax`. -/
theorem pow_mul_exp_neg_two_mul_le {a : ℝ} (ha : 0 < a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n * Real.exp (-(2 * a * x)) ≤ ((Nat.factorial n : ℝ) / a ^ n) * Real.exp (-(a * x)) := by
  have hax : (0 : ℝ) ≤ a * x := by positivity
  have hbase : (a * x) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp (a * x) :=
    Real.pow_div_factorial_le_exp _ hax n
  have hfact : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have han : (0 : ℝ) < a ^ n := by positivity
  have hcancel : Real.exp (a * x) * Real.exp (-(a * x)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hxn : x ^ n ≤ ((Nat.factorial n : ℝ) / a ^ n) * Real.exp (a * x) := by
    have hstep : a ^ n * x ^ n ≤ Real.exp (a * x) * (Nat.factorial n : ℝ) := by
      have h1 := (div_le_iff₀ hfact).1 hbase
      rw [mul_pow] at h1
      exact h1
    rw [div_mul_eq_mul_div, le_div_iff₀ han]
    calc x ^ n * a ^ n = a ^ n * x ^ n := by ring
      _ ≤ Real.exp (a * x) * (Nat.factorial n : ℝ) := hstep
      _ = (Nat.factorial n : ℝ) * Real.exp (a * x) := by ring
  have hexp : Real.exp (-(2 * a * x)) = Real.exp (-(a * x)) * Real.exp (-(a * x)) := by
    rw [← Real.exp_add]
    ring_nf
  calc x ^ n * Real.exp (-(2 * a * x))
      = x ^ n * (Real.exp (-(a * x)) * Real.exp (-(a * x))) := by rw [hexp]
    _ ≤ (((Nat.factorial n : ℝ) / a ^ n) * Real.exp (a * x)) *
          (Real.exp (-(a * x)) * Real.exp (-(a * x))) :=
        mul_le_mul_of_nonneg_right hxn (by positivity)
    _ = ((Nat.factorial n : ℝ) / a ^ n) *
          ((Real.exp (a * x) * Real.exp (-(a * x))) * Real.exp (-(a * x))) := by ring
    _ = ((Nat.factorial n : ℝ) / a ^ n) * Real.exp (-(a * x)) := by
        rw [hcancel, one_mul]

/-- **Every polynomial velocity moment of `e^{-c⟨η⟩}` is integrable on `ℝ^d`.**

The landed `Background.integrable_exp_neg_mul_jbr` is the case `n = 0`; the polynomial factor is
absorbed by halving the exponent, using `pow_mul_exp_neg_two_mul_le` and `‖η‖ ≤ ⟨η⟩`. -/
theorem integrable_pow_norm_mul_exp_neg_mul_jbr {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      ‖eta‖ ^ n * Real.exp (-(c * jbr eta))) volume := by
  have hbase : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-(c / 2) * jbr eta)) volume :=
    Background.integrable_exp_neg_mul_jbr (by positivity)
  have hconst := hbase.const_mul (((Nat.factorial n : ℝ) / (c / 2) ^ n))
  have hmeas : AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
      ‖eta‖ ^ n * Real.exp (-(c * jbr eta))) volume := by
    have h1 : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => ‖eta‖ ^ n) :=
      (continuous_norm).pow n
    have h2 : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => Real.exp (-(c * jbr eta))) := by
      have : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => jbr eta) := by
        unfold jbr
        exact Real.continuous_sqrt.comp (continuous_const.add ((continuous_norm).pow 2))
      exact Real.continuous_exp.comp (this.const_mul c).neg
    exact (h1.mul h2).aestronglyMeasurable
  refine Integrable.mono' hconst hmeas ?_
  filter_upwards with eta
  have hjbr : 0 ≤ jbr eta := (jbr_pos eta).le
  have hnorm : ‖eta‖ ≤ jbr eta := by
    unfold jbr
    have : ‖eta‖ = Real.sqrt (‖eta‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    rw [this]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt (norm_nonneg eta), sq_nonneg ‖eta‖])
  have hkey : jbr eta ^ n * Real.exp (-(2 * (c / 2) * jbr eta))
      ≤ ((Nat.factorial n : ℝ) / (c / 2) ^ n) * Real.exp (-((c / 2) * jbr eta)) :=
    pow_mul_exp_neg_two_mul_le (by positivity) n hjbr
  have hrw : (2 : ℝ) * (c / 2) = c := by ring
  rw [hrw] at hkey
  have hpow : ‖eta‖ ^ n ≤ jbr eta ^ n := pow_le_pow_left₀ (norm_nonneg _) hnorm n
  have hexp_nonneg : (0 : ℝ) ≤ Real.exp (-(c * jbr eta)) := (Real.exp_pos _).le
  have : ‖eta‖ ^ n * Real.exp (-(c * jbr eta)) ≤ jbr eta ^ n * Real.exp (-(c * jbr eta)) := by
    exact mul_le_mul_of_nonneg_right hpow hexp_nonneg
  have hfinal : ‖eta‖ ^ n * Real.exp (-(c * jbr eta))
      ≤ ((Nat.factorial n : ℝ) / (c / 2) ^ n) * Real.exp (-((c / 2) * jbr eta)) := this.trans hkey
  have hnn : (0 : ℝ) ≤ ‖eta‖ ^ n * Real.exp (-(c * jbr eta)) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc ‖eta‖ ^ n * Real.exp (-(c * jbr eta))
      ≤ ((Nat.factorial n : ℝ) / (c / 2) ^ n) * Real.exp (-((c / 2) * jbr eta)) := hfinal
    _ = ((Nat.factorial n : ℝ) / (c / 2) ^ n) * Real.exp (-(c / 2) * jbr eta) := by ring_nf

/-! ## The decay class -/

/-- **The joint Gevrey decay class of a mixed coefficient field.**

`a` decays at rate `lam` and Gevrey order `s` with constant `C` when

    ‖a k η‖ ≤ C · e^{-λ⟨k,η⟩^s}      for every lattice mode `k` and every velocity frequency `η`,

with `⟨k,η⟩ = mixedBracket k η` the project's joint weight.  The order is a parameter and only
`0 < s` is required: the analytic endpoint `s = 1` is a member of the scale, not the scale, and it
is **not** the case at the object this project inverts (`LDParameters` forces `P.s < 1`).

The continuity field is what makes the bound usable as an integrability hypothesis; every fibre of
a continuous coefficient field satisfies it.

Non-vacuity: `a k η := e^{-λ⟨k,η⟩^s}` is a member at every `λ > 0` and `s > 0`
(`hasMixedGevreyDecay_gevreyProfile`), and the landed `ε`-limit representative is a member at
`(λ, s) = (λ(t), P.s)` (`EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep`). -/
structure HasMixedGevreyDecay (a : MixedCoeffField d d) (C lam s : ℝ) : Prop where
  /-- The decay rate is positive. -/
  lam_pos : 0 < lam
  /-- The Gevrey order is positive.  Nothing below needs `s ≤ 1`. -/
  s_pos : 0 < s
  /-- Each lattice fibre is continuous in the velocity frequency.  Automatic for every natural
  member of the class — a fibre of the mixed transform of an `L¹` velocity profile is continuous —
  and it is what makes the lattice series `latticeProfile` measurable in `η`. -/
  fiber_cont : ∀ k : LatticeVec d, Continuous (a k)
  /-- The joint Gevrey bound. -/
  norm_le : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
    ‖a k eta‖ ≤ C * Real.exp (-(lam * mixedBracket k eta ^ s))

namespace HasMixedGevreyDecay

variable {a : MixedCoeffField d d} {C lam s : ℝ}

/-- Each fibre is measurable in the velocity frequency. -/
theorem fiber_meas (h : HasMixedGevreyDecay a C lam s) (k : LatticeVec d) :
    AEStronglyMeasurable (a k) volume :=
  (h.fiber_cont k).aestronglyMeasurable

/-- The decay constant is nonnegative: the bound at any point forces it. -/
theorem const_nonneg (h : HasMixedGevreyDecay a C lam s) : 0 ≤ C := by
  have hb := h.norm_le 0 0
  have hpos : 0 < Real.exp
      (-(lam * mixedBracket (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)) ^ s)) :=
    Real.exp_pos _
  nlinarith [norm_nonneg (a (0 : LatticeVec d) (0 : EuclideanSpace ℝ (Fin d)))]

/-- **The joint weight, split.**  A single `e^{-λ⟨k,η⟩^s}` bound is simultaneously a lattice bound
and a velocity-frequency bound, at half the rate in each slot.

This is the concrete answer to the blueprint's "check, don't assume" item 1: the weight is joint,
so the `x`-direction of the reconstruction costs no separate estimate.  The split survives the
Gevrey exponent because `t ↦ t^s` is monotone on `[0,∞)` for `s ≥ 0`, so `⟨k,η⟩^s` still dominates
`⟨k⟩^s` and `⟨η⟩^s` separately, hence their average. -/
theorem norm_le_split (h : HasMixedGevreyDecay a C lam s) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖a k eta‖
      ≤ C * (Real.exp (-(lam / 2 * latticeBracket k ^ s))
          * Real.exp (-(lam / 2 * jbr eta ^ s))) := by
  have hk : latticeBracket k ^ s ≤ mixedBracket k eta ^ s :=
    Real.rpow_le_rpow (latticeBracket_nonneg k)
      (Background.latticeBracket_le_mixedBracket k eta) h.s_pos.le
  have heta : jbr eta ^ s ≤ mixedBracket k eta ^ s :=
    Real.rpow_le_rpow (jbr_pos eta).le (jbr_le_mixedBracket k eta) h.s_pos.le
  have hsplit : lam / 2 * latticeBracket k ^ s + lam / 2 * jbr eta ^ s
      ≤ lam * mixedBracket k eta ^ s := by
    have h1 : lam / 2 * latticeBracket k ^ s ≤ lam / 2 * mixedBracket k eta ^ s :=
      mul_le_mul_of_nonneg_left hk (by linarith [h.lam_pos])
    have h2 : lam / 2 * jbr eta ^ s ≤ lam / 2 * mixedBracket k eta ^ s :=
      mul_le_mul_of_nonneg_left heta (by linarith [h.lam_pos])
    linarith
  have hexp : Real.exp (-(lam * mixedBracket k eta ^ s))
      ≤ Real.exp (-(lam / 2 * latticeBracket k ^ s)) * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc ‖a k eta‖ ≤ C * Real.exp (-(lam * mixedBracket k eta ^ s)) := h.norm_le k eta
    _ ≤ C * (Real.exp (-(lam / 2 * latticeBracket k ^ s))
          * Real.exp (-(lam / 2 * jbr eta ^ s))) :=
        mul_le_mul_of_nonneg_left hexp h.const_nonneg

/-- **The velocity side.**  Every polynomial velocity moment of every lattice fibre is integrable
— exactly the hypothesis family `Real.contDiff_fourier` consumes, and hence the whole source of
the reconstruction's smoothness in `v`.

`GevreyTails.integrable_pow_norm_mul_exp_neg_mul_jbr_rpow` is what makes this work at `s < 1`. -/
theorem integrable_fiber (h : HasMixedGevreyDecay a C lam s) (k : LatticeVec d) (n : ℕ) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) => ‖eta‖ ^ n * ‖a k eta‖) volume := by
  have hmajor : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (C * Real.exp (-(lam / 2 * latticeBracket k ^ s))) * (‖eta‖ ^ n *
        Real.exp (-(lam / 2 * jbr eta ^ s)))) volume :=
    (integrable_pow_norm_mul_exp_neg_mul_jbr_rpow (d := d)
      (by linarith [h.lam_pos] : (0 : ℝ) < lam / 2) h.s_pos n).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun eta : EuclideanSpace ℝ (Fin d) => ‖eta‖ ^ n * ‖a k eta‖) volume :=
    (((continuous_norm.pow n).aestronglyMeasurable).mul (h.fiber_meas k).norm)
  refine Integrable.mono' hmajor hmeas ?_
  filter_upwards with eta
  have hnn : (0 : ℝ) ≤ ‖eta‖ ^ n * ‖a k eta‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hstep := h.norm_le_split k eta
  calc ‖eta‖ ^ n * ‖a k eta‖
      ≤ ‖eta‖ ^ n * (C * (Real.exp (-(lam / 2 * latticeBracket k ^ s)) *
          Real.exp (-(lam / 2 * jbr eta ^ s)))) := by
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (C * Real.exp (-(lam / 2 * latticeBracket k ^ s))) *
          (‖eta‖ ^ n * Real.exp (-(lam / 2 * jbr eta ^ s))) := by ring

/-- The `n`-th velocity-moment mass of the `k`-th fibre, `∫ ‖η‖ⁿ‖a k η‖ dη`. -/
def fiberMass (a : MixedCoeffField d d) (n : ℕ) (k : LatticeVec d) : ℝ :=
  ∫ eta : EuclideanSpace ℝ (Fin d), ‖eta‖ ^ n * ‖a k eta‖

/-- The scalar majorant of the fibre masses: `C` times the `n`-th moment of the half-rate
velocity profile. -/
def fiberMassConst (C lam s : ℝ) (n : ℕ) (d : ℕ) : ℝ :=
  C * ∫ eta : EuclideanSpace ℝ (Fin d), ‖eta‖ ^ n * Real.exp (-(lam / 2 * jbr eta ^ s))

/-- The fibre masses obey the lattice-Gevrey majorant. -/
theorem fiberMass_le (h : HasMixedGevreyDecay a C lam s) (n : ℕ) (k : LatticeVec d) :
    fiberMass a n k
      ≤ fiberMassConst C lam s n d * Real.exp (-(lam / 2 * latticeBracket k ^ s)) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hint := integrable_pow_norm_mul_exp_neg_mul_jbr_rpow (d := d) hlam2 h.s_pos n
  have hmajor : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (C * Real.exp (-(lam / 2 * latticeBracket k ^ s))) *
        (‖eta‖ ^ n * Real.exp (-(lam / 2 * jbr eta ^ s)))) volume := hint.const_mul _
  have hle := integral_mono (h.integrable_fiber k n) hmajor (fun eta => by
    have hstep := h.norm_le_split k eta
    calc ‖eta‖ ^ n * ‖a k eta‖
        ≤ ‖eta‖ ^ n * (C * (Real.exp (-(lam / 2 * latticeBracket k ^ s)) *
            Real.exp (-(lam / 2 * jbr eta ^ s)))) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (C * Real.exp (-(lam / 2 * latticeBracket k ^ s))) *
            (‖eta‖ ^ n * Real.exp (-(lam / 2 * jbr eta ^ s))) := by ring)
  rw [integral_const_mul] at hle
  have hEq : fiberMassConst C lam s n d * Real.exp (-(lam / 2 * latticeBracket k ^ s))
      = (C * Real.exp (-(lam / 2 * latticeBracket k ^ s))) *
        ∫ eta : EuclideanSpace ℝ (Fin d), ‖eta‖ ^ n * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
    unfold fiberMassConst
    ring
  unfold fiberMass
  rw [hEq]
  exact hle

/-- **The lattice side.**  The fibre `L¹` masses — and every polynomial velocity moment of them —
are summable over the lattice.

This is the second half of the joint-weight answer: no new estimate is needed for the
`x`-direction, only `GevreyTails.summable_exp_neg_mul_latticeBracket_rpow` applied to the *same*
bound. -/
theorem summable_fiberMass (h : HasMixedGevreyDecay a C lam s) (n : ℕ) :
    Summable (fun k : LatticeVec d => fiberMass a n k) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hsum : Summable (fun k : LatticeVec d =>
      fiberMassConst C lam s n d * Real.exp (-(lam / 2 * latticeBracket k ^ s))) :=
    (summable_exp_neg_mul_latticeBracket_rpow (d := d) hlam2 h.s_pos).mul_left _
  have hnn : ∀ k : LatticeVec d, 0 ≤ fiberMass a n k := by
    intro k
    unfold fiberMass
    refine integral_nonneg (fun eta => ?_)
    positivity
  exact Summable.of_nonneg_of_le hnn (fun k => h.fiberMass_le n k) hsum

end HasMixedGevreyDecay

/-! ## Non-vacuity -/

/-- **The class is inhabited, at every rate and every Gevrey order.**  The joint Gevrey profile
itself, `a k η := e^{-λ⟨k,η⟩^s}`, belongs to `HasMixedGevreyDecay _ 1 λ s`.

Kept even though the class is now discharged at the landed `ε`-limit
(`EpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep`): this member exists at **every** `(λ, s)`
with `λ, s > 0`, whereas the `ε`-limit inhabits only the single pair `(λ(t), P.s)`, so the general
statements of `ClassicalReconstruction.lean` remain non-vacuous across the whole parameter
range. -/
theorem hasMixedGevreyDecay_gevreyProfile {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    HasMixedGevreyDecay
      (fun (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) =>
        ((Real.exp (-(lam * mixedBracket k eta ^ s)) : ℝ) : ℂ)) 1 lam s where
  lam_pos := hlam
  s_pos := hs
  fiber_cont := fun k => by
    refine Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_)
    exact (((continuous_mixedBracket k).rpow_const
      (fun eta => Or.inl (mixedBracket_pos k eta).ne')).const_mul lam).neg
  norm_le := fun k eta => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, one_mul]

end

end Limit

end LandauDamping
