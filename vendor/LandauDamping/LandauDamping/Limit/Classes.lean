import LandauDamping.Gevrey.EnergyBootstrap.Instantiation
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSqMinkowski

/-!
# The three P15 classes: `X_low`, `X_mid`, `X_scat`

`sec:P15-Xlow` of the ε-limit packet introduces three norms on a velocity-moment family of
coefficient fields, all built from the **same** carrier — `weightedCoeffSq` at a `MixedWeight` —
that `Ener_ε` already uses, and differing only in which weight and which index set:

| source | weight | index set | Lean |
|---|---|---|---|
| `𝓔_t(h)` (`def:P15-Enorm`) | `B = ⟨k,η⟩^{σ+1}e^{λ(t)⟨k,η⟩^s}` | `\|α\| ≤ ⌊m⌋` | `enerFun` |
| `X_low` (`def:P15-Xlow`) | `⟨k,η⟩^{q_0}` | `\|α\| ≤ ⌊m⌋` | `xlowNorm P q0` |
| `X_mid` (`def:P15-Xmid`) | `⟨k,η⟩^{p_mid}` | `\|α\| ≤ ⌊m⌋` | `xmidNorm P q0` |
| `X_scat` (`def:P15-Xscat`) | `1` | `\|α\| ≤ N_scat` | `xscatNorm Nscat` |

## The summation convention, and why it is the landed one

The source writes each of these as `(∑_α ‖·‖²)^{1/2}`; the Lean carries them as `∑_α ‖·‖`, which
is the shape `Ener_eps`/`enerFun` were landed in. The two differ by at most the factor
`√(#{α : |α| ≤ ⌊m⌋})` in either direction, and every conclusion the packet draws from these
classes — a bound by a constant times `ε₀`, a Cauchy property, a convergence — is invariant under
that equivalence. Mixing the two conventions inside one packet is what is *not* invariant, so the
choice is made once, here, in favour of the landed one.

## `p_mid` is pinned, and carries its own admissibility

`def:P15-Xmid` asks only for `p_mid ≥ N_0 + d = 1 + d`, which is too weak for the use `X_mid` is
put to (the field is needed at order `N = q_0`, not `N = 1`). The source's own suggested value
`p_mid := q_0 + d + 1` is the one that works and is pinned here as `pmidOf`. The inequality
`p_mid < σ + 1` that the interpolation needs is **not** a consequence of `ass:P01-params`: at
`q_0 = d+1` it reads `2d + 1 < σ`, while `hsigma` only gives `σ > b + d + 10 > d + 16`, so it
holds for `d ≤ 15` and fails beyond. It is therefore carried explicitly, as `pmidAdmissible`,
with `pmidAdmissible_dPlusOne` discharging it in every dimension the packet is about.

`s3Admissible` is the same condition with one further Cauchy–Schwarz order `d + 1` of head-room —
`p_mid + d + 1 ≤ σ + 1` — which is what the `L¹` half of the fibre `S3` bundle at the intermediate
weight costs. At `q_0 = d+1` it reads `3d + 2 ≤ σ`, so it holds for `d ≤ 7`
(`s3Admissible_dPlusOne`).

## Interval and regime

Nothing here is time-dependent: these are norms on a single coefficient family, applied at a
frozen time by the consumers. Every `q` is an arbitrary real; the admissibility predicates
`q0Admissible`, `pmidAdmissible` and `s3Admissible` are the only places a parameter range is
imposed.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier MeasureTheory MultiIndex
open scoped ENNReal

variable {d : ℕ}

/-! ## The Gevrey-free Sobolev norm at a single multi-index -/

/-- **The bare Sobolev norm of a coefficient field**, `‖⟨∇_z,∇_v⟩^q a‖_{L²}`.

`gevreyNormB`'s shape at the Gevrey-free weight `⟨k,η⟩^q`: the same `weightedCoeffSq` carrier,
with `sobolevGevreyWeight (σ+1) (lam P t) P.s` replaced by `sobolevWeight q`. Real-valued, with
the `ℝ≥0∞`-to-`ℝ` passage by `toReal`, so it takes the junk value `0` when the functional is
infinite — exactly as `gevreyNormB` does, which is why every comparison lemma below carries a
`≠ ⊤` hypothesis on the *dominating* side. -/
noncomputable def sobolevNormQ (q : ℝ) (a : CoeffIndex d d → ℂ) : ℝ :=
  Real.sqrt (weightedCoeffSq (sobolevWeight q) a).toReal

theorem sobolevNormQ_def (q : ℝ) (a : CoeffIndex d d → ℂ) :
    sobolevNormQ q a = Real.sqrt (weightedCoeffSq (sobolevWeight q) a).toReal := rfl

theorem sobolevNormQ_nonneg (q : ℝ) (a : CoeffIndex d d → ℂ) : 0 ≤ sobolevNormQ q a :=
  Real.sqrt_nonneg _

@[simp]
theorem sobolevNormQ_neg (q : ℝ) (a : CoeffIndex d d → ℂ) :
    sobolevNormQ q (-a) = sobolevNormQ q a := by
  rw [sobolevNormQ, sobolevNormQ, weightedCoeffSq_neg]

@[simp]
theorem sobolevNormQ_zero_field (q : ℝ) :
    sobolevNormQ q (0 : CoeffIndex d d → ℂ) = 0 := by
  rw [sobolevNormQ, weightedCoeffSq_zero]
  simp

/-- **Subadditivity**, with the sharp constant `1`: `coeffNorm_add_le` at `W = ⟨k,η⟩^q`.

Both fields are assumed to have finite functional; without that the left-hand side could be finite
while the right-hand side collapses to the junk value `0`. -/
theorem sobolevNormQ_add_le (q : ℝ) {a b : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hb : AEStronglyMeasurable b (coeffMeasure d d))
    (hat : weightedCoeffSq (sobolevWeight q) a ≠ ⊤)
    (hbt : weightedCoeffSq (sobolevWeight q) b ≠ ⊤) :
    sobolevNormQ q (a + b) ≤ sobolevNormQ q a + sobolevNormQ q b :=
  coeffNorm_add_le (measurable_sobolevWeight q) (fun k η => (sobolevWeight_pos q k η).le)
    ha hb hat hbt

/-- The difference form of `sobolevNormQ_add_le`. -/
theorem sobolevNormQ_sub_le (q : ℝ) {a b : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (hb : AEStronglyMeasurable b (coeffMeasure d d))
    (hat : weightedCoeffSq (sobolevWeight q) a ≠ ⊤)
    (hbt : weightedCoeffSq (sobolevWeight q) b ≠ ⊤) :
    sobolevNormQ q (a - b) ≤ sobolevNormQ q a + sobolevNormQ q b := by
  have hnegt : weightedCoeffSq (sobolevWeight q) (-b) ≠ ⊤ := by
    rwa [weightedCoeffSq_neg]
  have := sobolevNormQ_add_le q ha hb.neg hat hnegt
  rwa [sobolevNormQ_neg, ← sub_eq_add_neg] at this

/-! ## `def:P15-Xlow` — the low-regularity class -/

/-- **`def:P15-Xlow`, the `X_low` norm** at order `q`:

    ‖h‖_{X_low} = ∑_{|α| ≤ ⌊m⌋} ‖⟨∇_z,∇_v⟩^{q} (v^α h)‖_{L²} .

`EnergyBootstrap.enerFun`'s shape with the Gevrey weight swapped for the bare Sobolev one; the
sum-of-norms convention is the landed one (module docstring). -/
noncomputable def xlowNorm (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), sobolevNormQ q (a α)

theorem xlowNorm_def (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xlowNorm P q a = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), sobolevNormQ q (a α) := rfl

theorem xlowNorm_nonneg (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) : 0 ≤ xlowNorm P q a :=
  Finset.sum_nonneg fun α _ => sobolevNormQ_nonneg q (a α)

theorem xlowNorm_add_le (P : LDParameters d) (q : ℝ)
    {a b : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (ha : ∀ α, AEStronglyMeasurable (a α) (coeffMeasure d d))
    (hb : ∀ α, AEStronglyMeasurable (b α) (coeffMeasure d d))
    (hat : ∀ α, weightedCoeffSq (sobolevWeight q) (a α) ≠ ⊤)
    (hbt : ∀ α, weightedCoeffSq (sobolevWeight q) (b α) ≠ ⊤) :
    xlowNorm P q (a + b) ≤ xlowNorm P q a + xlowNorm P q b := by
  rw [xlowNorm, xlowNorm, xlowNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  exact sobolevNormQ_add_le q (ha α) (hb α) (hat α) (hbt α)

theorem xlowNorm_sub_le (P : LDParameters d) (q : ℝ)
    {a b : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (ha : ∀ α, AEStronglyMeasurable (a α) (coeffMeasure d d))
    (hb : ∀ α, AEStronglyMeasurable (b α) (coeffMeasure d d))
    (hat : ∀ α, weightedCoeffSq (sobolevWeight q) (a α) ≠ ⊤)
    (hbt : ∀ α, weightedCoeffSq (sobolevWeight q) (b α) ≠ ⊤) :
    xlowNorm P q (a - b) ≤ xlowNorm P q a + xlowNorm P q b := by
  rw [xlowNorm, xlowNorm, xlowNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  exact sobolevNormQ_sub_le q (ha α) (hb α) (hat α) (hbt α)

/-! ## `eq:P15-q0` — the admissible low order -/

/-- **`eq:P15-q0`, the admissibility of the low Sobolev order `q_0`.**

`q_0 > d` is the algebra threshold the source imposes; `q_0 < σ + 1` is what
`rem:P15-Xlow-domination` calls "immediate from `eq:P15-q0` and `ass:P01-params`", made a field
here so that no consumer silently re-derives it. -/
def q0Admissible (P : LDParameters d) (q0 : ℝ) : Prop :=
  (d : ℝ) < q0 ∧ q0 < P.sigma + 1

theorem q0Admissible.lt_of_dim {P : LDParameters d} {q0 : ℝ} (h : q0Admissible P q0) :
    (d : ℝ) < q0 := h.1

theorem q0Admissible.lt_sigma_add_one {P : LDParameters d} {q0 : ℝ} (h : q0Admissible P q0) :
    q0 < P.sigma + 1 := h.2

theorem q0Admissible.pos {P : LDParameters d} {q0 : ℝ} (h : q0Admissible P q0) : 0 < q0 :=
  lt_of_le_of_lt (Nat.cast_nonneg d) h.1

/-- `d < σ`, from `hsigma : b + d + 10 < σ` and `hb : 6 < b`. -/
theorem dim_lt_sigma (P : LDParameters d) : (d : ℝ) < P.sigma := by
  have hb := P.hb
  have hs := P.hsigma
  linarith

/-- The canonical admissible choice `q_0 := d + 1`. -/
theorem q0Admissible_dPlusOne (P : LDParameters d) : q0Admissible P ((d : ℝ) + 1) := by
  refine ⟨by linarith, ?_⟩
  have := dim_lt_sigma P
  linarith

/-! ## `def:P15-Xmid`, `eq:P15-pmid` — the intermediate class -/

/-- **`eq:P15-pmid`** — the pinned intermediate order `p_mid := q_0 + d + 1`. -/
noncomputable def pmidOf (q0 : ℝ) (d : ℕ) : ℝ := q0 + (d : ℝ) + 1

theorem q0_lt_pmidOf (q0 : ℝ) (d : ℕ) : q0 < pmidOf q0 d := by
  have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [pmidOf]; linarith

/-- `q_0 + 1 ≤ p_mid`, the input to every order-descent step of `CauchyRepair/Order.lean`. -/
theorem q0_add_one_le_pmidOf (q0 : ℝ) (d : ℕ) : q0 + 1 ≤ pmidOf q0 d := by
  have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [pmidOf]; linarith

/-- Nonnegativity of the intermediate order — the `hPw` slot of
`Limit.commCoeff_bound_at_background`. -/
theorem pmidOf_nonneg {q0 : ℝ} (hq0 : 0 ≤ q0) : 0 ≤ pmidOf q0 d := by
  have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [pmidOf]; linarith

/-- **The whole mathematical content of the Coulomb repair.**

`bareFieldCoeff_mode_sum_le`'s finiteness side condition `d/2 < P_w + γ_W − N`, read at the
intermediate data order `P_w := p_mid = q_0 + d + 1` (`eq:P15-pmid`) and at the integer-order
bookkeeping `(N : ℝ) = q_0 + 1`, is `d/2 < d + γ_W`. That holds for **every** dimension and every
`γ_W ≥ 1`, with no further hypothesis — in particular at the three-dimensional Coulomb exponent
`d = 3`, `γ_W = 1`, where the same condition read at `P_w := q_0` says `1.5 < γ_W − 1`, i.e.
`γ_W > 2.5`, and is false.

This is why `Limit.UnregClass` no longer carries `hside` as a field: pinning the commutator group's
data order at `p_mid` turns it into this theorem. See `Limit.unreg_uniqueness_no_gamma_threshold`
for the same fact stated as a negative claim, and `Limit.unreg_uniqueness_coulomb` for the
instantiation certificate. -/
theorem hside_pmidOf {q0 gamma : ℝ} {N : ℕ} (hN : (N : ℝ) = q0 + 1) (hgam : 1 ≤ gamma) :
    (d : ℝ) / 2 < pmidOf q0 d + gamma - (N : ℝ) := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [pmidOf, hN]
  linarith

/-- **Admissibility of the intermediate order.**

`q_0` is admissible *and* `p_mid < σ + 1`. The second clause is what the Hölder interpolation
needs and is **not** implied by `ass:P01-params` in every dimension — see the module docstring. -/
def pmidAdmissible (P : LDParameters d) (q0 : ℝ) : Prop :=
  q0Admissible P q0 ∧ pmidOf q0 d < P.sigma + 1

theorem pmidAdmissible.q0 {P : LDParameters d} {q0 : ℝ} (h : pmidAdmissible P q0) :
    q0Admissible P q0 := h.1

theorem pmidAdmissible.lt_sigma_add_one {P : LDParameters d} {q0 : ℝ}
    (h : pmidAdmissible P q0) : pmidOf q0 d < P.sigma + 1 := h.2

theorem pmidAdmissible_of {P : LDParameters d} {q0 : ℝ} (hq0 : q0Admissible P q0)
    (h : q0 + (d : ℝ) < P.sigma) : pmidAdmissible P q0 := by
  refine ⟨hq0, ?_⟩
  rw [pmidOf]; linarith

/-- **Inhabitation at the canonical choice.** `q_0 := d + 1` is `pmidAdmissible` whenever
`d ≤ 15` — in particular in every dimension the source is about (`d ≤ 3`), and by `P.hd` at
`d = 1` itself. Recorded as its own lemma so the abstraction is not silently uninhabited. -/
theorem pmidAdmissible_dPlusOne (P : LDParameters d) (hd : (d : ℝ) ≤ 15) :
    pmidAdmissible P ((d : ℝ) + 1) := by
  refine pmidAdmissible_of (q0Admissible_dPlusOne P) ?_
  have hb := P.hb
  have hs := P.hsigma
  linarith

/-! ## `s3Admissible` — one Cauchy–Schwarz order above `p_mid` -/

/-- **Admissibility of the intermediate order for the fibre `S3` bundle.**

`q_0` is admissible *and* one further Cauchy–Schwarz order `d + 1` above the intermediate order
`p_mid` still fits under the Gevrey Sobolev order `σ + 1`.

The second clause is what `Limit.s3RegX_mid_of_gevrey_fin` spends: the `L¹` half of the `S3` bundle
at the weight `⟨k,η⟩^{p_mid}` is bought by Cauchy–Schwarz against `⟨k,η⟩^{-(d+1)}`, which is
square-integrable exactly because `d < d + 1`, and the surviving `L²` factor then sits at order
`p_mid + d + 1`.  It is strictly stronger than `pmidAdmissible` and, like it, is **not** implied by
`ass:P01-params` in every dimension — see `s3Admissible_dPlusOne`, which discharges it at
`q_0 = d + 1` for `d ≤ 7`. -/
def s3Admissible (P : LDParameters d) (q0 : ℝ) : Prop :=
  q0Admissible P q0 ∧ pmidOf q0 d + ((d : ℝ) + 1) ≤ P.sigma + 1

theorem s3Admissible.q0Admissible {P : LDParameters d} {q0 : ℝ} (h : s3Admissible P q0) :
    q0Admissible P q0 := h.1

theorem s3Admissible.pmid_add_succ_le {P : LDParameters d} {q0 : ℝ} (h : s3Admissible P q0) :
    pmidOf q0 d + ((d : ℝ) + 1) ≤ P.sigma + 1 := h.2

/-- `s3Admissible` is strictly stronger than `pmidAdmissible`: the discarded Cauchy–Schwarz order
`d + 1` is positive. -/
theorem s3Admissible.pmidAdmissible {P : LDParameters d} {q0 : ℝ} (h : s3Admissible P q0) :
    pmidAdmissible P q0 := by
  refine ⟨h.1, ?_⟩
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have := h.2
  linarith

/-- **Inhabitation at the canonical choice.** `q_0 := d + 1` is `s3Admissible` whenever `d ≤ 7` —
in particular in every dimension the source is about (`d ≤ 3`), and by `P.hd` at `d = 1` itself.
Recorded as its own lemma so the abstraction is not silently uninhabited. -/
theorem s3Admissible_dPlusOne (P : LDParameters d) (hd : (d : ℝ) ≤ 7) :
    s3Admissible P ((d : ℝ) + 1) := by
  refine ⟨q0Admissible_dPlusOne P, ?_⟩
  have hb := P.hb
  have hs := P.hsigma
  rw [pmidOf]
  linarith

/-- **`def:P15-Xmid`, the `X_mid` norm** — `xlowNorm` at the pinned intermediate order. -/
noncomputable def xmidNorm (P : LDParameters d) (q0 : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) : ℝ :=
  xlowNorm P (pmidOf q0 d) a

theorem xmidNorm_def (P : LDParameters d) (q0 : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xmidNorm P q0 a = xlowNorm P (pmidOf q0 d) a := rfl

theorem xmidNorm_nonneg (P : LDParameters d) (q0 : ℝ)
    (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) : 0 ≤ xmidNorm P q0 a :=
  xlowNorm_nonneg P _ a

/-! ## `def:P15-Xscat` — the scattering class -/

/-- **`def:P15-Xscat`, the `X_scat` norm**:

    ‖h‖_{X_scat} = ∑_{|α| ≤ N_scat} ‖v^α h‖_{L²} ,

i.e. `xlowNorm` at Sobolev order `0` and at the truncated index set `|α| ≤ N_scat`. The
truncation is what makes it a *weaker* norm than `X_low`, which is what lets the scattering
argument close on a merely bounded energy; the standing hypothesis at every use site is
`N_scat + 1 ≤ ⌊m⌋`, imposed there rather than here (the norm itself is defined for every
`N_scat`).

Note that `LDParameters` does not enter: the index cutoff is `N_scat`, not `⌊m⌋`. -/
noncomputable def xscatNorm (Nscat : ℕ) (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) : ℝ :=
  ∑ α ∈ multiIndexLeDeg d Nscat, sobolevNormQ 0 (a α)

theorem xscatNorm_def (Nscat : ℕ) (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    xscatNorm Nscat a = ∑ α ∈ multiIndexLeDeg d Nscat, sobolevNormQ 0 (a α) := rfl

theorem xscatNorm_nonneg (Nscat : ℕ) (a : (Fin d → ℕ) → CoeffIndex d d → ℂ) :
    0 ≤ xscatNorm Nscat a :=
  Finset.sum_nonneg fun α _ => sobolevNormQ_nonneg 0 (a α)

theorem xscatNorm_add_le (Nscat : ℕ)
    {a b : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (ha : ∀ α, AEStronglyMeasurable (a α) (coeffMeasure d d))
    (hb : ∀ α, AEStronglyMeasurable (b α) (coeffMeasure d d))
    (hat : ∀ α, weightedCoeffSq (sobolevWeight (0 : ℝ)) (a α) ≠ ⊤)
    (hbt : ∀ α, weightedCoeffSq (sobolevWeight (0 : ℝ)) (b α) ≠ ⊤) :
    xscatNorm Nscat (a + b) ≤ xscatNorm Nscat a + xscatNorm Nscat b := by
  rw [xscatNorm, xscatNorm, xscatNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  exact sobolevNormQ_add_le 0 (ha α) (hb α) (hat α) (hbt α)

theorem xscatNorm_sub_le (Nscat : ℕ)
    {a b : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (ha : ∀ α, AEStronglyMeasurable (a α) (coeffMeasure d d))
    (hb : ∀ α, AEStronglyMeasurable (b α) (coeffMeasure d d))
    (hat : ∀ α, weightedCoeffSq (sobolevWeight (0 : ℝ)) (a α) ≠ ⊤)
    (hbt : ∀ α, weightedCoeffSq (sobolevWeight (0 : ℝ)) (b α) ≠ ⊤) :
    xscatNorm Nscat (a - b) ≤ xscatNorm Nscat a + xscatNorm Nscat b := by
  rw [xscatNorm, xscatNorm, xscatNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  exact sobolevNormQ_sub_le 0 (ha α) (hb α) (hat α) (hbt α)

end Limit

end LandauDamping
