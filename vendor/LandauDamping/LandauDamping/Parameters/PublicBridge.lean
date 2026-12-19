import LandauDamping.Limit.EquilibriumBridge.SchwartzDatum
import LandauDamping.Limit.WeightedScattering.Close

/-!
# R1 — the public-to-internal parameter compiler

`cleanLD.tex`'s `thm:MV` (`:105-125`) exposes exactly seven parameters: the dimension `d ≥ 1`, the
Gevrey exponent `s`, the three radii `λ₀ > λ₁ > λ₂ > 0`, and the two integer moment orders
`M₀, m > d/2 + 1`. The implementation's `LandauDamping.LDParameters` carries six further
quantities — `s_∗`, `b`, `σ`, `λ_∞`, `a`, `δ` — none of which the source mentions, and the
equilibrium bridge needs two more (an intermediate radius and a Sobolev order). This file supplies
all eight, in closed form, from the public data alone:

    s_∗ := (s+1)/2 ,  b := 7 ,  σ := 4d + 20 ,  a := (3s-1)/4 ,
    λ_∞ := (λ₁ + 9λ₂)/10 ,  δ := (λ₁ - λ₂)/10 ,
    λ_eq := (λ₁ + λ₀)/2 ,  q := M₀ - 1 .

`Limit.publicLDParameters` is the resulting `LDParameters d`; none of the eight occurs in its type.

## The exponent range is the **open** `s ∈ (1/3, 1)`

`thm:MV` states `s ∈ (1/3, 1]`. This bridge takes `hs_hi : s < 1`, open at the endpoint, and that
narrowing is deliberate and human-decided, not an artefact of the witness choice: at `s = 1` no
`LDParameters d` exists at all, because `LDParameters.hs`/`hsstar` force `s < s_∗ ≤ 1`, and the
structure cannot be relaxed either — `Density.cstar 1 = 0` makes `Density.cstar_pos` *false* at the
endpoint and `lem:B-comm`'s absorbed rate window `(s·8^{s-1}, 1)` is empty there. Both are landed,
audited results on the critical path of the two headlines this bridge feeds. See
`_formalization/deferrals.yaml#MATH-R1-endpoint-s-one` (closed) and
`_formalization/main_theorem_repairs_handoff.md`'s decision 11 in its final form. Reaching `s = 1`
is new mathematics, explicitly out of scope here; `LandauDamping/Parameters.lean` is untouched.

## The moment order needs more than `thm:MV`'s displayed `m > d/2 + 1`

`thm:MV` states `m > d/2 + 1`. This bridge takes `hm : d + 4 < m`, strictly stronger, and — same
status as the exponent narrowing above — this is deliberate and human-decided, not a witness-choice
artefact: the sixth R9 attempt found the epsilon-limit uniqueness argument's velocity-moment naming
identity needs two independent Sobolev-embedding budgets stacked (`q_trace` for the trace step
itself, `q_naming` to first establish the identity that far), each needing `d < 2q`; and the
`S3RegX` finitization then added two further orders, because the fold add-one identity behind the
`M007.b` Fourier induction is proved by Clairaut and Mathlib's Clairaut is sharp at `C²`, not `C⁰`.
Together that gives a sharp floor `⌊P.m⌋ ≥ 2⌊d/2⌋+5` that `thm:MV`'s displayed hypothesis
(`⌊P.m⌋ ≥ ⌊d/2⌋+2`) falls short of by exactly `⌊d/2⌋+3` in every dimension. `m > d+4` clears it
(`m ≥ d+5 ≥ 2⌊d/2⌋+5`). Costs R2/R3/R6/R7/R8 nothing (a strictly stronger datum hypothesis, nothing
downstream of them reads `m` more tightly) but narrows which `f_in` `thm:MV` covers, hence the human
decision. See `_formalization/deferrals.yaml#MATH-R9-limit-class-membership` (whose item-(a) closure
records the two-order price) and `_formalization/main_theorem_repairs_handoff.md`'s decisions 12 and
13. `cleanLD.tex`'s own displayed `m > d/2+1` should eventually be updated to match (same status as
the `s`/Schwartz-class source edits — flagged, not made automatically).

## Why each witness, and what it must clear

* `s_∗ := (s+1)/2` is the midpoint of `(s,1)`, so `hs : s < s_∗` and `hsstar : s_∗ ≤ 1` hold with
  room on both sides. This is the only field that spends `s < 1`.
* `b := 7` clears `hb : 6 < b`, the only constraint on `b` anywhere in the tree.
* `σ := 4d + 20` grows with `d` on purpose. `hsigma : b + d + 10 < σ` needs only `d + 17 < σ`, but
  `Limit.s3Admissible`'s own requirement is `σ ≥ 3d + 2`; a constant witness clears the structural
  floor while silently restricting the dimension, which is where the `d ≤ 7` language attached to
  `Limit.s3Admissible_dPlusOne` comes from. `publicSigma_three_d_add_two_le` records that this
  choice clears it in **every** dimension.
* `a := (3s-1)/4` is half of the tighter of the two *external* ceilings on `a`, namely
  `hathr : a < (3s-1)/2` (`Limit.global_bound_of_classes`,
  `Limit.ptwise_density_and_field_bound_of_classes`); the other is `has : a < s`. Neither is an
  `LDParameters` field, and the structural `0 < a < 1` alone does not imply them — the naive
  witness `a := 1/2` fails `hathr` for `s` near `1/3`.
* `λ_∞ := (λ₁ + 9λ₂)/10` sits strictly between `λ₂` and `λ₁` and satisfies R6's radius budget
  `λ₁ + 9λ₂ ≤ 10λ_∞` with **equality**, which is what `Limit.weighted_scattering_rate`'s
  `hbudget : scatDecayRate P ≤ λ_∞` reduces to (`Limit.scatDecayRate_le_lamInf_iff`).
* `δ := (λ₁ - λ₂)/10` gives `λ₁ - λ_∞ = 9δ`, so `hdelta_top : (1+a)·δ < λ₁ - λ_∞` is `a < 8`.
* `λ_eq := (λ₁ + λ₀)/2` is the equilibrium bridge's intermediate radius, strictly between `λ₁` and
  `λ₀`, as `Limit.equilibriumClass_of_schwartz` demands.
* `q := M₀ - 1` matches the orders exactly: `q + 1 = M₀`, so the bridge's `AnalyticProfileL2 (q+1)`
  and `physicalMomentSum (q+1)` are read at the source's own `∑_{|α| ≤ M₀}`, and `hq : d < 2q` is
  `M₀ > d/2 + 1` restated.

## Scope

Stage 2 of `_formalization/r1_public_bridge.blueprint.md` is the discharge check, and it is done
here constructively rather than by grep: `publicLDParameters_a_lt_s`,
`publicLDParameters_a_lt_threshold`, `publicLDParameters_d_lt_two_floor_m` and
`publicLDParameters_scatDecayRate_le_lamInf` are the four standing parameter-side hypotheses of the
three public-facing consumers, and `Limit.publicEquilibriumClass` actually *applies*
`Limit.equilibriumClass_of_schwartz_of_bound_at_lam0` at the two equilibrium witnesses. The public
assembly theorem itself (R10) and uniqueness (R9) are separate packets and are not attempted here.

The constructor takes only the public data its output depends on (`λ₀` and `M₀` are the equilibrium
bridge's binders, not `LDParameters` fields), so they appear on `publicLamEq`/`publicQ` and on
`publicEquilibriumClass` instead of on `publicLDParameters`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

/-! ## The six hidden `LDParameters` witnesses -/

/-- `s_∗ := (s+1)/2`, the midpoint of the public exponent's remaining room `(s, 1)`. -/
noncomputable def publicSstar (s : ℝ) : ℝ := (s + 1) / 2

/-- `b := 7`. Only `LDParameters.hb : 6 < b` constrains `b`. -/
noncomputable def publicB : ℝ := 7

/-- `σ := 4d + 20`, chosen to grow with the dimension; see the module docstring. -/
noncomputable def publicSigma (d : ℕ) : ℝ := 4 * d + 20

/-- `a := (3s-1)/4`, half of the external ceiling `(3s-1)/2`. -/
noncomputable def publicA (s : ℝ) : ℝ := (3 * s - 1) / 4

/-- `λ_∞ := (λ₁ + 9λ₂)/10`, the radius that meets R6's budget with equality. -/
noncomputable def publicLamInf (lam1 lam2 : ℝ) : ℝ := (lam1 + 9 * lam2) / 10

/-- `δ := (λ₁ - λ₂)/10`, one ninth of the gap `λ₁ - λ_∞`. -/
noncomputable def publicDelta (lam1 lam2 : ℝ) : ℝ := (lam1 - lam2) / 10

/-! ### Ranges of the six witnesses -/

/-- `s < s_∗`, i.e. `LDParameters.hs`. **This is where `s < 1` is spent.** -/
theorem lt_publicSstar {s : ℝ} (hs_hi : s < 1) : s < publicSstar s := by
  simp only [publicSstar]
  linarith

/-- `s_∗ ≤ 1`, i.e. `LDParameters.hsstar`. -/
theorem publicSstar_le_one {s : ℝ} (hs_hi : s < 1) : publicSstar s ≤ 1 := by
  simp only [publicSstar]
  linarith

/-- `6 < b`, i.e. `LDParameters.hb`. -/
theorem six_lt_publicB : (6 : ℝ) < publicB := by
  simp only [publicB]
  norm_num

/-- `b + d + 10 < σ`, i.e. `LDParameters.hsigma`, in every dimension. -/
theorem publicB_add_le_publicSigma (d : ℕ) : publicB + d + 10 < publicSigma d := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  simp only [publicB, publicSigma]
  linarith

/-- `3d + 2 ≤ σ`, in every dimension. Not an `LDParameters` field: this is
`Limit.s3Admissible`'s own requirement, and it is the reason `publicSigma` grows with `d` rather
than being a constant (a constant witness clears `LDParameters.hsigma` but bounds the dimension —
the provenance of the `d ≤ 7`/`d ≤ 15` hypotheses on `Limit.s3Admissible_dPlusOne` and
`Limit.pmidAdmissible_dPlusOne`). -/
theorem publicSigma_three_d_add_two_le (d : ℕ) : 3 * (d : ℝ) + 2 ≤ publicSigma d := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  simp only [publicSigma]
  linarith

/-- `0 < a`, i.e. `LDParameters.ha_lo`. This is where `1/3 < s` is spent. -/
theorem publicA_pos {s : ℝ} (hs_lo : 1 / 3 < s) : 0 < publicA s := by
  simp only [publicA]
  linarith

/-- `a < 1`, i.e. `LDParameters.ha_hi`. -/
theorem publicA_lt_one {s : ℝ} (hs_hi : s < 1) : publicA s < 1 := by
  simp only [publicA]
  linarith

/-- `a < s`, the external hypothesis `has` of both headline theorems. Holds for every real `s`
(it is `3s - 1 < 4s`), so it costs nothing here. -/
theorem publicA_lt_self {s : ℝ} (hs_lo : 1 / 3 < s) : publicA s < s := by
  simp only [publicA]
  linarith

/-- `a < (3s-1)/2`, the external hypothesis `hathr` of both headline theorems. This is the
constraint that rules out the constant witness `a := 1/2`. -/
theorem publicA_lt_threshold {s : ℝ} (hs_lo : 1 / 3 < s) : publicA s < (3 * s - 1) / 2 := by
  simp only [publicA]
  linarith

/-- `λ₂ < λ_∞`, i.e. `LDParameters.hlam2inf`. -/
theorem lt_publicLamInf {lam1 lam2 : ℝ} (hlam21 : lam2 < lam1) : lam2 < publicLamInf lam1 lam2 := by
  simp only [publicLamInf]
  linarith

/-- `λ_∞ < λ₁`, i.e. `LDParameters.hlaminf1`. -/
theorem publicLamInf_lt {lam1 lam2 : ℝ} (hlam21 : lam2 < lam1) :
    publicLamInf lam1 lam2 < lam1 := by
  simp only [publicLamInf]
  linarith

/-- `0 < δ`, i.e. `LDParameters.hdelta`. -/
theorem publicDelta_pos {lam1 lam2 : ℝ} (hlam21 : lam2 < lam1) : 0 < publicDelta lam1 lam2 := by
  simp only [publicDelta]
  linarith

/-- The gap `λ₁ - λ_∞` is exactly `9δ`, which is what makes `hdelta_top` an `a < 8` statement. -/
theorem lam1_sub_publicLamInf (lam1 lam2 : ℝ) :
    lam1 - publicLamInf lam1 lam2 = 9 * publicDelta lam1 lam2 := by
  simp only [publicLamInf, publicDelta]
  ring

/-- `(1+a)·δ < λ₁ - λ_∞`, i.e. `LDParameters.hdelta_top`. The margin is enormous: the inequality
is `a < 8`, and every admissible `a` is below `1`. -/
theorem publicDelta_top {s lam1 lam2 : ℝ} (hs_hi : s < 1) (hlam21 : lam2 < lam1) :
    (1 + publicA s) * publicDelta lam1 lam2 < lam1 - publicLamInf lam1 lam2 := by
  have hD : 0 < publicDelta lam1 lam2 := publicDelta_pos hlam21
  have ha : publicA s < 1 := publicA_lt_one hs_hi
  rw [lam1_sub_publicLamInf]
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 8 - publicA s) hD]

/-! ## The public constructor -/

/-- **R1's public-to-internal parameter compiler.** From `thm:MV`'s own binders — the dimension,
the Gevrey exponent, the two inner radii and the velocity-moment order — build an `LDParameters d`.
None of `s_∗, b, σ, λ_∞, a, δ` appears in the type; each is the closed form documented in the
module docstring.

The exponent range is the **open** `1/3 < s < 1`; see the module docstring for why the endpoint
`s = 1` is unreachable and out of scope. -/
noncomputable def publicLDParameters (d : ℕ) (s lam1 lam2 : ℝ) (m : ℕ)
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1)
    (hm : (d : ℝ) + 4 < (m : ℝ)) : LDParameters d where
  hd := hd
  s := s
  sstar := publicSstar s
  m := (m : ℝ)
  b := publicB
  sigma := publicSigma d
  lam1 := lam1
  lamInf := publicLamInf lam1 lam2
  lam2 := lam2
  a := publicA s
  delta := publicDelta lam1 lam2
  hs_lo := hs_lo
  hs := lt_publicSstar hs_hi
  hsstar := publicSstar_le_one hs_hi
  hm := by linarith
  hb := six_lt_publicB
  hsigma := publicB_add_le_publicSigma d
  hlam2 := hlam2pos
  hlam2inf := lt_publicLamInf hlam21
  hlaminf1 := publicLamInf_lt hlam21
  ha_lo := publicA_pos hs_lo
  ha_hi := publicA_lt_one hs_hi
  hdelta := publicDelta_pos hlam21
  hdelta_top := publicDelta_top hs_hi hlam21

/-- **Non-vacuity, in every dimension.** `thm:MV`'s public hypothesis set is satisfiable for every
`d ≥ 1` — witness `s = 1/2`, `λ₁ = 2`, `λ₂ = 1`, `m = d + 5` — so `LDParameters d` is inhabited and
no statement quantified over one is empty for want of a parameter tuple. Worth stating explicitly
because `LDParameters` is a twenty-four-field structure whose `hsigma` and `hdelta_top` couple the
fields; inhabitation is not visible from the field list. -/
theorem nonempty_ldParameters (d : ℕ) (hd : 1 ≤ d) : Nonempty (LDParameters d) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  refine ⟨publicLDParameters d (1 / 2) 2 1 (d + 5) hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_⟩
  push_cast
  linarith

section Projections

variable {d : ℕ} {s lam1 lam2 : ℝ} {m : ℕ}
  {hd : 1 ≤ d} {hs_lo : 1 / 3 < s} {hs_hi : s < 1}
  {hlam2pos : 0 < lam2} {hlam21 : lam2 < lam1} {hm : (d : ℝ) + 4 < (m : ℝ)}

@[simp] theorem publicLDParameters_s :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).s = s := rfl

@[simp] theorem publicLDParameters_sstar :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).sstar =
      publicSstar s := rfl

@[simp] theorem publicLDParameters_m :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).m = (m : ℝ) := rfl

@[simp] theorem publicLDParameters_b :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).b = publicB := rfl

@[simp] theorem publicLDParameters_sigma :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).sigma =
      publicSigma d := rfl

@[simp] theorem publicLDParameters_lam1 :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).lam1 = lam1 := rfl

@[simp] theorem publicLDParameters_lamInf :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).lamInf =
      publicLamInf lam1 lam2 := rfl

@[simp] theorem publicLDParameters_lam2 :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).lam2 = lam2 := rfl

@[simp] theorem publicLDParameters_a :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).a = publicA s := rfl

@[simp] theorem publicLDParameters_delta :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).delta =
      publicDelta lam1 lam2 := rfl

/-! ## Stage 2 — the standing hypotheses of every public-facing consumer

The three landed consumers of an `LDParameters d` that carry hypotheses *not* implied by the
structure are `Limit.global_bound_of_classes` (`Limit/GlobalData/Headline.lean`),
`Limit.ptwise_density_and_field_bound_of_classes` (`Limit/GlobalData/PtwiseHeadline.lean`) and
`Limit.weighted_scattering_rate` (`Limit/WeightedScattering/Close.lean`). Between them the
parameter-side asks are exactly four: `hq`, `has`, `hathr`, `hbudget`. All four discharge here. -/

/-- `hq` of both headline theorems: `d < 2⌊m⌋`, free from the bridge's own `m > d + 4`. -/
theorem publicLDParameters_d_lt_two_floor_m :
    d < 2 * Nat.floor
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).m := by
  have hfloor : Nat.floor
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).m = m := by
    simp only [publicLDParameters_m, Nat.floor_natCast]
  rw [hfloor]
  have hreal : (d : ℝ) < 2 * (m : ℝ) := by linarith
  exact_mod_cast hreal

/-- `has` of both headline theorems: `a < s`. -/
theorem publicLDParameters_a_lt_s :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).a <
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).s :=
  publicA_lt_self hs_lo

/-- `hathr` of both headline theorems: `a < (3s-1)/2`. -/
theorem publicLDParameters_a_lt_threshold :
    (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).a <
      (3 * (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).s - 1) / 2 :=
  publicA_lt_threshold hs_lo

/-- `hbudget` of `Limit.weighted_scattering_rate`: the radius budget `scatDecayRate P ≤ λ_∞`,
equivalently `λ₁ + 9λ₂ ≤ 10λ_∞` (`Limit.scatDecayRate_le_lamInf_iff`), which the witness
`λ_∞ = (λ₁+9λ₂)/10` meets with equality. -/
theorem publicLDParameters_scatDecayRate_le_lamInf :
    scatDecayRate (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm) ≤
      (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm).lamInf := by
  rw [scatDecayRate_le_lamInf_iff]
  simp only [publicLDParameters_lam1, publicLDParameters_lam2, publicLDParameters_lamInf,
    publicLamInf]
  linarith

end Projections

/-! ## The two `EquilibriumBridge` witnesses -/

/-- `λ_eq := (λ₁ + λ₀)/2`, the equilibrium bridge's intermediate radius. -/
noncomputable def publicLamEq (lam0 lam1 : ℝ) : ℝ := (lam1 + lam0) / 2

/-- `q := M₀ - 1`, the equilibrium bridge's Sobolev order, matched to `thm:MV`'s moment order by
`q + 1 = M₀`. Truncated subtraction is harmless: `M₀ > d/2 + 1 ≥ 1` forces `M₀ ≥ 2`. -/
def publicQ (M0 : ℕ) : ℕ := M0 - 1

/-- `0 < λ_eq`, i.e. `equilibriumClass_of_schwartz`'s `hlam`. -/
theorem publicLamEq_pos {lam0 lam1 : ℝ} (hlam1pos : 0 < lam1) (hlam10 : lam1 < lam0) :
    0 < publicLamEq lam0 lam1 := by
  simp only [publicLamEq]
  linarith

/-- `λ₁ < λ_eq`, i.e. `equilibriumClass_of_schwartz`'s `hlam1` at `P.lam1 = λ₁`. -/
theorem lt_publicLamEq {lam0 lam1 : ℝ} (hlam10 : lam1 < lam0) : lam1 < publicLamEq lam0 lam1 := by
  simp only [publicLamEq]
  linarith

/-- `λ_eq < λ₀`, i.e. `equilibriumClass_of_schwartz`'s `hlt`. -/
theorem publicLamEq_lt {lam0 lam1 : ℝ} (hlam10 : lam1 < lam0) : publicLamEq lam0 lam1 < lam0 := by
  simp only [publicLamEq]
  linarith

/-- `1 < M₀`, from `thm:MV`'s own `M₀ > d/2 + 1` and `d ≥ 0`. -/
theorem one_lt_of_publicMomentOrder {d M0 : ℕ} (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) : 1 < M0 := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have h1 : (1 : ℝ) < (M0 : ℝ) := by linarith
  exact_mod_cast h1

/-- `q + 1 = M₀`: the bridge's moment order is read at the source's own `∑_{|α| ≤ M₀}`. -/
theorem publicQ_add_one {d M0 : ℕ} (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) :
    publicQ M0 + 1 = M0 := by
  have h1 : 1 < M0 := one_lt_of_publicMomentOrder (d := d) hM0
  simp only [publicQ]
  omega

/-- `d < 2q`, i.e. `equilibriumClass_of_schwartz`'s `hq`, free from `thm:MV`'s `M₀ > d/2 + 1`
(which literally says `2M₀ > d + 2`, hence `2(M₀ - 1) > d`). -/
theorem publicQ_spec {d M0 : ℕ} (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) :
    d < 2 * publicQ M0 := by
  have h1 : 1 < M0 := one_lt_of_publicMomentOrder (d := d) hM0
  have hreal : (d : ℝ) + 2 < 2 * (M0 : ℝ) := by linarith
  have hnat : d + 2 < 2 * M0 := by exact_mod_cast hreal
  simp only [publicQ]
  omega

/-- **The equilibrium half of the bridge, discharged constructively.**

`Limit.equilibriumClass_of_schwartz_of_bound_at_lam0` at the two witnesses `λ_eq` and `q`: its
four parameter-side hypotheses `hq`, `hlam`, `hlt`, `hlam1` are supplied from the public data
alone, and — because `q + 1 = M₀` — its analytic hypotheses are read at `thm:MV`'s own moment order
`M₀` and at `thm:MV`'s own radius `λ₀`. What remains are the source's own datum hypotheses: the
displayed `L²`-analytic finiteness, the displayed moment bound, and the smallness threshold. -/
noncomputable def publicEquilibriumClass (d : ℕ) (s lam0 lam1 lam2 : ℝ) (M0 m : ℕ)
    (hd : 1 ≤ d) (hs_lo : 1 / 3 < s) (hs_hi : s < 1)
    (hlam2pos : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hM0 : (d : ℝ) / 2 + 1 < (M0 : ℝ)) (hm : (d : ℝ) + 4 < (m : ℝ))
    (W : LatticeVec d → ℂ) (C_W delta0 : ℝ)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    (hmom : physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) ≤ delta0)
    (hdelta0 : delta0 ≤ bridgeDelta0 d (publicQ M0) (publicLamEq lam0 lam1) C_W) :
    EquilibriumClass (publicLDParameters d s lam1 lam2 m hd hs_lo hs_hi hlam2pos hlam21 hm)
      W C_W (analyticMomentFamilyOfSchwartz f0) := by
  have hq1 : publicQ M0 + 1 = M0 := publicQ_add_one (d := d) hM0
  have hlam1pos : (0 : ℝ) < lam1 := lt_trans hlam2pos hlam21
  refine equilibriumClass_of_schwartz_of_bound_at_lam0 (publicQ_spec (d := d) hM0) _ W C_W
    (publicLamEq_pos hlam1pos hlam10) (publicLamEq_lt hlam10) (lt_publicLamEq hlam10) f0
    ?_ ?_ hdelta0
  · rw [hq1]; exact hfin
  · rw [hq1]; exact hmom

end Limit

end LandauDamping
