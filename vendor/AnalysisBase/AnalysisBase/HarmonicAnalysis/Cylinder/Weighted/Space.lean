import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSq
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Realize

/-!
# The weighted mixed Fourier space, its norm, and the weighted multiplier estimates

Blueprint item 23A — tex A **Def 4.4** (`H_w` and `‖·‖_{H_w}`), **Lemmas 4.5/4.6**,
**Prop 4.7** (the norm axioms), **Props 4.8/4.9** (the two weighted multiplier estimates), and
tex B **Thm 2**.  This is where the weighted functional of item 22 meets the multiplier layer of
item 21: tex A Props 4.8/4.9 and (via `norm_eq_weightedNorm_of_realizes`) tex A §7 are exactly
that interaction.

## Fork F5-A (human-approved 2026-07-26)

`weightedSubspace` is a plain `Submodule ℂ (CylinderL2 d n)` and `weightedNorm` is a plain
function `CylinderL2 d n → ℝ`.  There is **no** new normed type and **no** `NormedAddCommGroup`
instance: the subtype of a `Submodule ℂ (CylinderL2 d n)` already carries the *ambient* `L²` norm,
so a second instance would clash.  The upside is that the source's statements — which are set
inclusions with norm inequalities (tex A Lemmas 5.8/6.7/6.8/6.9) — are expressed *literally*, as
`Submodule` equalities and `≤`s.

## Disclosed weakenings (human-approved 2026-07-26)

* **(h)** the measurability hypothesis `hW : ∀ k, Measurable (W k)` on
  `weightedNorm_eq_toReal_eLpNorm`, `weightedNorm_add_le`, `weightedNorm_eq_zero_iff`,
  `aestronglyMeasurable_weightSymbol`, `norm_eq_weightedNorm_of_realizes`,
  `mem_weightedSubspace_iff_exists_realizes`, `exists_realizes_weightSymbol`,
  `weightedNorm_sq_eq_tsum_integral` and (see below) `weightedSubspace` itself.  No counterpart in
  tex A §§4–7, where the weight lives on `ℤ^d` and measurability is automatic; forced by the
  continuum velocity-frequency leg.  It is **discharged**, not propagated, on every
  Sobolev/Gevrey-level statement.
* **(i)** `weightedNorm` is **total** on `CylinderL2 d n`, with junk value `0` off the space
  (`(⊤ : ℝ≥0∞).toReal = 0`), where the source defines `‖f‖_{H_w}` only for `f ∈ H_w`.  Mitigated:
  the junk-free primitive is the `ℝ≥0∞`-valued `weightedFourierSq` (item 22.17), and **every**
  real-valued statement below either carries `weightedFourierSq W f ≠ ⊤`, or is one of the five
  genuinely unconditional ones (`weightedNorm_nonneg`, `weightedNorm_smul`, `weightedNorm_zero`,
  `weightedNorm_neg`, `norm_eq_weightedNorm_of_realizes`), or is `weightedNorm_eq_toReal_eLpNorm`
  (23.6) — real-valued, unconditional in `f`, and true even at the junk value (`eLpNorm² = ⊤`
  gives `eLpNorm = ⊤`, so both sides are `0`), which is why it can safely underlie every other
  statement's proof without threading a finiteness hypothesis through it.  See the trap on
  `weightedNorm` itself.
* **(j)** tex A **Prop 4.7** ("`f ↦ ‖f‖_{H_w}` is a norm on the vector space `H_w`") is formalized
  as the four named lemmas `weightedNorm_nonneg`, `weightedNorm_smul`, `weightedNorm_add_le`,
  `weightedNorm_eq_zero_iff` rather than by registering a `NormedAddCommGroup` instance — fork
  F5-A, see above.  The same applies to tex A Props 5.7 and 6.6 in the two files above this one.

## Membership is spelled as finiteness of the functional

Every generic real-valued lemma takes `weightedFourierSq W f ≠ ⊤` rather than
`f ∈ weightedSubspace W hW`.  The two are **the same proposition** (`mem_weightedSubspace_iff` is
`Iff.rfl`), so a membership proof can be passed directly; stating it this way keeps the
measurability argument of `weightedSubspace` out of lemmas that do not need it.  At the
Sobolev/Gevrey level the statements are phrased with the subspaces, exactly as the source does.

## Blueprint correction inherited from item 22

`weightedSubspace` takes the measurability hypothesis `hW` as an explicit argument.  The blueprint
planned it total in the weight, on the strength of a measurability-free closure lemma that is in
fact **false** — see `Weighted/CoeffSq.lean`'s module docstring for the counterexample.  Since
`hW` is a `Prop`, proof irrelevance makes the value independent of which proof is supplied
(`weightedSubspace_congr_weight`), and every concrete weight discharges it.

## Normalization

Constant-free throughout; no `Real.pi`, and no statement carries an `n = d` hypothesis.

## Main declarations

* `weightedSubspace` (23.1) — tex A **Def 4.4** / tex B **Thm 2** — with
  `mem_weightedSubspace_iff` (23.2).
* `weightedNorm` (23.3) — tex A **Def 4.4**, norm clause — with `weightedNorm_nonneg` (23.4),
  `ofReal_weightedNorm_sq` (23.5), `weightedNorm_eq_toReal_eLpNorm` (23.6, the workhorse),
  `weightedNorm_smul` (23.7), `weightedNorm_zero` / `weightedNorm_neg` (23.8),
  `weightedNorm_add_le` (23.9, tex A **Lemma 4.6**), `weightedNorm_eq_zero_iff` (23.10, tex A
  **Prop 4.7**), `weightedNorm_le_of_le_mul` (23.11), `norm_le_weightedNorm` (23.12).
* `weightSymbol` (23.13) with `weightSymbol_apply` (23.14),
  `aestronglyMeasurable_weightSymbol` (23.15).
* `weightedCoeffSq_formalCoeff_le` (23.16, tex A **Prop 4.8**),
  `memLp_formalCoeff_of_weighted` (23.17), `weightedNorm_le_of_realizes` (23.18, tex A **Prop
  4.9**), `exists_realizes_mem_weightedSubspace` (23.19, tex A **Prop 4.9** packaged).
* `norm_eq_weightedNorm_of_realizes` (23.20 — the §7 engine),
  `mem_weightedSubspace_iff_exists_realizes` (23.21), `exists_realizes_weightSymbol` (23.22),
  `weightedNorm_sq_eq_tsum_integral` (23.23, the real Bochner display form),
  `weightedFourierSq_congr_weight` / `weightedNorm_congr_weight` /
  `weightedSubspace_congr_weight` (23.24).
-/

namespace CylinderFourier

open MeasureTheory
open scoped ENNReal CylinderFourier

variable {d n : ℕ}

/-! ## Items 23.1–23.2 — the weighted space  [tex A **Def 4.4**, tex B **Thm 2**] -/

/-- **Item 23.1.  The weighted mixed Fourier space** (tex A **Def 4.4**; tex B **Thm 2**):

`H_w := {f ∈ L²(T^d × R^n) : S_w(f) < ∞}`,

realized as a `Submodule ℂ (CylinderL2 d n)`, so that the source's set-level statements
(tex A Lemmas 5.8/6.7/6.8/6.9) are literal `Submodule` equalities and `≤`s.

**No positivity and no `L²`-domination hypothesis** on the weight: closure needs neither, exactly
as tex B Thm 2 is total in the weight.  The measurability argument `hW` is forced (module
docstring, "Blueprint correction"); it is a `Prop`, hence proof-irrelevant.

**Completeness is not claimed** — neither source claims it, and nothing here proves it, so
downstream modules must not assume Banach-space arguments are available. -/
noncomputable def weightedSubspace (W : MixedWeight d n) (hW : ∀ k, Measurable (W k)) :
    Submodule ℂ (CylinderL2 d n) where
  carrier := {f | weightedFourierSq W f ≠ ⊤}
  add_mem' := fun hf hg => weightedFourierSq_add_ne_top hW hf hg
  zero_mem' := by simp
  smul_mem' := fun c _ h => weightedFourierSq_smul_ne_top c h

/-- **Item 23.2.**  Membership in the weighted space *is* finiteness of the weighted functional,
by `rfl`.  This is why every generic lemma below is stated with `weightedFourierSq W f ≠ ⊤`. -/
theorem mem_weightedSubspace_iff {W : MixedWeight d n} {hW : ∀ k, Measurable (W k)}
    {f : CylinderL2 d n} : f ∈ weightedSubspace W hW ↔ weightedFourierSq W f ≠ ⊤ := Iff.rfl

/-! ## Items 23.3–23.8 — the weighted norm and its elementary algebra -/

/-- **Item 23.3.  The weighted mixed Fourier norm** (tex A **Def 4.4**, norm clause):

`‖f‖_{H_w} := S_w(f)^{1/2}`.

**The junk-value trap (disclosed weakening (i)).**  This is *total* on `CylinderL2 d n`: off the
weighted space `weightedFourierSq W f = ⊤`, whose `toReal` is `0`, so

`weightedNorm W f = 0` does **not** imply `f = 0`

without `weightedFourierSq W f ≠ ⊤` — compare the hypothesis of `weightedNorm_eq_zero_iff`.  Any
real-valued statement about `weightedNorm` that omits the finiteness hypothesis is likely
wrong-but-compiling; the junk-free primitive is `weightedFourierSq`, and `ofReal_weightedNorm_sq`
is the bridge. -/
noncomputable def weightedNorm (W : MixedWeight d n) (f : CylinderL2 d n) : ℝ :=
  Real.sqrt (weightedFourierSq W f).toReal

/-- **Item 23.4** (tex A **Prop 4.7**, nonnegativity clause).  Unconditional. -/
theorem weightedNorm_nonneg (W : MixedWeight d n) (f : CylinderL2 d n) :
    0 ≤ weightedNorm W f :=
  Real.sqrt_nonneg _

/-- **Item 23.5.**  The two-way bridge between the `ℝ≥0∞`-valued functional and the real norm, on
the space. -/
theorem ofReal_weightedNorm_sq {W : MixedWeight d n} {f : CylinderL2 d n}
    (hf : weightedFourierSq W f ≠ ⊤) :
    ENNReal.ofReal (weightedNorm W f ^ 2) = weightedFourierSq W f := by
  rw [weightedNorm, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]

/-- **Item 23.6.  The workhorse.**  The weighted norm is the `L²`-norm of the pointwise product
`W · f̂`.  Note it is **unconditional in `f`**: no finiteness hypothesis, both sides being `0`
resp. `⊤`-valued off the space in matching fashion.  Together with `weightedCoeffSq_eq_eLpNorm_sq`
(item 22.16) it reduces the triangle inequality, definiteness and tex A §7 to `eLpNorm` API. -/
theorem weightedNorm_eq_toReal_eLpNorm {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) (f : CylinderL2 d n) :
    weightedNorm W f
      = (eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ)
          * (Fcyl d n f : CoeffIndex d n → ℂ) p) 2 (coeffMeasure d n)).toReal := by
  rw [weightedNorm, weightedFourierSq,
    weightedCoeffSq_eq_eLpNorm_sq hW hWnn (Lp.aestronglyMeasurable (Fcyl d n f)),
    ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg]

/-! ### Items 23.13–23.15 — the weight as a multiplier symbol

Placed here, ahead of their blueprint position, because the measurability of the weight *symbol*
is what supplies the `AEStronglyMeasurable` side conditions of the two `eLpNorm` arguments
below. -/

/-- **Item 23.13.  The weight, read as a multiplier symbol** — the `D2-a` curried-weight →
uncurried-symbol adapter (tex A **Def 7.1/7.3**'s "the coefficient multiplier with symbol
`k ↦ w(k)`", in general form). -/
noncomputable def weightSymbol (W : MixedWeight d n) : MixedSymbol d n :=
  fun p => ((W p.1 p.2 : ℝ) : ℂ)

/-- **Item 23.14.** -/
@[simp]
theorem weightSymbol_apply (W : MixedWeight d n) (p : CoeffIndex d n) :
    weightSymbol W p = ((W p.1 p.2 : ℝ) : ℂ) := rfl

/-- **Item 23.15.**  A per-`k`-measurable weight has an a.e.-strongly-measurable symbol; this
discharges item 21's `hm` (weakening (f)) for every weight symbol. -/
theorem aestronglyMeasurable_weightSymbol {W : MixedWeight d n} (hW : ∀ k, Measurable (W k)) :
    AEStronglyMeasurable (weightSymbol W) (coeffMeasure d n) :=
  (Complex.measurable_ofReal.comp (measurable_weight_uncurry hW)).aestronglyMeasurable

/-- The integrand of `weightedNorm_eq_toReal_eLpNorm` is a.e. strongly measurable.  Infra for the
two `eLpNorm` arguments (`weightedNorm_add_le`, `weightedNorm_eq_zero_iff`). -/
theorem aestronglyMeasurable_weightSymbol_mul {W : MixedWeight d n}
    (hW : ∀ k, Measurable (W k)) (f : CylinderL2 d n) :
    AEStronglyMeasurable (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ)
      * (Fcyl d n f : CoeffIndex d n → ℂ) p) (coeffMeasure d n) :=
  (aestronglyMeasurable_weightSymbol hW).mul (Lp.aestronglyMeasurable (Fcyl d n f))

/-- The `eLpNorm` of the weighted coefficient field is finite exactly on the weighted space. -/
theorem eLpNorm_weightSymbol_mul_ne_top {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) {f : CylinderL2 d n} (hf : weightedFourierSq W f ≠ ⊤) :
    eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ)
      * (Fcyl d n f : CoeffIndex d n → ℂ) p) 2 (coeffMeasure d n) ≠ ⊤ := by
  have hsq : eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ)
      * (Fcyl d n f : CoeffIndex d n → ℂ) p) 2 (coeffMeasure d n) ^ 2 ≠ ⊤ := by
    rw [← weightedCoeffSq_eq_eLpNorm_sq hW hWnn (Lp.aestronglyMeasurable (Fcyl d n f))]
    exact hf
  intro htop
  rw [htop] at hsq
  simp at hsq

/-- **Item 23.7** (tex A **Lemma 4.5**).  Homogeneity, and **stronger than the source** in two
ways: hypothesis-free (tex A Lemma 4.5 assumes `f ∈ H_w`), and valid even at the junk value,
because `ENNReal.toReal_mul` needs no finiteness. -/
theorem weightedNorm_smul (W : MixedWeight d n) (c : ℂ) (f : CylinderL2 d n) :
    weightedNorm W (c • f) = ‖c‖ * weightedNorm W f := by
  rw [weightedNorm, weightedNorm, weightedFourierSq_smul, ENNReal.toReal_mul,
    ← ofReal_norm_eq_enorm, ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg c),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- **Item 23.8** (tex A **Prop 4.7**, the `f = 0 ⇒ ‖f‖ = 0` clause). -/
@[simp]
theorem weightedNorm_zero (W : MixedWeight d n) : weightedNorm W (0 : CylinderL2 d n) = 0 := by
  rw [weightedNorm, weightedFourierSq_zero]
  simp

/-- **Item 23.8** (tex B **Thm 2**'s negation clause, at norm level). -/
theorem weightedNorm_neg (W : MixedWeight d n) (f : CylinderL2 d n) :
    weightedNorm W (-f) = weightedNorm W f := by
  rw [weightedNorm, weightedNorm, weightedFourierSq_neg]

/-! ## Items 23.9–23.12 — the sharp triangle inequality, definiteness, domination -/

/-- **Item 23.9** (tex A **Lemma 4.6**).  The **sharp** triangle inequality — constant `1`, not
`weightedFourierSq_add_le`'s crude `4`:

`‖f + g‖_{H_w} ≤ ‖f‖_{H_w} + ‖g‖_{H_w}`.

The source proves this by building the auxiliary `ℓ²` sequence `a_f(k) = (2π)^{d/2}w(k)f̂(k)`; via
item 22.16 it is `eLpNorm_add_le`, i.e. the same argument with the `(2π)^{d/2}` absent by the
`F0-native` convention and with no sequence.  Carries the disclosed measurability hypothesis (h)
and, unlike the crude bound, nonnegativity of the weight. -/
theorem weightedNorm_add_le {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) {f g : CylinderL2 d n} (hf : weightedFourierSq W f ≠ ⊤)
    (hg : weightedFourierSq W g ≠ ⊤) :
    weightedNorm W (f + g) ≤ weightedNorm W f + weightedNorm W g := by
  have hcong : eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ)
        * (Fcyl d n (f + g) : CoeffIndex d n → ℂ) p) 2 (coeffMeasure d n)
      = eLpNorm ((fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ)
            * (Fcyl d n f : CoeffIndex d n → ℂ) p)
          + fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ)
            * (Fcyl d n g : CoeffIndex d n → ℂ) p) 2 (coeffMeasure d n) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_add (Fcyl d n f) (Fcyl d n g)] with p hp
    rw [map_add, hp, Pi.add_apply, Pi.add_apply, mul_add]
  rw [weightedNorm_eq_toReal_eLpNorm hW hWnn, weightedNorm_eq_toReal_eLpNorm hW hWnn,
    weightedNorm_eq_toReal_eLpNorm hW hWnn, hcong,
    ← ENNReal.toReal_add (eLpNorm_weightSymbol_mul_ne_top hW hWnn hf)
      (eLpNorm_weightSymbol_mul_ne_top hW hWnn hg)]
  refine ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨eLpNorm_weightSymbol_mul_ne_top hW hWnn hf,
      eLpNorm_weightSymbol_mul_ne_top hW hWnn hg⟩) ?_
  exact eLpNorm_add_le (by norm_num)

/-- **Item 23.10** (tex A **Prop 4.7**, definiteness clause).  On the weighted space, and for a
**positive** weight, the weighted norm vanishes only at `0`.

The source's proof is verbatim this: every summand vanishes, `w(k) > 0`, hence `f̂ ≡ 0`, hence
`f = 0` by Fourier uniqueness in `L²` (item 16.2).  tex A Def 4.1's positivity is used exactly
here and nowhere else. -/
theorem weightedNorm_eq_zero_iff {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWpos : ∀ k η, 0 < W k η) {f : CylinderL2 d n} (hf : weightedFourierSq W f ≠ ⊤) :
    weightedNorm W f = 0 ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, weightedNorm_zero]⟩
  rw [weightedNorm_eq_toReal_eLpNorm hW fun k η => (hWpos k η).le] at h
  have hzero : eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ)
      * (Fcyl d n f : CoeffIndex d n → ℂ) p) 2 (coeffMeasure d n) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp h with h0 | htop
    · exact h0
    · exact absurd htop
        (eLpNorm_weightSymbol_mul_ne_top hW (fun k η => (hWpos k η).le) hf)
  rw [eLpNorm_eq_zero_iff (by norm_num)] at hzero
  have hcoeff : (Fcyl d n f : CoeffIndex d n → ℂ) =ᵐ[coeffMeasure d n] 0 := by
    filter_upwards [hzero] with p hp
    rw [Pi.zero_apply] at hp ⊢
    rcases mul_eq_zero.mp hp with hw | hfz
    · exact absurd (Complex.ofReal_eq_zero.mp hw) (hWpos p.1 p.2).ne'
    · exact hfz
  have hzero' : (Fcyl d n (0 : CylinderL2 d n) : CoeffIndex d n → ℂ)
      =ᵐ[coeffMeasure d n] 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℂ 2 (coeffMeasure d n)
  exact fourier_uniqueness d n (hcoeff.trans hzero'.symm)

/-- The shared `ℝ≥0∞ → ℝ` step of the two domination estimates: an inequality between weighted
functionals with a squared constant becomes an inequality between weighted norms with that
constant. -/
theorem weightedNorm_le_of_weightedFourierSq_le {W₁ W₂ : MixedWeight d n} {C : ℝ} (hC : 0 ≤ C)
    {f g : CylinderL2 d n}
    (hle : weightedFourierSq W₁ g ≤ ENNReal.ofReal C ^ 2 * weightedFourierSq W₂ f)
    (hf : weightedFourierSq W₂ f ≠ ⊤) : weightedNorm W₁ g ≤ C * weightedNorm W₂ f := by
  have htop : ENNReal.ofReal C ^ 2 * weightedFourierSq W₂ f ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness) hf
  have h1 : (weightedFourierSq W₁ g).toReal ≤ C ^ 2 * (weightedFourierSq W₂ f).toReal := by
    have h2 := ENNReal.toReal_mono htop hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC] at h2
  calc weightedNorm W₁ g = Real.sqrt (weightedFourierSq W₁ g).toReal := rfl
    _ ≤ Real.sqrt (C ^ 2 * (weightedFourierSq W₂ f).toReal) := Real.sqrt_le_sqrt h1
    _ = C * weightedNorm W₂ f := by
        rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC, weightedNorm]

/-- **Item 23.11** (tex B **Thm 2**'s domination clause, at norm level):

`W₁ ≤ C·W₂  ⟹  ‖f‖_{H_{W₁}} ≤ C ‖f‖_{H_{W₂}}`  for `f ∈ H_{W₂}`.

The constant is bound outside `f` in the type; the source's `0 ≤ W₁` is dropped as unnecessary
(see item 22.9). -/
theorem weightedNorm_le_of_le_mul {W₁ W₂ : MixedWeight d n} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k η, W₁ k η ≤ C * W₂ k η) {f : CylinderL2 d n}
    (hf : weightedFourierSq W₂ f ≠ ⊤) : weightedNorm W₁ f ≤ C * weightedNorm W₂ f :=
  weightedNorm_le_of_weightedFourierSq_le hC (weightedFourierSq_le_of_le_mul hC h f) hf

/-- Monotonicity of the weighted **norm** in the weight, on the larger space.  The shared engine of
the Sobolev/Gevrey norm-monotonicity statements (tex A Lemmas 6.8/6.9, norm clauses); the
finiteness hypothesis is essential, since `weightedNorm` is junk-valued off the space. -/
theorem weightedNorm_mono_weight {W₁ W₂ : MixedWeight d n} (h : ∀ k η, W₁ k η ≤ W₂ k η)
    {f : CylinderL2 d n} (hf : weightedFourierSq W₂ f ≠ ⊤) :
    weightedNorm W₁ f ≤ weightedNorm W₂ f :=
  Real.sqrt_le_sqrt (ENNReal.toReal_mono hf (weightedFourierSq_mono_weight h f))

/-- **Item 23.12** (tex A **Def 4.2** consequence, `H_w ⊆ L²`):

`‖f‖_{L²} ≤ ‖f‖_{H_w}`  for an `L²`-dominating weight.

Constant `1`; the `(2π)^{d/2}` of the box normalization is absent by the `F0-native` convention. -/
theorem norm_le_weightedNorm {W : MixedWeight d n} (hW1 : ∀ k η, 1 ≤ W k η)
    {f : CylinderL2 d n} (hf : weightedFourierSq W f ≠ ⊤) : ‖f‖ ≤ weightedNorm W f := by
  have h1 : (‖f‖ₑ ^ 2).toReal ≤ (weightedFourierSq W f).toReal :=
    ENNReal.toReal_mono hf (enorm_sq_le_weightedFourierSq hW1 f)
  rw [ENNReal.toReal_pow, ← ofReal_norm_eq_enorm, ENNReal.toReal_ofReal (norm_nonneg f)] at h1
  calc ‖f‖ = Real.sqrt (‖f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg f)).symm
    _ ≤ Real.sqrt (weightedFourierSq W f).toReal := Real.sqrt_le_sqrt h1
    _ = weightedNorm W f := rfl

/-! ## Items 23.16–23.19 — the weighted multiplier estimates  [tex A **Props 4.8/4.9**] -/

/-- **Item 23.16** (tex A **Prop 4.8**, coefficient level):

`V(k, η)|m(k, η)| ≤ C W(k, η)  ⟹  𝓜(V · m f̂) ≤ C² S_W(f)`.

Hypothesis-free in measurability, positivity of `W` and summability; `C` is bound **outside** `k`,
`η` and `f` in the type.  Both `(2π)^d`s are absent — in the source they cancel. -/
theorem weightedCoeffSq_formalCoeff_le {V W : MixedWeight d n} {m : MixedSymbol d n} {C : ℝ}
    (hC : 0 ≤ C) (hV : ∀ k η, 0 ≤ V k η)
    (h : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)), V k η * ‖m (k, η)‖ ≤ C * W k η)
    (f : CylinderL2 d n) :
    weightedCoeffSq V (formalCoeff m f) ≤ ENNReal.ofReal C ^ 2 * weightedFourierSq W f := by
  rw [weightedCoeffSq, weightedFourierSq, weightedCoeffSq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun η => ?_
  have hpt : ENNReal.ofReal (V k η) * ‖m (k, η)‖ₑ
      ≤ ENNReal.ofReal C * ENNReal.ofReal (W k η) := by
    rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (hV k η), ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (h k η)
  calc ENNReal.ofReal (V k η) ^ 2 * ‖formalCoeff m f (k, η)‖ₑ ^ 2
      = (ENNReal.ofReal (V k η) * ‖m (k, η)‖ₑ) ^ 2
          * ‖(Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ₑ ^ 2 := by
        rw [formalCoeff_apply, enorm_mul, mul_pow, mul_pow]
        ring
    _ ≤ (ENNReal.ofReal C * ENNReal.ofReal (W k η)) ^ 2
          * ‖(Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ₑ ^ 2 := by gcongr
    _ = ENNReal.ofReal C ^ 2 * (ENNReal.ofReal (W k η) ^ 2
          * ‖(Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ₑ ^ 2) := by
        rw [mul_pow]; ring

/-- **Item 23.17** (tex A **Prop 4.8**'s `ℓ²` clause, and step 1 of **Prop 4.9**).  The source's
own two-step argument: the weighted estimate is finite, and `V ≥ 1` turns that into finiteness of
the *unweighted* functional, which is membership in `L²`. -/
theorem memLp_formalCoeff_of_weighted {V W : MixedWeight d n} {m : MixedSymbol d n} {C : ℝ}
    (hm : AEStronglyMeasurable m (coeffMeasure d n)) (hC : 0 ≤ C) (hV1 : ∀ k η, 1 ≤ V k η)
    (h : ∀ k η, V k η * ‖m (k, η)‖ ≤ C * W k η) {f : CylinderL2 d n}
    (hf : weightedFourierSq W f ≠ ⊤) : MemLp (formalCoeff m f) 2 (coeffMeasure d n) := by
  have hVne : weightedCoeffSq V (formalCoeff m f) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hf)
      (weightedCoeffSq_formalCoeff_le hC (fun k η => le_trans zero_le_one (hV1 k η)) h f)
  refine memLp_coeffMeasure_of_tsum_lintegral_lt_top (aestronglyMeasurable_formalCoeff hm f) ?_
  rw [← weightedCoeffSq_one]
  exact ne_top_of_le_ne_top hVne (weightedCoeffSq_mono_weight (fun k η => hV1 k η) _)

/-- **Item 23.18** (tex A **Prop 4.9**, estimate clause).  **Stronger than the source**: it bounds
*every* realization `g` of `m` on `f`, not only the constructed one, needs no measurability of `m`,
and `C` is bound outside `f` and `g` in the type. -/
theorem weightedNorm_le_of_realizes {V W : MixedWeight d n} {m : MixedSymbol d n} {C : ℝ}
    (hC : 0 ≤ C) (hV : ∀ k η, 0 ≤ V k η) (h : ∀ k η, V k η * ‖m (k, η)‖ ≤ C * W k η)
    {f g : CylinderL2 d n} (hr : Realizes m f g) (hf : weightedFourierSq W f ≠ ⊤) :
    weightedFourierSq V g ≠ ⊤ ∧ weightedNorm V g ≤ C * weightedNorm W f := by
  have hVg : weightedFourierSq V g = weightedCoeffSq V (formalCoeff m f) :=
    weightedCoeffSq_congr_ae V hr
  have hle : weightedFourierSq V g ≤ ENNReal.ofReal C ^ 2 * weightedFourierSq W f := by
    rw [hVg]
    exact weightedCoeffSq_formalCoeff_le hC hV h f
  exact ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hf) hle,
    weightedNorm_le_of_weightedFourierSq_le hC hle hf⟩

/-- **Item 23.19** (tex A **Prop 4.9**, packaged): a symbol dominated by `C W / V` is realized on
every `f ∈ H_W`, the realization lies in `H_V`, and its `H_V`-norm is `≤ C‖f‖_{H_W}`.

Uniqueness of `g` is item 21.10 `realize_unique`, kept separate so the `∃!` is not entangled with
the estimate.  Carries weakening (f)'s `hm`, which has no counterpart in tex A Prop 4.9 (whose
symbol lives on `ℤ^d`). -/
theorem exists_realizes_mem_weightedSubspace (d n : ℕ) {V W : MixedWeight d n}
    (m : MixedSymbol d n) (hm : AEStronglyMeasurable m (coeffMeasure d n)) {C : ℝ} (hC : 0 ≤ C)
    (hV1 : ∀ k η, 1 ≤ V k η) (h : ∀ k η, V k η * ‖m (k, η)‖ ≤ C * W k η)
    {f : CylinderL2 d n} (hf : weightedFourierSq W f ≠ ⊤) :
    ∃ g : CylinderL2 d n, Realizes m f g ∧ weightedFourierSq V g ≠ ⊤
      ∧ weightedNorm V g ≤ C * weightedNorm W f := by
  refine ⟨multiplierApply m f (memLp_formalCoeff_of_weighted hm hC hV1 h hf), ?_, ?_, ?_⟩
  · exact realizes_multiplierApply m f _
  · exact (weightedNorm_le_of_realizes hC (fun k η => le_trans zero_le_one (hV1 k η)) h
      (realizes_multiplierApply m f _) hf).1
  · exact (weightedNorm_le_of_realizes hC (fun k η => le_trans zero_le_one (hV1 k η)) h
      (realizes_multiplierApply m f _) hf).2

/-! ## Items 23.20–23.24 — the multiplier ↔ space bridge (the §7 engine) -/

/-- **Item 23.20.  The §7 engine** — the general form of tex A **Lemmas 7.2 and 7.4**:

`‖g‖_{L²} = ‖f‖_{H_w}`  whenever `g` realizes the weight symbol `w(D)` on `f`.

**No finiteness hypothesis is needed**: if a realization exists then `f` is automatically in the
weighted space (that is `mem_weightedSubspace_iff_exists_realizes`'s ⇐ direction).  Instantiated
at the Sobolev and Gevrey weights in the two files above. -/
theorem norm_eq_weightedNorm_of_realizes {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) {f g : CylinderL2 d n}
    (hr : Realizes (weightSymbol W) f g) : ‖g‖ = weightedNorm W f := by
  rw [← norm_Fcyl d n g, Lp.norm_def, weightedNorm_eq_toReal_eLpNorm hW hWnn]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [hr] with p hp
  rw [hp, formalCoeff_apply, weightSymbol_apply]

/-- **Item 23.21.**  `H_w` **is the domain of the multiplier `w(D)`** — the honest content that
tex A §7's two lemmas presuppose.  Uniqueness of the witness is item 21.10. -/
theorem mem_weightedSubspace_iff_exists_realizes {W : MixedWeight d n}
    (hW : ∀ k, Measurable (W k)) (hWnn : ∀ k η, 0 ≤ W k η) {f : CylinderL2 d n} :
    f ∈ weightedSubspace W hW ↔ ∃ g : CylinderL2 d n, Realizes (weightSymbol W) f g := by
  rw [mem_weightedSubspace_iff]
  constructor
  · intro hf
    have key : (∑' k : Fin d → ℤ, ∫⁻ η : EuclideanSpace ℝ (Fin n),
        ‖formalCoeff (weightSymbol W) f (k, η)‖ₑ ^ 2) = weightedFourierSq W f := by
      rw [weightedFourierSq, weightedCoeffSq]
      refine tsum_congr fun k => lintegral_congr fun η => ?_
      rw [formalCoeff_apply, weightSymbol_apply, enorm_mul,
        ← ofReal_norm_eq_enorm ((W k η : ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hWnn k η), mul_pow]
    refine ⟨multiplierApply (weightSymbol W) f ?_, realizes_multiplierApply _ _ _⟩
    refine memLp_coeffMeasure_of_tsum_lintegral_lt_top
      (aestronglyMeasurable_formalCoeff (aestronglyMeasurable_weightSymbol hW) f) ?_
    rw [key]
    exact hf
  · rintro ⟨g, hr⟩
    have hcong : eLpNorm (fun p : CoeffIndex d n => ((W p.1 p.2 : ℝ) : ℂ)
          * (Fcyl d n f : CoeffIndex d n → ℂ) p) 2 (coeffMeasure d n)
        = eLpNorm ((Fcyl d n g : CoeffL2 d n) : CoeffIndex d n → ℂ) 2 (coeffMeasure d n) := by
      refine (eLpNorm_congr_ae ?_).symm
      filter_upwards [hr] with p hp
      rw [hp, formalCoeff_apply, weightSymbol_apply]
    rw [weightedFourierSq,
      weightedCoeffSq_eq_eLpNorm_sq hW hWnn (Lp.aestronglyMeasurable (Fcyl d n f)), hcong,
      ← Lp.enorm_def]
    finiteness

/-- **Item 23.22.**  The packaged tex A **Lemma 7.2/7.4** shape, in general weight form: for
`f ∈ H_w` the multiplier `w(D)f` is realized as an element of `L²`, **and** its `L²`-norm equals
`‖f‖_{H_w}`. -/
theorem exists_realizes_weightSymbol {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) {f : CylinderL2 d n} (hf : weightedFourierSq W f ≠ ⊤) :
    ∃ g : CylinderL2 d n, Realizes (weightSymbol W) f g ∧ ‖g‖ = weightedNorm W f := by
  obtain ⟨g, hr⟩ := (mem_weightedSubspace_iff_exists_realizes (hW := hW) hWnn).mp hf
  exact ⟨g, hr, norm_eq_weightedNorm_of_realizes hW hWnn hr⟩

/-- **Item 23.23.**  tex A **Def 4.3**'s own real, **Bochner** display form, mixed and
constant-free:

`‖f‖²_{H_w} = ∑ₖ ∫ w(k, η)² |f̂(k, η)|² dη`.

Recovered for free from item 15.1 `plancherel` applied to the realization `w(D)f`, rather than by
a second Tonelli→Fubini argument.  This is the form downstream estimates manipulate; the `ℝ≥0∞`
form `weightedFourierSq` remains the primitive. -/
theorem weightedNorm_sq_eq_tsum_integral {W : MixedWeight d n} (hW : ∀ k, Measurable (W k))
    (hWnn : ∀ k η, 0 ≤ W k η) {f : CylinderL2 d n} (hf : weightedFourierSq W f ≠ ⊤) :
    weightedNorm W f ^ 2
      = ∑' k : Fin d → ℤ, ∫ η : EuclideanSpace ℝ (Fin n),
          W k η ^ 2 * ‖(Fcyl d n f : CoeffIndex d n → ℂ) (k, η)‖ ^ 2 := by
  obtain ⟨g, hr, hnorm⟩ := exists_realizes_weightSymbol hW hWnn hf
  rw [← hnorm, plancherel d n g]
  refine tsum_congr fun k => integral_congr_ae ?_
  filter_upwards [ae_slice_of_ae_coeffMeasure hr k] with η hη
  rw [hη, formalCoeff_apply, weightSymbol_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hWnn k η), mul_pow]

/-- **Item 23.24.**  Pointwise-equal weights give the same functional.  Load-bearing for tex A
Lemma 6.7's "consequently `S_{G^{s,0,σ}} = S_{H^σ}`, `G^{s,0,σ} = H^σ`, with equal norms". -/
theorem weightedFourierSq_congr_weight {W₁ W₂ : MixedWeight d n} (h : ∀ k η, W₁ k η = W₂ k η) :
    weightedFourierSq (d := d) (n := n) W₁ = weightedFourierSq W₂ := by
  have hfun : W₁ = W₂ := funext fun k => funext fun η => h k η
  rw [hfun]

/-- **Item 23.24** (norm clause). -/
theorem weightedNorm_congr_weight {W₁ W₂ : MixedWeight d n} (h : ∀ k η, W₁ k η = W₂ k η) :
    weightedNorm (d := d) (n := n) W₁ = weightedNorm W₂ := by
  have hfun : W₁ = W₂ := funext fun k => funext fun η => h k η
  rw [hfun]

/-- **Item 23.24** (space clause).  The measurability arguments are proof-irrelevant. -/
theorem weightedSubspace_congr_weight {W₁ W₂ : MixedWeight d n} (h : ∀ k η, W₁ k η = W₂ k η)
    (hW₁ : ∀ k, Measurable (W₁ k)) (hW₂ : ∀ k, Measurable (W₂ k)) :
    weightedSubspace W₁ hW₁ = weightedSubspace W₂ hW₂ := by
  have hfun : W₁ = W₂ := funext fun k => funext fun η => h k η
  subst hfun
  rfl

end CylinderFourier
