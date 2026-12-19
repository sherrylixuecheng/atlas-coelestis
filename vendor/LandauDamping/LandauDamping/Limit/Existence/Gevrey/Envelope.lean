import LandauDamping.Limit.Existence.Gevrey.Gain

/-!
# P20b Layer G2, part 1 — the Gevrey envelope predicate, its algebra, and the data readings

Blueprint items 42–45. `Limit.GevBound lam s G c` is the Gevrey-weighted counterpart of the landed
`Limit.EnvBound`, at one time and one multi-index:

    e^{λ⟨k,η⟩^{s}} · ‖c(k, η)‖ ≤ G    for every mode `k` and every velocity frequency `η`.

The first half of this file is the algebra of that predicate; the second half reads the predicate
off the two landed admissibility classes (items 43–44) and bundles what Part B assumes
(item 45, `Limit.GevData`). Nothing here mentions `ε`, the potential, the shear or a time — the
three term estimates live in `Gevrey/Terms.lean`.

## Two disclosed narrowings, both in the data half

* **Item 44 is per mode.** `Limit.InitialClass.hbddin` is a `BddAbove` **for each `k` separately**,
  so `gevBound_datum` produces a constant depending on `k`. A `GevBound` needs one constant for
  all modes; the mode-uniform form is therefore carried as the hypothesis
  `Limit.GevData.hingev` (its `α = 0` case is `Limit.GevData.hgevin`) rather than derived. The
  alternative — a mode-uniform strengthening of the landed, audited `InitialClass` — would edit a
  landed structure for one constant and was declined.
* **Item 45 is truncated.** `Limit.GevData` states its two envelopes only on
  `multiIndexLeDeg d ⌊P.m⌋`, exactly like the landed `Limit.MomentData`. Part B needs no more:
  `S3RegX`'s decay conjuncts are gated at `|β| ≤ ⌊P.m⌋` and its `ContDiff` conjunct is Part A's.

## Why a `Prop`, and why not a norm

The same reason `Limit.EnvBound` is one, transcribed: the supremum need not be attained or even
finite for a general coefficient field, and `⨆` would take Mathlib's junk value. The Picard
telescope is run against explicit real bounds instead. Unlike the polynomial envelope, the Gevrey
envelope is **not** propagated by a fixed point — Part B's mechanism is that the right-hand side's
Gevrey envelope does not depend on the solution's, so this predicate is only ever *concluded*, never
iterated.

## The one direction that exists between the two envelopes

`GevBound.toEnvBound` converts a Gevrey envelope at a **positive** radius into an `EnvBound` at
*every* nonnegative order, by the landed `Analysis.rpow_mul_exp_neg_rpow_le`. There is no converse
and there can be none — that is `MATH-P20-gevrey-upgrade`'s measured content — so this file states
the one implication and no other.

## Duplicate short names, pre-registered

`GevBound.{nonneg, norm_le, mono, zero, add, sub, sub', const_mul}` are short-name twins of
`EnvBound.{…}`. They are the right names in their own namespace; the collisions are declared in
`Docs/formalization_map/duplicate_declarations.txt` rather than discovered at the gate.
`mono_radius` is *not* `EnvBound.mono_order`'s twin — it shrinks the Gevrey **radius**, where
`mono_order` lowers the polynomial **order** — and the name states that difference.

## Interval and regime

Every `d`, every real `lam`, `s`, `G`. The individual lemmas gate `0 ≤ lam` (for `norm_le`),
`0 < lam`, `0 < s` (for `toEnvBound`) and `lam' ≤ lam` (for `mono_radius`) where they need it and
nowhere else.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, H34–H36
(`GlobalData13.hreg`/`hL2`/`hfinA`) is what the predicate is eventually spent on. The predicate
itself is a class construct of the existence proof and carries no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The predicate -/

/-- **Blueprint item 42 — the Gevrey envelope**, at one time and one multi-index:

    e^{λ⟨k,η⟩^{s}} · ‖c(k, η)‖ ≤ G .

A `Prop`, not a norm — see the module docstring.

Faithfulness: exact (a definition; no source label). -/
def GevBound (lam s G : ℝ) (c : MixedCoeffField d d) : Prop :=
  ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    Real.exp (lam * mixedBracket k η ^ s) * ‖c k η‖ ≤ G

namespace GevBound

variable {lam lam' s G G' : ℝ} {c c' : MixedCoeffField d d}

/-- A Gevrey envelope is nonnegative: its left-hand side is a product of nonnegatives. -/
theorem nonneg (h : GevBound lam s G c) : 0 ≤ G := by
  refine le_trans ?_ (h 0 0)
  exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

/-- At nonnegative radius the Gevrey weight is at least `1`, so a Gevrey envelope bounds the field
itself. -/
theorem norm_le (hlam : 0 ≤ lam) (h : GevBound lam s G c) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) : ‖c k η‖ ≤ G := by
  refine le_trans ?_ (h k η)
  have hw : (1 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := by
    rw [Real.one_le_exp_iff]
    exact mul_nonneg hlam (Real.rpow_nonneg (mixedBracket_nonneg _ _) _)
  nlinarith [norm_nonneg (c k η)]

/-- Enlarging the constant. -/
theorem mono (h : GevBound lam s G c) (hGG : G ≤ G') : GevBound lam s G' c :=
  fun k η => le_trans (h k η) hGG

/-- **Shrinking the radius.** A Gevrey envelope at radius `lam` is one at every smaller nonnegative
radius, with the same constant — the weight only decreases. This is the step item 52 takes when it
replaces `λ₁` by `lam Pp τ`. -/
theorem mono_radius (hlam' : lam' ≤ lam) (_hs : 0 ≤ s) (h : GevBound lam s G c) :
    GevBound lam' s G c := by
  intro k η
  refine le_trans ?_ (h k η)
  have hbr : (0 : ℝ) ≤ mixedBracket k η ^ s :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hexp : Real.exp (lam' * mixedBracket k η ^ s) ≤ Real.exp (lam * mixedBracket k η ^ s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam' hbr)
  exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

/-- **Lowering the Gevrey exponent.** A Gevrey envelope at exponent `s'` is one at every smaller
exponent `s ≤ s'`, at the *same* radius and the *same* constant, because `1 ≤ ⟨k,η⟩` makes
`⟨k,η⟩^{s} ≤ ⟨k,η⟩^{s'}` (`CylinderFourier.mixedBracket_rpow_le_rpow`) and hence the weight only
decreases — for a **nonnegative** radius, which is the only regime the construction uses.

This is the bridge that lets the equilibrium's envelope stay at the source-given exponent `s★`
(`Limit.GevData.hf0gev`, whose exponent is fixed by `ass:P07-f0`) while the *datum*-seeded solution
carrier runs at the public exponent `P.s`: `hf0gev` implies its own `P.s` form for free, but not
conversely.

Note it is **not** `mono_radius`'s twin: that one shrinks the radius at a fixed exponent.

Interval and regime: every `d`, every `0 ≤ lam`, every `s ≤ s'`, every `G`, every field. -/
theorem mono_exponent_down (hlam : 0 ≤ lam) {s' : ℝ} (hss : s ≤ s')
    (h : GevBound lam s' G c) : GevBound lam s G c := by
  intro k η
  refine le_trans ?_ (h k η)
  have hcmp : mixedBracket k η ^ s ≤ mixedBracket k η ^ s' :=
    mixedBracket_rpow_le_rpow hss k η
  have hexp : Real.exp (lam * mixedBracket k η ^ s)
      ≤ Real.exp (lam * mixedBracket k η ^ s') :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcmp hlam)
  exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

/-- The zero field has Gevrey envelope `0`. -/
theorem zero (lam s : ℝ) :
    GevBound lam s 0 (fun _ _ => (0 : ℂ) : MixedCoeffField d d) := by
  intro k η
  simp

/-- The Gevrey envelope of a difference, with the sharp constant `1` on each summand. -/
theorem sub (h : GevBound lam s G c) (h' : GevBound lam s G' c') :
    GevBound lam s (G + G') (c - c') := by
  intro k η
  have hsub : (c - c') k η = c k η - c' k η := rfl
  have hw : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  calc Real.exp (lam * mixedBracket k η ^ s) * ‖(c - c') k η‖
      = Real.exp (lam * mixedBracket k η ^ s) * ‖c k η - c' k η‖ := by rw [hsub]
    _ ≤ Real.exp (lam * mixedBracket k η ^ s) * (‖c k η‖ + ‖c' k η‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw
    _ = Real.exp (lam * mixedBracket k η ^ s) * ‖c k η‖
          + Real.exp (lam * mixedBracket k η ^ s) * ‖c' k η‖ := by ring
    _ ≤ G + G' := add_le_add (h k η) (h' k η)

/-- The Gevrey envelope of a sum, with the sharp constant `1` on each summand. -/
theorem add (h : GevBound lam s G c) (h' : GevBound lam s G' c') :
    GevBound lam s (G + G') (fun k η => c k η + c' k η) := by
  intro k η
  have hw : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  calc Real.exp (lam * mixedBracket k η ^ s) * ‖c k η + c' k η‖
      ≤ Real.exp (lam * mixedBracket k η ^ s) * (‖c k η‖ + ‖c' k η‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ = Real.exp (lam * mixedBracket k η ^ s) * ‖c k η‖
          + Real.exp (lam * mixedBracket k η ^ s) * ‖c' k η‖ := by ring
    _ ≤ G + G' := add_le_add (h k η) (h' k η)

/-- The Gevrey envelope of a pointwise difference, in the `fun k η => … - …` spelling. -/
theorem sub' (h : GevBound lam s G c) (h' : GevBound lam s G' c') :
    GevBound lam s (G + G') (fun k η => c k η - c' k η) := by
  intro k η
  have hw : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  calc Real.exp (lam * mixedBracket k η ^ s) * ‖c k η - c' k η‖
      ≤ Real.exp (lam * mixedBracket k η ^ s) * (‖c k η‖ + ‖c' k η‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw
    _ = Real.exp (lam * mixedBracket k η ^ s) * ‖c k η‖
          + Real.exp (lam * mixedBracket k η ^ s) * ‖c' k η‖ := by ring
    _ ≤ G + G' := add_le_add (h k η) (h' k η)

/-- A scalar multiple. -/
theorem const_mul (h : GevBound lam s G c) (a : ℂ) :
    GevBound lam s (‖a‖ * G) (fun k η => a * c k η) := by
  intro k η
  have hw : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  calc Real.exp (lam * mixedBracket k η ^ s) * ‖a * c k η‖
      = ‖a‖ * (Real.exp (lam * mixedBracket k η ^ s) * ‖c k η‖) := by rw [norm_mul]; ring
    _ ≤ ‖a‖ * G := mul_le_mul_of_nonneg_left (h k η) (norm_nonneg a)

/-- A real scalar multiple, in the spelling the Leibniz sums produce. -/
theorem real_const_mul (h : GevBound lam s G c) {a : ℝ} (ha : 0 ≤ a) :
    GevBound lam s (a * G) (fun k η => (a : ℂ) * c k η) := by
  intro k η
  have hw : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  have hnorm : ‖((a : ℝ) : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  calc Real.exp (lam * mixedBracket k η ^ s) * ‖(a : ℂ) * c k η‖
      = a * (Real.exp (lam * mixedBracket k η ^ s) * ‖c k η‖) := by
        rw [norm_mul, hnorm]; ring
    _ ≤ a * G := mul_le_mul_of_nonneg_left (h k η) ha

/-- **A Gevrey envelope dominates a polynomial one, at every order.**

    ⟨k,η⟩^{q0}‖c(k,η)‖ ≤ ⟨k,η⟩^{q0}·e^{−λ⟨k,η⟩^{s}}·G ≤ C(q0,λ,s)·G ,

with `C(q0,λ,s) = ((q0/s)/λ)^{q0/s}·e^{−q0/s}` the sharp constant of the landed
`Analysis.rpow_mul_exp_neg_rpow_le`. The converse is **false and provably unavailable**
(`MATH-P20-gevrey-upgrade`). -/
theorem toEnvBound {q0 : ℝ} (hq0 : 0 ≤ q0) (hlam : 0 < lam) (hs : 0 < s)
    (h : GevBound lam s G c) :
    EnvBound q0 (((q0 / s / lam) ^ (q0 / s) * Real.exp (-(q0 / s))) * G) c := by
  intro k η
  have hG0 : (0 : ℝ) ≤ G := h.nonneg
  have hbr : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hexp : (0 : ℝ) < Real.exp (lam * mixedBracket k η ^ s) := Real.exp_pos _
  have hpt : ‖c k η‖ ≤ G * Real.exp (-(lam * mixedBracket k η ^ s)) := by
    have hkey := h k η
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
    nlinarith [hkey]
  have hgain := Analysis.rpow_mul_exp_neg_rpow_le (p := q0) (lam := lam) (s := s)
    (u := mixedBracket k η) hq0 hlam hs hbr
  calc mixedBracket k η ^ q0 * ‖c k η‖
      ≤ mixedBracket k η ^ q0 * (G * Real.exp (-(lam * mixedBracket k η ^ s))) :=
        mul_le_mul_of_nonneg_left hpt (Real.rpow_nonneg hbr _)
    _ = G * (mixedBracket k η ^ q0 * Real.exp (-(lam * mixedBracket k η ^ s))) := by ring
    _ ≤ G * ((q0 / s / lam) ^ (q0 / s) * Real.exp (-(q0 / s))) :=
        mul_le_mul_of_nonneg_left hgain hG0
    _ = ((q0 / s / lam) ^ (q0 / s) * Real.exp (-(q0 / s))) * G := by ring

/-- **The pointwise decay form**, which is what items 53–55 integrate: a Gevrey envelope says the
field decays like `G·e^{−λ⟨k,η⟩^{s}}`. -/
theorem norm_le_exp_neg (h : GevBound lam s G c) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖c k η‖ ≤ G * Real.exp (-(lam * mixedBracket k η ^ s)) := by
  have hexp : (0 : ℝ) < Real.exp (lam * mixedBracket k η ^ s) := Real.exp_pos _
  have hkey := h k η
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
  nlinarith [hkey]

end GevBound

/-- **The converse packaging of `GevBound.norm_le_exp_neg`**: a pointwise Gevrey decay bound *is* a
`GevBound`. Used to read an `EquilibriumClass`/`InitialClass` decay hypothesis as an envelope. -/
theorem gevBound_of_norm_le_exp_neg {lam s G : ℝ} {c : MixedCoeffField d d}
    (h : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖c k η‖ ≤ G * Real.exp (-(lam * mixedBracket k η ^ s))) :
    GevBound lam s G c := by
  intro k η
  have hexp : (0 : ℝ) < Real.exp (lam * mixedBracket k η ^ s) := Real.exp_pos _
  have hkey := h k η
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp] at hkey
  nlinarith [hkey]

/-- **A finite sum of Gevrey-bounded fields is Gevrey-bounded**, with the sum of the constants —
the shape every Leibniz expansion in Layer G2 needs. -/
theorem gevBound_finsetSum {lam s : ℝ} {ι : Type*} (t : Finset ι)
    {G : ι → ℝ} {c : ι → MixedCoeffField d d} (h : ∀ i ∈ t, GevBound lam s (G i) (c i)) :
    GevBound lam s (∑ i ∈ t, G i) (fun k η => ∑ i ∈ t, c i k η) := by
  intro k η
  have hw : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  calc Real.exp (lam * mixedBracket k η ^ s) * ‖∑ i ∈ t, c i k η‖
      ≤ Real.exp (lam * mixedBracket k η ^ s) * ∑ i ∈ t, ‖c i k η‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
    _ = ∑ i ∈ t, Real.exp (lam * mixedBracket k η ^ s) * ‖c i k η‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ t, G i := Finset.sum_le_sum fun i hi => h i hi k η

/-! ## Item 43 — the equilibrium's zeroth fibre has a Gevrey envelope

Strictly easier than the landed `Limit.envBound_equilibrium_zero`, which spends the Gevrey factor
on a polynomial weight; here it is kept. -/

/-- **Blueprint item 43 — `ass:P07-f0`'s Gevrey budget, read as a `GevBound`.**

    e^{λ₁⟨k,η⟩^{s★}}·‖f⁰_0(k,η)‖ ≤ G₀ .

Three ingredients, all fields of `Limit.EquilibriumClass`: the family is supported on the zero mode
(`hf0hom`), the zero mode's fibre *is* `f̂⁰` (`hf0hat`), and `hG0bd` is exactly this inequality on
that fibre — with the mode's bracket collapsing to the Japanese bracket by the landed
`Limit.mixedBracket_zero_mode`.

Unlike `Limit.envBound_equilibrium_zero`, **nothing is spent**: `hG0bd` already carries the Gevrey
weight, so no `Analysis.rpow_mul_exp_neg_rpow_le` step is needed. The `⟨ζ⟩‖∇f̂⁰(ζ)‖` summand of `hG0bd` is
discarded (it is nonnegative), which is the only inequality in the proof.

Interval and regime: every `d`, every admissible parameter tuple, every mode and every velocity
frequency. No time, no `ε`.

Faithfulness: exact. -/
theorem gevBound_equilibrium_zero {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) :
    GevBound P.lam1 P.sstar EC.G0 (f0 0) := by
  have hG0 : (0 : ℝ) ≤ EC.G0 := by
    have hb := EC.hG0bd 0
    have hnn : (0 : ℝ)
        ≤ ‖EC.f0hat 0‖ + jbr (0 : EuclideanSpace ℝ (Fin d)) * ‖EC.gradf0hat 0‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg (jbr_pos _).le (norm_nonneg _))
    have hprod : (0 : ℝ)
        ≤ Real.exp (P.lam1 * jbr (0 : EuclideanSpace ℝ (Fin d)) ^ P.sstar)
            * (‖EC.f0hat 0‖ + jbr (0 : EuclideanSpace ℝ (Fin d)) * ‖EC.gradf0hat 0‖) :=
      mul_nonneg (Real.exp_pos _).le hnn
    linarith
  intro k η
  by_cases hk : k = 0
  · subst hk
    rw [mixedBracket_zero_mode]
    have hval : f0 0 (0 : LatticeVec d) η = EC.f0hat η := (EC.hf0hat η).symm
    rw [hval]
    have hgrad : (0 : ℝ) ≤ jbr η * ‖EC.gradf0hat η‖ :=
      mul_nonneg (jbr_pos η).le (norm_nonneg _)
    calc Real.exp (P.lam1 * jbr η ^ P.sstar) * ‖EC.f0hat η‖
        ≤ Real.exp (P.lam1 * jbr η ^ P.sstar)
            * (‖EC.f0hat η‖ + jbr η * ‖EC.gradf0hat η‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ EC.G0 := EC.hG0bd η
  · rw [EC.hf0hom 0 k hk η, norm_zero, mul_zero]
    exact hG0

/-! ## Item 44 — the datum's Gevrey envelope, mode by mode -/

/-- **Blueprint item 44 — the initial datum's Gevrey envelope at one mode.**

    ∃ G ≥ 0, ∀ η, e^{λ₁⟨k,η⟩^{s}}·‖f̂^in_0(k,η)‖ ≤ G .

`InitialClass.hbddin` bounds the fibre against the full Sobolev–Gevrey weight
`⟨k,ξ⟩^{σ+b+5}·e^{λ₁⟨k,ξ⟩^{s}}`, which dominates the bare Gevrey factor because
`⟨k,ξ⟩ ≥ 1` and `σ + b + 5 ≥ 0` (`Limit.zero_le_weight_order`).

⚠ **This is per mode `k`, with no uniformity in `k`** — `hbddin` is a `BddAbove` for each `k`
separately, and the constant it produces depends on `k`. A `Limit.GevBound` needs **one** constant
for all modes, so the mode-uniform form is carried as a hypothesis instead, by
`Limit.GevData.hingev` (whose `α = 0` case is `Limit.GevData.hgevin`). See the module docstring's
disclosure paragraph.

Interval and regime: every `d`, every admissible parameter tuple, every mode. No time, no `ε`.

Faithfulness: weaker: the datum's Gevrey envelope is assumed uniform in the mode;
`InitialClass.hbddin` supplies it only mode-by-mode. -/
theorem gevBound_datum {P : LDParameters d} {f_in : (Fin d → ℕ) → MixedCoeffField d d}
    {lam' : ℝ} (IC : InitialClassAt P lam' f_in) (k : LatticeVec d) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ η : EuclideanSpace ℝ (Fin d),
      Real.exp (lam' * mixedBracket k η ^ P.s) * ‖f_in 0 k η‖ ≤ G := by
  obtain ⟨S, hS⟩ := IC.hbddin k
  refine ⟨S, ?_, ?_⟩
  · refine le_trans ?_ (hS (Set.mem_range_self 0))
    exact mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  · intro η
    have hdef : sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k η
        = mixedBracket k η ^ (P.sigma + P.b + 5)
            * Real.exp (lam' * mixedBracket k η ^ P.s) := rfl
    have hpoly : (1 : ℝ) ≤ mixedBracket k η ^ (P.sigma + P.b + 5) :=
      one_le_mixedBracket_rpow (zero_le_weight_order P) k η
    have hw : Real.exp (lam' * mixedBracket k η ^ P.s)
        ≤ sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k η := by
      rw [hdef]
      nlinarith [(Real.exp_pos (lam' * mixedBracket k η ^ P.s)).le]
    refine le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) ?_
    exact hS (Set.mem_range_self η)

/-! ## Item 45 — the Gevrey data bundle -/

/-- **Blueprint item 45 — the Gevrey half of the existence data.**

Two mode-**uniform** pointwise Gevrey envelopes, one for the equilibrium's velocity moments and one
for the datum's, both at the fixed radius `λ₁` and both **only on the truncated range**
`|α| ≤ ⌊m⌋`.

**The two exponents differ, and the difference is the source's.** `hf0gev` is at `s★`, the
*equilibrium*'s exponent (`ass:P07-f0` measures `f⁰` at `e^{λ₀|∇_v|}`); `hingev` is at `s`, the
**public datum exponent `thm:MV` measures `h^in` at and states scattering at**. The solution
carrier is built at `s`, and `hf0gev` feeds it through `GevBound.mono_exponent_down` — the
equilibrium's `s★`-envelope implies its own `s`-form for free, at the same radius and constant,
and not conversely. `MATH-MAIN-same-exponent` records why the datum side may not be at `s★`.

The truncated range is deliberate and matches item 18's `Limit.MomentData`: Part B never needs
more, because `S3RegX`'s decay conjuncts are gated at `|β| ≤ ⌊m⌋` and its `ContDiff` conjunct is
Part A's business.

`hingev` at `α = 0` (`GevData.hgevin`) is the **mode-uniform** datum envelope that item 44's
per-mode statement cannot supply; carrying it here rather than strengthening the landed
`Limit.InitialClass` is the pre-approved branch (see item 44's docstring).

Faithfulness: weaker: the same divergence as item 18, on the finite range — the source states
Gevrey decay of the equilibrium's velocity moments in `L²` (`eq:P00-equilibrium`) and of the datum
through `X_*` (`def:P00-Xast`), not as pointwise mode-uniform envelopes. -/
structure GevData (d : ℕ) (P : LDParameters d) (Gf0 Gin : ℝ)
    (f0 f_in : (Fin d → ℕ) → MixedCoeffField d d) : Prop where
  /-- The equilibrium's velocity moments carry a Gevrey envelope at radius `λ₁`, on the truncated
  range. -/
  hf0gev : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), GevBound P.lam1 P.sstar Gf0 (f0 α)
  /-- The datum's velocity moments carry a Gevrey envelope at radius `λ₁` and the **public
  exponent `P.s`**, on the truncated range. Its `α = 0` case is the mode-uniform hypothesis item
  44 discloses. -/
  hingev : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), GevBound P.lam1 P.s Gin (f_in α)

namespace GevData

variable {P : LDParameters d} {Gf0 Gin : ℝ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}

/-- The zero multi-index is always in the truncated range. -/
theorem zero_mem_range (P : LDParameters d) :
    (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
  rw [mem_multiIndexLeDeg]
  simp

/-- **The mode-uniform datum envelope**, item 44's disclosed hypothesis, read off `hingev`. -/
theorem hgevin (GD : GevData d P Gf0 Gin f0 f_in) :
    GevBound P.lam1 P.s Gin (f_in 0) :=
  GD.hingev 0 (zero_mem_range P)

/-- **The equilibrium's zeroth-moment envelope**, the `α = 0` case of `hf0gev`. -/
theorem hgevf0 (GD : GevData d P Gf0 Gin f0 f_in) :
    GevBound P.lam1 P.sstar Gf0 (f0 0) :=
  GD.hf0gev 0 (zero_mem_range P)

theorem Gf0_nonneg (GD : GevData d P Gf0 Gin f0 f_in) : 0 ≤ Gf0 := GD.hgevf0.nonneg

theorem Gin_nonneg (GD : GevData d P Gf0 Gin f0 f_in) : 0 ≤ Gin := GD.hgevin.nonneg

end GevData

end

end Limit

end LandauDamping
