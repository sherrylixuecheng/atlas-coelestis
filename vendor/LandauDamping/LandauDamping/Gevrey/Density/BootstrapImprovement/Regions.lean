/-
# The region indicators, the `ℓ`-summand, and the four region terms — P13 items 2–5

Packet P13 (`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`), `sec:P13-elem`, the
bookkeeping half of `lem:P13-split`.  Nothing here is an estimate: every statement is an identity
between already-defined objects, or the summability that licenses one
(`rem:P13-split-is-bookkeeping`).

## Why the `ℓ`-summand gets its own definition

`Density.THL` (`Reaction/Transfer.lean:526`) and `Density.assembly_flat`'s `hsplit`
(`Assembly.lean:352-363`) both spell out the same four-factor `ℓ`-summand in full, differing only
in which region indicator multiplies it.  `nlSummand` is that summand with the indicator factored
out, written character-for-character against those two bodies, so that the split identities below
are `mul_assoc` bookkeeping and not a `ring_nf` fight.  `THL_eq_indHL` and `Tnl_eq_hsplit_rhs` are
the machine checks that the transcription held.

## The two-way split is the landed convention, the three-way split is the source's

The source states the partition three ways (`eq:P13-regions`: `1_HL + 1_LH + 1_HH = 1`), but every
landed estimate in the density tree is stated at `HL` versus `¬HL` (correction C2 of
`Gevrey/Density/Splitting.lean`).  Both are carried here: `indHL_add_indNotHL` is the two-way
identity at the **ℂ**-valued indicator the integrands actually use, and `indLH_add_indHH`
transports P11's landed `Density.indicator_LH_add_indicator_HH` — which is `ℝ`-valued and indexed
over the *lattice* variable — to the same ℂ-valued, `ξ`-indexed spelling.

## Regime

No hypothesis on `(eps, W, rho, A, r)` at all: these are definitions and pointwise identities.  The
one analytic input is `Summable (fun ℓ => ‖nlSummand …‖)`, the source's own standing hypothesis
`ass:P12-standing` / `eq:P10-field-summable`, carried as a named hypothesis on exactly the two
statements that need it and never as a module assumption.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Assembly
import LandauDamping.Gevrey.Density.Reaction.Transfer

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open MultiIndex
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 2 — the four region indicators as ℂ-valued factors, and the two partitions -/

/-- `1_{HL}` as the ℂ-valued factor the integrands carry.  This is **the landed spelling**:
`Density.THL`'s body (`Reaction/Transfer.lean:533-534`) contains exactly
`Set.indicator {p | HLregion k l tau p} (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi`, and `indHL` is
definitionally that term (`indHL_def` below is `rfl`). -/
noncomputable def indHL (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l tau p}
    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi

/-- `1_{HL^c}` as a ℂ-valued factor — the landed spelling of `assembly_flat`'s `hsplit`
(`Assembly.lean:357-358`). -/
noncomputable def indNotHL (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l tau p}
    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi

/-- `1_{LH}` as a ℂ-valued factor (`eq:P13-regions`). -/
noncomputable def indLH (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Set.indicator {p : EuclideanSpace ℝ (Fin d) | LHregion k l tau p}
    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi

/-- `1_{HH}` as a ℂ-valued factor (`eq:P13-regions`). -/
noncomputable def indHH (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Set.indicator {p : EuclideanSpace ℝ (Fin d) | HHregion k l tau p}
    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi

/-- `indHL` is the landed spelling, on the nose. -/
theorem indHL_def (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    indHL k l tau xi
      = Set.indicator {p : EuclideanSpace ℝ (Fin d) | HLregion k l tau p}
          (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi := rfl

/-- `indNotHL` is the landed spelling, on the nose. -/
theorem indNotHL_def (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    indNotHL k l tau xi
      = Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k l tau p}
          (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi := rfl

/-- **`eq:P13-regions`, the two-region half.**  `1_{HL} + 1_{HL^c} = 1` pointwise.

The complementary half of P11's `Density.indicator_LH_add_indicator_HH`, at the **ℂ**-valued
indicator (the landed partition lemma is `ℝ`-valued); together the two give the source's
three-way `1_{HL} + 1_{LH} + 1_{HH} = 1`. -/
theorem indHL_add_indNotHL (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    indHL k l tau xi + indNotHL k l tau xi = 1 := by
  classical
  simp only [indHL, indNotHL, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  by_cases h : HLregion k l tau xi
  · rw [if_pos h, if_neg (not_not_intro h)]; ring
  · rw [if_neg h, if_pos h]; ring

/-- **`lem:P11-partition`, transported.**  `1_{LH} + 1_{HH} = 1_{HL^c}` at the ℂ-valued,
`ξ`-indexed spelling.

The content is P11's landed `Density.indicator_LH_add_indicator_HH` (`Splitting.lean:118`), which
is stated in `ℝ` and with the indicator taken over the *lattice* variable `ℓ`; this is the same
fact at the type and index the integrands of `eq:P13-THL` actually carry.  The partition fact
itself is **not** re-proved: `h` below is the landed lemma, and the rest is transport. -/
theorem indLH_add_indHH (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    indLH k l tau xi + indHH k l tau xi = indNotHL k l tau xi := by
  classical
  have h : Set.indicator {q : LatticeVec d | LHregion k q tau xi} (fun _ => (1 : ℝ)) l
      + Set.indicator {q : LatticeVec d | HHregion k q tau xi} (fun _ => (1 : ℝ)) l
      = Set.indicator {q : LatticeVec d | ¬ HLregion k q tau xi} (fun _ => (1 : ℝ)) l :=
    indicator_LH_add_indicator_HH k tau xi l
  simp only [Set.indicator_apply, Set.mem_setOf_eq] at h
  simp only [indLH, indHH, indNotHL, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
  split_ifs at h ⊢ <;> revert h <;> norm_num

/-- Every region indicator is a contraction: `‖1_S(ξ)‖ ≤ 1`.  Stated for a general set because all
four uses below are the same argument. -/
theorem norm_indicator_one_le_one (S : Set (EuclideanSpace ℝ (Fin d)))
    (xi : EuclideanSpace ℝ (Fin d)) :
    ‖Set.indicator S (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi‖ ≤ 1 := by
  classical
  by_cases h : xi ∈ S
  · simp [h]
  · simp [h]

theorem norm_indHL_le_one (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖indHL k l tau xi‖ ≤ 1 := norm_indicator_one_le_one _ _

theorem norm_indNotHL_le_one (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖indNotHL k l tau xi‖ ≤ 1 := norm_indicator_one_le_one _ _

theorem norm_indLH_le_one (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖indLH k l tau xi‖ ≤ 1 := norm_indicator_one_le_one _ _

theorem norm_indHH_le_one (k l : LatticeVec d) (tau : ℝ) (xi : EuclideanSpace ℝ (Fin d)) :
    ‖indHH k l tau xi‖ ≤ 1 := norm_indicator_one_le_one _ _

/-! ## Item 3 — the `ℓ`-summand of `eq:P13-Hnl`, with the indicator factored out -/

/-- **The `ℓ`-summand of `eq:P13-Hnl`.**

`i(ξ−kτ)·Ê(τ,ℓ)·ς_ε(k−ℓ, ξ−τℓ)·f̂_{k−ℓ}(τ, ξ−τℓ)`.

Written character-for-character against the body of `Density.THL`
(`Reaction/Transfer.lean:535-538`) and of `assembly_flat`'s `hsplit` (`Assembly.lean:359-363`)
with the region indicator removed, so that `THL_eq_indHL` and `Tnl_eq_hsplit_rhs` below hold by
`mul_assoc` alone.  It carries no `P`: the summand does not mention the parameter packet. -/
noncomputable def nlSummand (eps : ℝ) (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (A : ℝ → FieldTrace.MixedCoeffField d d) (tau : ℝ) (k : LatticeVec d)
    (xi : EuclideanSpace ℝ (Fin d)) (l : {l : LatticeVec d // l ≠ 0}) : ℂ :=
  cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
      (fieldSymbol W (rho tau) l.1)
    * ((sepsSymbol eps (k - l.1) (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
    * A tau (k - l.1) (xi - tau • latticeToEuclidean l.1)

/-! ## Item 4 — the nonlinear source and its four region terms -/

set_option linter.unusedVariables false in
/-- **`eq:P13-Hnl`.**  The full nonlinear source term of the repaired exact decomposition,

`H^{nl}_ε(t,k) = −∫₀^t ∫_{ℝ^d} Θ_ε(tk−ξ)·r(k,ξ)·∑_{ℓ≠0} (ℓ-summand) dξ dτ`,

at the generic outer regularizer `r` of correction C2 (`Density.THL`'s own convention).

`P` is carried for signature fidelity with `Density.THL` and for uniformity with every theorem
below; the integrand does not mention it. -/
noncomputable def Hnl (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : LatticeVec d) : ℂ :=
  -∫ tau in Set.Ioc (0 : ℝ) t, ∫ xi : EuclideanSpace ℝ (Fin d),
    (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ)
      * r k xi
      * ∑' l : {l : LatticeVec d // l ≠ 0}, nlSummand eps W rho A tau k xi l

set_option linter.unusedVariables false in
/-- **`eq:P13-THL`, complementary region.**  The `HL^c` part of `eq:P13-Hnl` — P11's `T_nl`, the
term `Density.assembly_flat`'s `hsplit` constrains and `Density.Nb_easy_flat_le` bounds.

`Tnl_eq_hsplit_rhs` is the machine check that this is *syntactically* that `hsplit`'s right-hand
side at the flat regularizer. -/
noncomputable def Tnl (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : LatticeVec d) : ℂ :=
  -∫ tau in Set.Ioc (0 : ℝ) t, ∫ xi : EuclideanSpace ℝ (Fin d),
    (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ)
      * r k xi
      * ∑' l : {l : LatticeVec d // l ≠ 0},
          indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l

set_option linter.unusedVariables false in
/-- **`eq:P13-THL` at `1_{LH}`.**  The `LH` term of the source's three-way split. -/
noncomputable def TLH (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : LatticeVec d) : ℂ :=
  -∫ tau in Set.Ioc (0 : ℝ) t, ∫ xi : EuclideanSpace ℝ (Fin d),
    (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ)
      * r k xi
      * ∑' l : {l : LatticeVec d // l ≠ 0},
          indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l

set_option linter.unusedVariables false in
/-- **`eq:P13-THL` at `1_{HH}`.**  The `HH` term of the source's three-way split. -/
noncomputable def THH (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : LatticeVec d) : ℂ :=
  -∫ tau in Set.Ioc (0 : ℝ) t, ∫ xi : EuclideanSpace ℝ (Fin d),
    (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ)
      * r k xi
      * ∑' l : {l : LatticeVec d // l ≠ 0},
          indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l

/-- **R1, the transcription check for `Density.THL`.**  The landed reaction term is the
`indHL`-weighted `nlSummand` sum, with no reassociation beyond `mul_assoc`.

If this ever fails, `nlSummand` has drifted from `Reaction/Transfer.lean:535-538` and every split
identity below is unwinnable; fix the definition, not the proof. -/
theorem THL_eq_indHL (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → FieldTrace.MixedCoeffField d d)
    (r : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (k : LatticeVec d) :
    THL P eps W rho A r t k
      = -∫ tau in Set.Ioc (0 : ℝ) t, ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t • latticeToEuclidean k - xi) : ℂ)
            * r k xi
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l := by
  simp only [THL, indHL, nlSummand, mul_assoc]

/-- **R1, the transcription check for `assembly_flat`'s `hsplit`.**  `Density.Tnl` at the flat
regularizer `Π_ε(k)ς_ε(k,ξ)` is *syntactically* the right-hand side that
`Density.assembly_flat` and `Density.assembly_flat_of_P12` constrain their abstract `Tnl` to be
(`Assembly.lean:352-363`), modulo `mul_assoc`.

This is what makes item 7's packaging usable at the call site of `assembly_flat_of_P12`. -/
theorem Tnl_eq_hsplit_rhs (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (rho : ℝ → LatticeVec d → ℂ) (A : ℝ → (Fin d → ℕ) → FieldTrace.MixedCoeffField d d)
    (t' : ℝ) (k' : LatticeVec d) :
    Tnl P eps W rho (fun tau => A tau 0)
        (fun k'' xi => ((Pieps eps k'' * sepsSymbol eps k'' xi : ℝ) : ℂ)) t' k'
      = -∫ tau in Set.Ioc (0 : ℝ) t', ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat eps (t' • latticeToEuclidean k' - xi) : ℂ)
            * ((Pieps eps k' * sepsSymbol eps k' xi : ℝ) : ℂ)
            * ∑' l : {l : LatticeVec d // l ≠ 0},
                Set.indicator {p : EuclideanSpace ℝ (Fin d) | ¬ HLregion k' l.1 tau p}
                    (1 : EuclideanSpace ℝ (Fin d) → ℂ) xi
                  * cdot ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k'))
                      (fieldSymbol W (rho tau) l.1)
                  * ((sepsSymbol eps (k' - l.1)
                      (xi - tau • latticeToEuclidean l.1) : ℝ) : ℂ)
                  * (fun t => A t 0) tau (k' - l.1) (xi - tau • latticeToEuclidean l.1) := by
  simp only [Tnl, indNotHL, nlSummand, mul_assoc]

/-! ## Item 5 — splitting the `ℓ`-sum along the partition -/

/-- Absolute convergence of the `ℓ`-sum survives multiplication by any contraction — in
particular by any of the four region indicators.  This is the only summability input the split
identities need, and it is derived from the source's own standing hypothesis
(`ass:P12-standing`, `eq:P10-field-summable`) rather than reproved. -/
theorem summable_mul_nlSummand {eps : ℝ} {W : LatticeVec d → ℂ} {rho : ℝ → LatticeVec d → ℂ}
    {A : ℝ → FieldTrace.MixedCoeffField d d} {tau : ℝ} {k : LatticeVec d}
    {xi : EuclideanSpace ℝ (Fin d)}
    (hsum : Summable fun l : {l : LatticeVec d // l ≠ 0} => ‖nlSummand eps W rho A tau k xi l‖)
    (c : {l : LatticeVec d // l ≠ 0} → ℂ) (hc : ∀ l, ‖c l‖ ≤ 1) :
    Summable fun l : {l : LatticeVec d // l ≠ 0} => c l * nlSummand eps W rho A tau k xi l := by
  refine Summable.of_norm (hsum.of_nonneg_of_le (fun l => norm_nonneg _) (fun l => ?_))
  calc ‖c l * nlSummand eps W rho A tau k xi l‖
      = ‖c l‖ * ‖nlSummand eps W rho A tau k xi l‖ := norm_mul _ _
    _ ≤ 1 * ‖nlSummand eps W rho A tau k xi l‖ :=
        mul_le_mul_of_nonneg_right (hc l) (norm_nonneg _)
    _ = ‖nlSummand eps W rho A tau k xi l‖ := one_mul _

/-- **`eq:P13-termwise`, the two-region form.**  An absolutely convergent `ℓ`-sum splits along the
partition `1 = 1_{HL} + 1_{HL^c}`.

`hsum` is the source's standing absolute convergence (P08 `lem:P08-NLfourier` /
`eq:P10-field-summable`, quoted by `ass:P12-standing`), carried as a hypothesis and not reproved —
exactly as the source's own proof does. -/
theorem tsum_split_HL (eps : ℝ) (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (A : ℝ → FieldTrace.MixedCoeffField d d) (tau : ℝ) (k : LatticeVec d)
    (xi : EuclideanSpace ℝ (Fin d))
    (hsum : Summable fun l : {l : LatticeVec d // l ≠ 0} => ‖nlSummand eps W rho A tau k xi l‖) :
    ∑' l : {l : LatticeVec d // l ≠ 0}, nlSummand eps W rho A tau k xi l
      = (∑' l : {l : LatticeVec d // l ≠ 0},
            indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
        + ∑' l : {l : LatticeVec d // l ≠ 0},
            indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l := by
  have h1 : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l :=
    summable_mul_nlSummand hsum (fun l => indHL k l.1 tau xi)
      (fun l => norm_indHL_le_one k l.1 tau xi)
  have h2 : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l :=
    summable_mul_nlSummand hsum (fun l => indNotHL k l.1 tau xi)
      (fun l => norm_indNotHL_le_one k l.1 tau xi)
  rw [← Summable.tsum_add h1 h2]
  refine tsum_congr (fun l => ?_)
  have hpart : indHL k l.1 tau xi + indNotHL k l.1 tau xi = 1 := indHL_add_indNotHL k l.1 tau xi
  calc nlSummand eps W rho A tau k xi l
      = 1 * nlSummand eps W rho A tau k xi l := (one_mul _).symm
    _ = (indHL k l.1 tau xi + indNotHL k l.1 tau xi) * nlSummand eps W rho A tau k xi l := by
        rw [hpart]
    _ = indHL k l.1 tau xi * nlSummand eps W rho A tau k xi l
          + indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l := add_mul _ _ _

/-- **`eq:P13-termwise`, the complementary region's own split.**  `1_{HL^c} = 1_{LH} + 1_{HH}`
turns the `HL^c` sum into the source's two remaining sums. -/
theorem tsum_split_notHL (eps : ℝ) (W : LatticeVec d → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (A : ℝ → FieldTrace.MixedCoeffField d d) (tau : ℝ) (k : LatticeVec d)
    (xi : EuclideanSpace ℝ (Fin d))
    (hsum : Summable fun l : {l : LatticeVec d // l ≠ 0} => ‖nlSummand eps W rho A tau k xi l‖) :
    (∑' l : {l : LatticeVec d // l ≠ 0},
        indNotHL k l.1 tau xi * nlSummand eps W rho A tau k xi l)
      = (∑' l : {l : LatticeVec d // l ≠ 0},
            indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l)
        + ∑' l : {l : LatticeVec d // l ≠ 0},
            indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l := by
  have h1 : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      indLH k l.1 tau xi * nlSummand eps W rho A tau k xi l :=
    summable_mul_nlSummand hsum (fun l => indLH k l.1 tau xi)
      (fun l => norm_indLH_le_one k l.1 tau xi)
  have h2 : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      indHH k l.1 tau xi * nlSummand eps W rho A tau k xi l :=
    summable_mul_nlSummand hsum (fun l => indHH k l.1 tau xi)
      (fun l => norm_indHH_le_one k l.1 tau xi)
  rw [← Summable.tsum_add h1 h2]
  refine tsum_congr (fun l => ?_)
  have hpart : indLH k l.1 tau xi + indHH k l.1 tau xi = indNotHL k l.1 tau xi :=
    indLH_add_indHH k l.1 tau xi
  rw [← hpart, add_mul]

end LandauDamping.Density

