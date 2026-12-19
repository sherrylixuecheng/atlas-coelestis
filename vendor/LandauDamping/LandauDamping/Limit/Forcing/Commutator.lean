import LandauDamping.Limit.CauchyRepair.Cancellation
import LandauDamping.Gevrey.Symbols

/-!
# P21 Part B, branch (β) — the exact skew cancellation at an **arbitrary real weight**

`Limit/CauchyRepair/Cancellation.lean` proves `lem:P15a-exact-cancel` on the coefficient carrier at
the one weight P15a needed, the Sobolev symbol `⟨k, η⟩^q`. This module states and proves the same
identity at an **arbitrary real weight function** `Ψ : ℤ^d × ℝ^d → ℝ`, and then specializes it to
the Gevrey symbol `LandauDamping.symbolB P t = exp(λ(t)⟨k,η⟩^s)·⟨k,η⟩^{σ+1}`, which is the weight
`eq:P08-main` pairs at.

## Why this is the whole of P08's box-level apparatus, on this carrier

GATE P21-A resolved to branch (β): `eq:P08-main`'s bound is proved directly on the coefficient
carrier and `Nonlinear.MainData` is not inhabited (`DEC-P21-forcing-carrier`). The **only** thing
P08's `CylinderL2` apparatus — the box lift `ulift`, the descent, the drift gates `hIBP`, `hdecay`,
`hper`, `hureal`, `htransport` — exists to produce is the exact skew cancellation `lem:P08-drift`:
that pairing `𝖡 w` against `𝖡(Φ·𝒟ₜ w)` leaves **exactly** the commutator, with the top-order
self-paired term having real part not merely bounded but *zero*.

`Limit.re_inner_symbolB_shear_eq_re_inner_comm` below is that statement at the Gevrey weight, and
it is proved by the Fourier-side involution argument of `Cancellation.lean` — no integration by
parts, no periodic representative, no smooth box lift. It is the coefficient-carrier replacement
for the whole of `MainData`'s H7/H8/H10 block.

## The generalization is free, and this was measured before it was written

Blueprint risk 2 (`run_acceleration.md` §8.1's hazard — "binder churn" is a claim about someone
else's proof body) asked whether `Limit.sobolevWeight_shearDot_dt_eq` and
`Limit.re_inner_sobolev_shear_eq_re_inner_comm` inspect the weight beyond its being a real number.
Both bodies were read in full first. They do not:

* `sobolevWeight_shearDot_dt_eq` touches the weight in exactly two places — `Complex.ofReal_sub`
  (the only use of realness: `((a - b : ℝ) : ℂ) = (a : ℂ) - (b : ℂ)`, which is how "add and subtract
  the shifted weight" is spelled) and `ring`. The `rpow` is an atom throughout.
* `re_inner_sobolev_shear_eq_re_inner_comm` reaches the weight only *through* that lemma and through
  `Limit.re_tsum_integral_shear_pairing_eq_zero`, which is stated at an **arbitrary** coefficient
  field: the involution `shearOrbit` and `Limit.shearPairing_orbit` need `E(−ℓ) = conj(E(ℓ))` and
  `conj(p_j) = −p_j`, and nothing at all about the field being paired.

So the weight is never inspected beyond being a real number, and the proofs below are the landed
ones with `mixedBracket k η ^ q` replaced by `Ψ k η` — no new mathematics, and no new hypothesis.
`Limit.weightMulCoeff_bracket_rpow` and `Limit.commCoeffW_bracket_rpow` record that the landed
order-`q` objects are literally (by `rfl`) the `Ψ`-forms at `Ψ = ⟨·,·⟩^q`, so nothing is lost and
the two developments cannot drift apart.

## Positivity is not used

`LandauDamping.symbolB_pos` says `0 < B(t; k, η)`, and the cancellation does **not** need it: the
identity holds at every real-valued `Ψ`, sign-changing or vanishing. Positivity is what makes the
weight a genuine Gevrey symbol downstream (Bβ6–Bβ8, where `B` is divided by), not what makes the
cancellation work.

## Interval and regime

Every real `t`, with no sign condition, every `d`, every real weight `Ψ`, every field coefficient
family `E` and every coefficient field `g` satisfying the analytic licences. All powers reaching
this module through `symbolB` are `Real.rpow`.

## Sesquilinearity

Mathlib conjugates the **first** slot of `inner`, and the statements below put `conj` on the left
factor to match, exactly as `Cancellation.lean` does; the source writes `⟨w, 𝖡(Φ·𝒟ₜw)⟩` with the
conjugate on `w`, which is the same convention.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `lem:P15a-exact-cancel` (`eq:P15a-exact-cancel`),
generalized off the Sobolev weight; `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`:
`lem:P08-drift`(ii), which is the specialization at `symbolB`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Bβ1 — multiplication by an arbitrary real weight -/

/-- **Multiplication of a coefficient field by a real weight function.**

    (weightMulCoeff Ψ g)(k, η) = Ψ(k, η) · ĝ(k, η) ,

the weight coerced into `ℂ`. This is `Limit.sobolevMulCoeff` with the Sobolev symbol
`⟨k,η⟩^q` replaced by an arbitrary real `Ψ`, and it is what `𝖡 w` is on this carrier once
`Ψ := symbolB P t`.

Total: a definition, no hypotheses. Faithfulness: exact. -/
def weightMulCoeff (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (g : MixedCoeffField d d) :
    MixedCoeffField d d :=
  fun k η => ((Ψ k η : ℝ) : ℂ) * g k η

theorem weightMulCoeff_apply (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    weightMulCoeff Ψ g k η = ((Ψ k η : ℝ) : ℂ) * g k η := rfl

/-- **The landed order-`q` object is this one at `Ψ = ⟨·,·⟩^q`, definitionally.**

`Limit.sobolevMulCoeff q = Limit.weightMulCoeff (fun k η => mixedBracket k η ^ q)` by `rfl`, so
the generalization above loses nothing and the two spellings cannot drift apart. -/
theorem weightMulCoeff_bracket_rpow (q : ℝ) (g : MixedCoeffField d d) :
    weightMulCoeff (fun k η => mixedBracket k η ^ q) g = sobolevMulCoeff q g := rfl

/-! ## Bβ2 — the commutator coefficient at an arbitrary real weight -/

/-- **The commutator coefficient `Ĉ[w]` at an arbitrary real weight.**

    Ĉ_Ψ[w](k, η) = Σ_ℓ Σ_j E(ℓ)_j · p_j(k, η) · (Ψ(k,η) − Ψ(k−ℓ, η−t·ℓ)) · ŵ(k−ℓ, η−t·ℓ) ,

with the streaming symbol `p_j(k,η) = i(η − tk)_j` already at the **outer** frequency (which is
legitimate by `Nonlinear.dtSymbol_shift`, the Fourier form of `𝒟ₜ·Φ = 0`). This is
`Limit.commCoeff` with `⟨k,η⟩^q − ⟨k−ℓ, η−t·ℓ⟩^q` replaced by `Ψ(k,η) − Ψ(k−ℓ, η−t·ℓ)`.

Total: a `tsum`, so no summability is needed to form it; it takes Mathlib's junk value `0` where
the lattice family fails to be summable, and summability is carried as a hypothesis exactly where a
sum is split. Faithfulness: exact. -/
def commCoeffW (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d) : MixedCoeffField d d :=
  fun k η => ∑' l : LatticeVec d, ∑ j : Fin d,
    E l j * Nonlinear.dtSymbol t k η j
      * ((Ψ k η - Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
      * w (k - l) (η - t • latticeToEuclidean l)

theorem commCoeffW_apply (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    commCoeffW Ψ t E w k η
      = ∑' l : LatticeVec d, ∑ j : Fin d,
          E l j * Nonlinear.dtSymbol t k η j
            * ((Ψ k η - Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l) := rfl

/-- **The landed order-`q` commutator is this one at `Ψ = ⟨·,·⟩^q`, definitionally.**

`Limit.commCoeff q = Limit.commCoeffW (fun k η => mixedBracket k η ^ q)` by `rfl`. -/
theorem commCoeffW_bracket_rpow (q t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (w : MixedCoeffField d d) :
    commCoeffW (fun k η => mixedBracket k η ^ q) t E w = commCoeff q t E w := rfl

/-! ## Bβ3 — the bookkeeping split at an arbitrary real weight -/

/-- **The split, at an arbitrary real weight.** Multiplying the sheared product by `Ψ(k,η)` and
moving the weight inside the shear costs exactly the commutator:

    Ψ(k,η) · (Φ·𝒟ₜw)^(k,η) = (Φ·𝒟ₜ(Ψ w))^(k,η) + Ĉ_Ψ[w](k,η) .

This is `Limit.sobolevWeight_shearDot_dt_eq` with the Sobolev symbol replaced by `Ψ`, and the proof
is that proof: the identity is termwise (add and subtract `Ψ(k−ℓ, η−t·ℓ)` inside the lattice sum),
the symbol moves to the outer frequency by `Nonlinear.dtSymbol_shift`, and the *only* property of
the weight used is that `((a − b : ℝ) : ℂ) = (a : ℂ) − (b : ℂ)`.

What is not free is splitting one `tsum` into two, so the two summability hypotheses `h1`, `h2` are
carried, exactly as at the Sobolev weight — they are the absolute convergence of the two halves at
the single point `(k, η)`.

Regime: every real `t` (no sign condition), every `d`, every real `Ψ`, every `E`, `w`, `k`, `η`.

Faithfulness: exact. -/
theorem weight_shearDot_dt_eq (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d))
    (h1 : Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
        * w (k - l) (η - t • latticeToEuclidean l))
    (h2 : Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((Ψ k η - Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
        * w (k - l) (η - t • latticeToEuclidean l)) :
    ((Ψ k η : ℝ) : ℂ)
        * shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * w k' η') k η
      = shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * weightMulCoeff Ψ w k' η') k η
        + commCoeffW Ψ t E w k η := by
  classical
  -- the first right-hand summand, with the symbol moved to the outer frequency
  have hfirst : shearDot t E
        (fun j k' η' => Nonlinear.dtSymbol t k' η' j * weightMulCoeff Ψ w k' η') k η
      = ∑' l : LatticeVec d, ∑ j : Fin d,
          E l j * Nonlinear.dtSymbol t k η j
            * ((Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l) := by
    rw [shearDot_apply]
    refine tsum_congr fun l => Finset.sum_congr rfl fun j _ => ?_
    rw [Nonlinear.dtSymbol_shift, weightMulCoeff_apply]
    ring
  -- the termwise identity: add and subtract the shifted weight
  have hterm : ∀ l : LatticeVec d,
      ((Ψ k η : ℝ) : ℂ) * (∑ j : Fin d,
          E l j * (Nonlinear.dtSymbol t (k - l) (η - t • latticeToEuclidean l) j
            * w (k - l) (η - t • latticeToEuclidean l)))
        = (∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * ((Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
              * w (k - l) (η - t • latticeToEuclidean l))
          + ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * ((Ψ k η - Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
              * w (k - l) (η - t • latticeToEuclidean l) := by
    intro l
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nonlinear.dtSymbol_shift, Complex.ofReal_sub]
    ring
  rw [hfirst, commCoeffW_apply, shearDot_apply, ← tsum_mul_left, ← Summable.tsum_add h1 h2]
  exact tsum_congr hterm

/-! ## Bβ4 — `eq:P15a-exact-cancel` at an arbitrary real weight -/

/-- **The exact cancellation at an arbitrary real weight.** Pairing `Ψ g` against
`Ψ · (Φ·𝒟ₜ g)` leaves **exactly** the commutator:

    Re ⟨Ψ g , Ψ (Φ·𝒟ₜ g)⟩ = Re ⟨Ψ g , Ĉ_Ψ[g]⟩ .

This is `Limit.re_inner_sobolev_shear_eq_re_inner_comm` with the Sobolev symbol `⟨k,η⟩^q` replaced
by an arbitrary real `Ψ`, and the proof is that proof verbatim. **Nothing is estimated and nothing
is lost:** the top-order self-paired term is not merely bounded but exactly zero, so one derivative
is gained by the commutator and one spent by `𝒟ₜ`, net zero.

## Why the weight may be arbitrary

Blueprint risk 2, resolved by reading the two landed bodies first. The weight enters only through
`Limit.weight_shearDot_dt_eq` (Bβ3, which uses realness once, as `Complex.ofReal_sub`) and through
`Limit.re_tsum_integral_shear_pairing_eq_zero`, which is stated at an **arbitrary** coefficient
field and whose involution argument turns on `E(−ℓ) = conj(E(ℓ))` and `conj(p_j) = −p_j` alone.
Positivity, monotonicity, growth and smoothness of `Ψ` are all unused.

## Hypotheses

`h1`, `h2` are Bβ3's two pointwise summability licences, needed at every `(k, η)` because splitting
one `tsum` into two is not free. `hconj`, `hmeas`, `hint`, `habs` are
`Limit.re_tsum_integral_shear_pairing_eq_zero`'s, at the *weighted* field `weightMulCoeff Ψ g` —
that is the field the top-order term is a self-pairing of. `hIA`, `hIC`, `hSC` are the absolute
convergence that licenses splitting the `η`-integral and the `k`-sum into their two halves.

Nonvacuous: at `E = 0` every hypothesis holds and both sides are `0`, at every `Ψ`.

Regime: every real `t` (no sign condition), every `d`, every real-valued `Ψ`.

**Faithfulness: weaker** — the *identity* is the source's, exactly, but it is stated under **nine**
hypotheses `lem:P15a-exact-cancel` does not carry, inherited verbatim from the landed order-`q`
form. One is mathematical: `hconj`, the conjugate symmetry of the field coefficient, which the
source asserts as a fact ("`Φ` is real-valued") rather than a hypothesis — this repository cannot
derive it (`MATH-P08-Wreal`, `MATH-P08-conjsym-open`), and `Limit.bareFieldCoeff_conj` supplies it
from source-level facts. The other eight are analytic licences that the source's standing
`g, 𝒟ₜ g ∈ L²` supplies but never states: `h1`, `h2` (the pointwise summability of the split),
`hmeas`, `hint`, `habs` (the licences at the weighted field), and `hIA`, `hIC`, `hSC`
(integrability of each half of the `η`-integral and summability of the `k`-sum of the commutator
half). Generalizing the weight adds none of them and removes none of them. -/
theorem re_inner_weight_shear_eq_re_inner_comm
    (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d)
    (hconj : ∀ (l : LatticeVec d) (j : Fin d), E (-l) j = (starRingEnd ℂ) (E l j))
    (h1 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Summable fun l : LatticeVec d => ∑ j : Fin d,
        E l j * Nonlinear.dtSymbol t k η j
          * ((Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * g (k - l) (η - t • latticeToEuclidean l))
    (h2 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Summable fun l : LatticeVec d => ∑ j : Fin d,
        E l j * Nonlinear.dtSymbol t k η j
          * ((Ψ k η - Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * g (k - l) (η - t • latticeToEuclidean l))
    (hmeas : ∀ k l : LatticeVec d,
      AEStronglyMeasurable (shearPairingIntegrand t E (weightMulCoeff Ψ g) k l)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ k : LatticeVec d,
      (∑' l : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ‖shearPairingIntegrand t E (weightMulCoeff Ψ g) k l η‖ₑ) ≠ ⊤)
    (habs : Summable fun p : LatticeVec d × LatticeVec d =>
      ‖shearPairing t E (weightMulCoeff Ψ g) p.1 p.2‖)
    (hIA : ∀ k : LatticeVec d,
      Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
          ∑' l : LatticeVec d, shearPairingIntegrand t E (weightMulCoeff Ψ g) k l η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hIC : ∀ k : LatticeVec d,
      Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
          (starRingEnd ℂ) (weightMulCoeff Ψ g k η) * commCoeffW Ψ t E g k η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSC : Summable fun k : LatticeVec d => ∫ η : EuclideanSpace ℝ (Fin d),
      (starRingEnd ℂ) (weightMulCoeff Ψ g k η) * commCoeffW Ψ t E g k η) :
    (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (weightMulCoeff Ψ g k η)
          * (((Ψ k η : ℝ) : ℂ)
              * shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * g k' η') k η)).re
      = (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (weightMulCoeff Ψ g k η) * commCoeffW Ψ t E g k η).re := by
  classical
  -- Bβ3's split, with the top-order half recognized as the pairing integrand of the involution
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (starRingEnd ℂ) (weightMulCoeff Ψ g k η)
            * (((Ψ k η : ℝ) : ℂ)
                * shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * g k' η') k η)
        = (∑' l : LatticeVec d, shearPairingIntegrand t E (weightMulCoeff Ψ g) k l η)
          + (starRingEnd ℂ) (weightMulCoeff Ψ g k η) * commCoeffW Ψ t E g k η := by
    intro k η
    have hA : shearDot t E
          (fun j k' η' => Nonlinear.dtSymbol t k' η' j * weightMulCoeff Ψ g k' η') k η
        = ∑' l : LatticeVec d, ∑ j : Fin d,
            E l j * Nonlinear.dtSymbol t k η j
              * weightMulCoeff Ψ g (k - l) (η - t • latticeToEuclidean l) := by
      rw [shearDot_apply]
      refine tsum_congr fun l => Finset.sum_congr rfl fun j _ => ?_
      rw [Nonlinear.dtSymbol_shift]
      ring
    have hAsum : (starRingEnd ℂ) (weightMulCoeff Ψ g k η)
          * (∑' l : LatticeVec d, ∑ j : Fin d,
              E l j * Nonlinear.dtSymbol t k η j
                * weightMulCoeff Ψ g (k - l) (η - t • latticeToEuclidean l))
        = ∑' l : LatticeVec d, shearPairingIntegrand t E (weightMulCoeff Ψ g) k l η := by
      simp only [shearPairingIntegrand_apply]
      exact tsum_mul_left.symm
    rw [weight_shearDot_dt_eq Ψ t E g k η (h1 k η) (h2 k η), mul_add, hA, hAsum]
  -- the `η`-integral splits into the two halves
  have hstep2 : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (weightMulCoeff Ψ g k η)
            * (((Ψ k η : ℝ) : ℂ)
                * shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * g k' η') k η))
        = (∫ η : EuclideanSpace ℝ (Fin d),
              ∑' l : LatticeVec d, shearPairingIntegrand t E (weightMulCoeff Ψ g) k l η)
          + ∫ η : EuclideanSpace ℝ (Fin d),
              (starRingEnd ℂ) (weightMulCoeff Ψ g k η) * commCoeffW Ψ t E g k η := by
    intro k
    rw [← integral_add (hIA k) (hIC k)]
    exact integral_congr_ae (Filter.Eventually.of_forall (hpt k))
  -- the top-order row is the pairing row, hence summable in `k`
  have hbridge : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d),
          ∑' l : LatticeVec d, shearPairingIntegrand t E (weightMulCoeff Ψ g) k l η)
        = ∑' l : LatticeVec d, shearPairing t E (weightMulCoeff Ψ g) k l := fun k =>
    integral_tsum (fun l => hmeas k l) (hint k)
  have hSA : Summable fun k : LatticeVec d => ∫ η : EuclideanSpace ℝ (Fin d),
      ∑' l : LatticeVec d, shearPairingIntegrand t E (weightMulCoeff Ψ g) k l η :=
    (summable_tsum_shearPairing t E (weightMulCoeff Ψ g) habs).congr fun k => (hbridge k).symm
  -- the involution, at the weighted field
  have hzeroA : (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
      ∑' l : LatticeVec d, shearPairingIntegrand t E (weightMulCoeff Ψ g) k l η).re = 0 := by
    have h11 := re_tsum_integral_shear_pairing_eq_zero (t := t) E (weightMulCoeff Ψ g)
      hconj hmeas hint habs
    have hcong : ∀ k : LatticeVec d,
        (∫ η : EuclideanSpace ℝ (Fin d),
            ∑' l : LatticeVec d, shearPairingIntegrand t E (weightMulCoeff Ψ g) k l η)
          = ∫ η : EuclideanSpace ℝ (Fin d),
              (starRingEnd ℂ) (weightMulCoeff Ψ g k η)
                * (∑' l : LatticeVec d, ∑ j : Fin d,
                    E l j * Nonlinear.dtSymbol t k η j
                      * weightMulCoeff Ψ g (k - l) (η - t • latticeToEuclidean l)) := by
      intro k
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simp only [shearPairingIntegrand_apply]
      exact tsum_mul_left
    rw [tsum_congr hcong]
    exact h11
  rw [tsum_congr hstep2, Summable.tsum_add hSA hSC, Complex.add_re, hzeroA, zero_add]

/-! ## Bβ5 — `lem:P08-drift`(ii): the exact cancellation at the Gevrey symbol `B` -/

/-- **`lem:P08-drift`(ii) on the coefficient carrier.** Pairing `𝖡 g` against `𝖡(Φ·𝒟ₜ g)` at the
Gevrey symbol `B(t; k, η) = exp(λ(t)⟨k,η⟩^s)·⟨k,η⟩^{σ+1}` leaves **exactly** the commutator:

    Re ⟨𝖡 g , 𝖡 (Φ·𝒟ₜ g)⟩ = Re ⟨𝖡 g , Ĉ_B[g]⟩ .

**This is the coefficient-carrier replacement for the whole of `Nonlinear.MainData`'s H7/H8/H10
block** — the exact cancellation that `hIBP`, `hdecay`, `hper`, `hureal` and `htransport` exist to
produce. It is obtained here with no integration by parts, no smooth `2π`-periodic representative,
no box lift and no descent: `Limit.re_inner_weight_shear_eq_re_inner_comm` at `Ψ := symbolB P t`,
whose argument is the `shearOrbit` involution of `Limit/CauchyRepair/Cancellation.lean`.

`LandauDamping.symbolB_pos` is **not** used: the identity holds at every real-valued weight, and
positivity is what makes `B` a Gevrey symbol for the *estimates* downstream, not what makes the
cancellation work.

Regime: every real `t` (no sign condition), every `d`, every `P : LDParameters d`; the weight is
`symbolB P t`, i.e. Gevrey order `s`, radius `λ(t)` and Sobolev order `σ + 1`. All powers are
`Real.rpow`.

Faithfulness: exact relative to `Limit.re_inner_weight_shear_eq_re_inner_comm` — the nine
hypotheses are that theorem's, unchanged, and specializing the weight adds nothing. -/
theorem re_inner_symbolB_shear_eq_re_inner_comm (P : LDParameters d) {t : ℝ}
    (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (hconj : ∀ (l : LatticeVec d) (j : Fin d), E (-l) j = (starRingEnd ℂ) (E l j))
    (h1 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Summable fun l : LatticeVec d => ∑ j : Fin d,
        E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * g (k - l) (η - t • latticeToEuclidean l))
    (h2 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Summable fun l : LatticeVec d => ∑ j : Fin d,
        E l j * Nonlinear.dtSymbol t k η j
          * ((symbolB P t k η
              - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * g (k - l) (η - t • latticeToEuclidean l))
    (hmeas : ∀ k l : LatticeVec d,
      AEStronglyMeasurable (shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ k : LatticeVec d,
      (∑' l : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ‖shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l η‖ₑ) ≠ ⊤)
    (habs : Summable fun p : LatticeVec d × LatticeVec d =>
      ‖shearPairing t E (weightMulCoeff (symbolB P t) g) p.1 p.2‖)
    (hIA : ∀ k : LatticeVec d,
      Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
          ∑' l : LatticeVec d,
            shearPairingIntegrand t E (weightMulCoeff (symbolB P t) g) k l η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hIC : ∀ k : LatticeVec d,
      Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
          (starRingEnd ℂ) (weightMulCoeff (symbolB P t) g k η)
            * commCoeffW (symbolB P t) t E g k η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSC : Summable fun k : LatticeVec d => ∫ η : EuclideanSpace ℝ (Fin d),
      (starRingEnd ℂ) (weightMulCoeff (symbolB P t) g k η)
        * commCoeffW (symbolB P t) t E g k η) :
    (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (weightMulCoeff (symbolB P t) g k η)
          * (((symbolB P t k η : ℝ) : ℂ)
              * shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * g k' η') k η)).re
      = (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (weightMulCoeff (symbolB P t) g k η)
            * commCoeffW (symbolB P t) t E g k η).re :=
  re_inner_weight_shear_eq_re_inner_comm (symbolB P t) E g hconj h1 h2 hmeas hint habs hIA hIC hSC

end

end Limit

end LandauDamping
