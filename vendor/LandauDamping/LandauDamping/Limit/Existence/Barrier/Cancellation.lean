import LandauDamping.Limit.CauchyRepair.Pairing
import LandauDamping.Gevrey.Nonlinear.Cancellation.Realness

/-!
# P20 barrier, items 5–6 — the two symmetries `eq:P00-L2-identity` runs on

`_formalization/p20_apriori_barrier.blueprint.md` §6 items 5 and 6.

The `L²` identity of `lem:P00-L2` — that the quadratic term of `eq:reg-profile` contributes nothing
to `d/dt‖f_ε‖²_{L²}` — is bought with exactly two symmetries, and this module supplies both. They
are the last purely algebraic ingredients of the barrier: everything after them (item 7 onwards) is
analysis.

## The two facts

1. **`S_ε` is self-adjoint for the coefficient pairing** (`coeffPairing_Seps_symm`). The source
   moves `S_ε` across the `L²` inner product at `:362` citing `lem:P04-S-basic`; here the pairing is
   `Limit.coeffPairing`, a `tsum` of Bochner integrals, and the move is the pointwise identity
   `conj(a)·(σ_ε b) = conj(σ_ε a)·b`, which holds because `σ_ε` is **real**.
2. **The regularized field is real, given that `Ŵ` and the datum are conjugate-symmetric**
   (`fieldCoeff_conj`). This is `Limit.bareFieldCoeff_conj` composed with the regularizer, and it is
   the second live consumer of `MATH-P08-Wreal` that the blueprint's §7.3 point 2 predicts.

## What was read before being cited, and what it actually supplied

**`CylinderFourier.inner_multiplier_real_symm` does not transport, and it was never going to.** It
is the same mathematical fact — a real-symbol Fourier multiplier is self-adjoint — but it is stated
on `CylinderL2 d d`, for **four** elements related in pairs by the multiplier, under **four**
`ProfileSliceRegular` hypotheses, and it reaches the coefficient side through
`plancherel_inner_sourceNormalized` and then cancels the resulting `(2π)^d`. Every one of those
three costs is an artefact of starting from an `L²` class rather than from coefficients:
`Limit.coeffPairing` **is** the `tsum`-integral by definition, so no Plancherel step exists, no
constant appears, and the `w` this packet quantifies over carries no regularity bundle at all
(GATE C(C-i) gave it only fibre continuity and interval-integrability). What transports is the
one-line computation at the heart of it — `map_mul` then `Complex.conj_ofReal` — and that is what is
re-run below. The precedent is a **pattern**, not a lemma to invoke.

**`Nonlinear.conjSymmetric_Jeps` supplies item 6's change of variables outright.** The blueprint
sketches `ξ ↦ -ξ` in the heat convolution using `Θ_ε(-x) = Θ_ε(x)` and `Π_ε(-k) = Π_ε(k)`, and
instructs that the landed evenness lemmas be located: they are `FieldTrace.thetaepsHeat_neg` and
`FieldTrace.Pieps_neg`, and the change of variables built on them is already landed as P08's
`Nonlinear.conjSymmetric_Jeps`. So item 6 is one composition, not a construction. The blueprint's
`Limit.fieldCoeff_eq_bareFieldCoeff` was likewise checked rather than assumed: it is genuinely
`rfl` (`Limit/BareField.lean:74`).

## Why `fieldCoeff_conj` is not a duplicate of `Nonlinear.fieldCoeff_conjSymmetric`

The two have the **same conclusion** and different hypotheses on the potential, and the difference
is not cosmetic. `Nonlinear.fieldCoeff_conjSymmetric` (`lem:P08-real`(ii)) assumes `Ŵ` **real**
(`(W ℓ).im = 0`) **and even** (`W (-ℓ) = W ℓ`); this assumes only the single conjugate symmetry
`W (-ℓ) = conj (W ℓ)`. Real-and-even implies conjugate-symmetric and the converse is false —
`W ℓ = i·f(ℓ)` with `f` real and odd is conjugate-symmetric and nowhere real — so the statement
below is strictly stronger. It is stated in this weaker form because that is the form the P15a
cancellation chain carries — `Limit.bareFieldCoeff_conj` and, through it,
`Limit.re_inner_sobolev_shear_eq_re_inner_comm` — and item 7 has to feed it.

## Interval and regime

Both statements are **unconditional in the analytic sense**: every `d`, every `ε` (no `0 < ε`),
every real `t`, every coefficient field. Neither consumes summability, integrability, measurability
or continuity. For `coeffPairing_Seps_symm` that is because the two integrands are *equal as
functions*, so the two `tsum`s of Bochner integrals take the same junk value wherever they diverge;
for `fieldCoeff_conj` it is because the `ξ ↦ -ξ` change of variables underneath it is measure
preserving and so maps the non-integrable case to the non-integrable case.

## Source

`lem:P04-S-basic` of the P04 regularizer packet, cited by
`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex` at `:64` and spent at `:362` inside the
proof of `lem:P00-L2`. **The label was resolved by opening its own tex, not by reading P00's
citation of it**, and the two differ: P00 paraphrases it as four properties, the P04 tex displays
six conclusions, and its self-adjointness proof is Plancherel followed by exactly the symbol-slide
run below. That is the first P04 `alignment:` row in this repository; `LBL-p04-trace` records why
the convention against foreign-packet rows was superseded rather than violated.

`fieldCoeff_conj` carries no source label — the source asserts realness of the field in passing
(`MATH-P08-Wreal`), so what is formalized is the implication from the two source-level symmetries,
exactly as `Limit.bareFieldCoeff_conj` does one layer down.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## Item 5 — `S_ε` is self-adjoint for the coefficient pairing -/

/-- **Blueprint item 5 / `lem:P04-S-basic`, the self-adjointness clause:** the Gaussian
regularizer moves freely across the coefficient pairing,

    ⟪a, S_ε b⟫ = ⟪S_ε a, b⟫ .

**Where the realness is spent, and nowhere else.** `Limit.coeffPairing` conjugates its *first*
slot, so the two integrands are `conj(a)·(σ_ε·b)` and `conj(σ_ε·a)·b = conj(σ_ε)·conj(a)·b`; they
agree iff `conj(σ_ε) = σ_ε`, i.e. exactly at `Complex.conj_ofReal` applied to
`FieldTrace.sepsSymbol`, which is `ℝ`-valued by construction. A complex symbol would leave
`conj σ_ε` on one side and `σ_ε` on the other, and no amount of modulus-level reasoning would
recover the identity.

**No hypothesis of any kind.** The two integrands are equal *as functions* of `η`, hence the two
fibre integrals are equal term by term and the two `tsum`s are equal — including on the divergent
branch, where both take the same Mathlib junk value. This is what makes the item cheap here and
expensive on `CylinderL2` (see the module docstring).

Regime: every `d`, every `ε` — the statement never inspects the sign of `ε`, only the realness of
the symbol — and every pair of coefficient fields.

Faithfulness: **partial**, correcting the blueprint's printed `exact`. `lem:P04-S-basic` displays
**six** conclusions — `S_ε^* = S_ε`, then `S_ε A = A S_ε`, `S_ε B = B S_ε`, `S_ε 𝒟ₜ = 𝒟ₜ S_ε`, then
the two contractions in the `A(t)` and `B(t)` norms — and this is the first alone, the one
`lem:P00-L2` spends. The move to the coefficient carrier is *not* a divergence in the argument: the
source's own proof applies Plancherel and then slides the real symbol between the two coefficient
factors, so the statement below is exactly the line that proof turns on, minus the Plancherel
constant `c_d`, which stands on both sides of the source's display and cancels. -/
theorem coeffPairing_Seps_symm (ε : ℝ) (a b : MixedCoeffField d d) :
    coeffPairing a (Seps ε b) = coeffPairing (Seps ε a) b := by
  rw [coeffPairing_apply, coeffPairing_apply]
  refine tsum_congr fun k => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [Seps_apply, map_mul, Complex.conj_ofReal]
  ring

/-! ## Item 6 — the regularized field coefficient is conjugate-symmetric -/

/-- **Blueprint item 6: the regularized field is real, given that `Ŵ` and the datum are
conjugate-symmetric:**

    𝓕_ε[c](t, −ℓ)_j = conj(𝓕_ε[c](t, ℓ)_j) .

Two steps and no third. `Limit.fieldCoeff_eq_bareFieldCoeff` is definitional
(`fieldCoeff ε W c t = bareFieldCoeff W (Jeps ε c) t`, proved by `rfl`), so it suffices that the
composite regularizer `J_ε` inherits conjugate symmetry from `c`; that is
`Nonlinear.conjSymmetric_Jeps`, the `ξ ↦ -ξ` change of variables in the heat convolution licensed by
the evenness of the two real ingredients `FieldTrace.thetaepsHeat` and `FieldTrace.Pieps`. The
symbol algebra is then `Limit.bareFieldCoeff_conj`'s: three sign flips of which two cancel, the
explicit `ℓ_j` factor against `conj(−i) = i`.

**Strictly weaker hypotheses than the landed `Nonlinear.fieldCoeff_conjSymmetric`**, which assumes
`Ŵ` real *and* even. See the module docstring: real-and-even implies `hWconj` and not conversely,
and `hWconj` is the form the P15a cancellation chain carries.

Regime: every `d`, every `ε`, every real `t` (no sign condition), every `ℓ` including `ℓ = 0`, where
both sides vanish by `FieldTrace.fieldCoeff_zero` and the identity holds uniformly rather than by
cases. No decay, summability or integrability hypothesis on `W` or `c`.

Faithfulness: exact (helper; no source label). The realness of the field, which the source uses
without hypothesis, is obtained here from the two explicit added hypotheses `hWconj` and `hcconj`,
because `ass:P00-potential` as landed carries neither — register entry `MATH-P08-Wreal`, of which
this is the second live consumer. -/
theorem fieldCoeff_conj (ε : ℝ) (W : LatticeVec d → ℂ) (c : MixedCoeffField d d)
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (hcconj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c (-k) (-η) = (starRingEnd ℂ) (c k η)) :
    ∀ (t : ℝ) (l : LatticeVec d) (j : Fin d),
      fieldCoeff ε W c t (-l) j = (starRingEnd ℂ) (fieldCoeff ε W c t l j) := by
  intro t l j
  have hJ : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Jeps ε c (-k) (-η) = (starRingEnd ℂ) (Jeps ε c k η) :=
    Nonlinear.conjSymmetric_Jeps ε ((Nonlinear.conjSymmetric_def c).mpr hcconj)
  rw [fieldCoeff_eq_bareFieldCoeff ε W c t]
  exact bareFieldCoeff_conj W (Jeps ε c) hWconj hJ l j

end

end Limit

end LandauDamping
