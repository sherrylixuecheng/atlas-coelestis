import LandauDamping.Limit.CauchyRepair.ShearLicense
import LandauDamping.Limit.CauchyRepair.UniqDerived
import LandauDamping.Limit.Existence.Barrier.L2Class

/-!
# R9 Stage 2a — the pointwise majorant of the exact-cancellation integrands, **unregularized**

`Limit.CancelLicense` has nine slots.  Two of them (`h1`, `h2`) are lattice summability and are
already derived from a *flat* envelope (`Limit.summable_weightedShear_of_envBound`).  The other
seven are measure-theoretic — Bochner integrability of an `η`-integral and of a `tsum`, absolute
summability over the orbit, and product-measure measurability of `Limit.commCoeff` — and every one
of them is *one integration or one summation* of a single pointwise estimate.  This module is that
estimate.

At `ε > 0` the same programme is `Limit/Existence/Barrier/Energy.lean`'s
`Limit.norm_shearPairingIntegrand_le`, and it spends the Gaussian symbol
`σ_ε = e^{−ε²⟨k,η⟩²}` to buy the decay `⟨k,η⟩^{−2(d+1)}` the `η`-integral and the `k`-sum need.
**`Limit.bareFieldCoeff` has no Gaussian**, which is exactly what
`MATH-P15a-uniqueness-assembly` records as the difficulty.  What replaces it here is not a
substitute symbol but a *stronger hypothesis on the datum*, and it is the only thing this module
asks for:

    ⟨k, η⟩^{2q + 1 + 2ρ} · ‖g(k, η)‖  ≤  S ,        d < ρ .          (★)

Nothing else.  No regularization, no Gevrey weight, no exponential decay, no solution-specific
fact: (★) is a finite-order polynomial envelope, symmetric in whatever field it is asserted of, and
the whole module is a bookkeeping exercise in how much of it each factor spends.

## Where the exponent `2q + 1 + 2ρ` comes from, term by term

The integrand of the top-order pairing is
`conj(⟨k,η⟩^{q} ĝ(k,η)) · Σ_ℓ Σ_j E(ℓ)_j p_j(k,η) ⟨k−ℓ,η−tℓ⟩^{q} ĝ(k−ℓ,η−tℓ)`, and the
commutator's is the same with the weight replaced by `⟨k,η⟩^{q} − ⟨k−ℓ,η−tℓ⟩^{q}`.  Reading the
factors from the right:

* the shifted copy `⟨k−ℓ,·⟩^{q} ĝ(k−ℓ,·)` spends `q`: it is bounded by `S` outright and no decay
  is asked of it, which is what keeps the estimate free of any relation between `k` and `ℓ`;
* the streaming symbol `p_j(k,η)` spends `1` (`Limit.norm_dtSymbol_le`), at the **outer**
  frequency, so it is a constant of the lattice sum;
* the commutator weight `⟨k,η⟩^{q} − ⟨k−ℓ,·⟩^{q}` spends a further `q`, crudely, by
  `|A − B| ≤ A + B ≤ 2A` — **no cancellation is used and none is needed for integrability**;
* the outer copy `⟨k,η⟩^{q} ĝ(k,η)` spends `q`, and what is left over is the decay.

Total spent `2q + 1`; what remains is `2ρ`, i.e. the majorant `⟨k,η⟩^{−2ρ}`, which is integrable in
`η` and summable in `k` exactly for `d < ρ`
(`Limit.integrable_mixedBracket_rpow_neg`, `Limit.summable_integral_mixedBracket_rpow_neg`).

**Both integrands therefore carry the same majorant**, `Λ(ℓ)·C(t,S)·⟨k,η⟩^{−2ρ}`, with `Λ` the
field's lattice row mass and `C` `Limit.cancelMajorantConst`.  That is the module's whole output.

## Interval and regime

Every real `t` with no sign condition and no horizon, every `d`, every Sobolev order `q ≥ 0`, every
`ρ` (the threshold `d < ρ` is *not* read here — it is read by the consumers in
`Limit/BareCancel/License.lean`, which is where the integrals are taken), every lattice mode, every
velocity frequency, every field `E` with finite `ℓ¹` row mass.  The constant `C(t, S)` is bound
outside every quantifier over `k`, `ℓ`, `η`, `j`.

## Source

No source label: these are the pointwise majorants behind the analytic licences that
`eq:P15a-exact-cancel` presupposes.  Register entries `MATH-P15a-uniqueness-assembly` (residuals
(a) and (b)), `MATH-P18-shearsummable-reg`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The lattice row mass of a field -/

/-- **The `ℓ¹` row mass of a field at one lattice site**, `Λ(ℓ) = Σ_j ‖E(ℓ)_j‖`.

The unregularized twin of `Limit.fieldRowMass`, which is defined at the regularized field and
carries `Π_ε`'s finite support inside it.  Here nothing is assumed: summability of `Λ` travels on
the theorems, as `Limit.summable_shearRowMass`. -/
def shearRowMass (E : LatticeVec d → Fin d → ℂ) (l : LatticeVec d) : ℝ :=
  ∑ j : Fin d, ‖E l j‖

theorem shearRowMass_nonneg (E : LatticeVec d → Fin d → ℂ) (l : LatticeVec d) :
    0 ≤ shearRowMass E l :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The row mass is summable exactly when each component is — the hypothesis every consumer of
`Limit.ShearSummable` already carries (`Limit.UnregClass.summable_bareFieldCoeff`). -/
theorem summable_shearRowMass {E : LatticeVec d → Fin d → ℂ}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖) :
    Summable (shearRowMass E) := by
  classical
  exact summable_sum (s := (Finset.univ : Finset (Fin d)))
    (f := fun (j : Fin d) (l : LatticeVec d) => ‖E l j‖) fun j _ => hE j

/-! ## The majorant constant -/

/-- **The constant of the pointwise majorant**, `C(t, S) = 2(1 + |t|)S²`.

The `2` is the crude commutator bound `|A − B| ≤ 2A`; the `(1 + |t|)` is the streaming symbol's own
`t`-growth, which `Limit.norm_dtSymbol_le` carries as a disclosed departure from the source; the
`S²` is one envelope for each of the two copies of the datum. -/
def cancelMajorantConst (t S : ℝ) : ℝ := 2 * (1 + |t|) * S ^ 2

theorem cancelMajorantConst_nonneg (t S : ℝ) : 0 ≤ cancelMajorantConst t S := by
  have : (0 : ℝ) ≤ 1 + |t| := by positivity
  unfold cancelMajorantConst
  positivity

/-! ## The envelope, and how it is spent -/

/-- **Envelope descent.**  An envelope at order `p` is an envelope at every lower order, with the
difference paid out as decay:

    ⟨k,η⟩^{σ}·‖ĝ(k,η)‖  ≤  S·⟨k,η⟩^{τ} ,        whenever  σ − p ≤ τ .

This single inequality is the only way the hypothesis `(★)` is ever used, at four different
`(σ, τ)`, and it is why the module needs no other property of the bracket than `⟨k,η⟩ ≥ 1`.

Faithfulness: exact (helper; no source label). -/
theorem envelope_descent {p S sigma tau : ℝ} {g : MixedCoeffField d d}
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ p * ‖g k η‖ ≤ S)
    (hle : sigma - p ≤ tau) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ sigma * ‖g k η‖ ≤ S * mixedBracket k η ^ tau := by
  have hpos : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  have hS : (0 : ℝ) ≤ S :=
    le_trans (mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg (0 : LatticeVec d) 0) p)
      (norm_nonneg _)) (henv 0 0)
  have hsplit : mixedBracket k η ^ (sigma - p) * mixedBracket k η ^ p
      = mixedBracket k η ^ sigma := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  have hnn : (0 : ℝ) ≤ mixedBracket k η ^ (sigma - p) := Real.rpow_nonneg hpos.le _
  calc mixedBracket k η ^ sigma * ‖g k η‖
      = mixedBracket k η ^ (sigma - p) * (mixedBracket k η ^ p * ‖g k η‖) := by
        rw [← hsplit]; ring
    _ ≤ mixedBracket k η ^ (sigma - p) * S := mul_le_mul_of_nonneg_left (henv k η) hnn
    _ ≤ mixedBracket k η ^ tau * S :=
        mul_le_mul_of_nonneg_right (mixedBracket_rpow_le_rpow hle k η) hS
    _ = S * mixedBracket k η ^ tau := by ring

/-- The Sobolev-rescaled field's norm, unfolded: `‖⟨∇⟩^q ĝ(k,η)‖ = ⟨k,η⟩^{q}·‖ĝ(k,η)‖`. -/
theorem norm_sobolevMulCoeff (q : ℝ) (g : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖sobolevMulCoeff q g k η‖ = mixedBracket k η ^ q * ‖g k η‖ := by
  rw [sobolevMulCoeff_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k η) q)]

/-- The Sobolev-rescaled field is bounded outright by the envelope constant, at every frequency —
the bound the **shifted** copy is read with, where no decay is asked. -/
theorem norm_sobolevMulCoeff_le {q p S : ℝ} {g : MixedCoeffField d d}
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ p * ‖g k η‖ ≤ S)
    (hle : q - p ≤ 0) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖sobolevMulCoeff q g k η‖ ≤ S := by
  have h := envelope_descent (g := g) henv hle k η
  rw [norm_sobolevMulCoeff]
  simpa using h

/-! ## The two pointwise majorants -/

/-- **The pointwise majorant of the top-order pairing integrand.**

    ‖ conj(⟨∇⟩^q ĝ(k,η)) · Σ_j E(ℓ)_j p_j(k,η) ⟨∇⟩^q ĝ(k−ℓ,η−tℓ) ‖
      ≤ Λ(ℓ) · C(t,S) · ⟨k,η⟩^{−2ρ} .

The three factors are read exactly as the module docstring's table says: the shifted copy is
bounded outright, the streaming symbol costs `(1+|t|)⟨k,η⟩` at the **outer** frequency, and the
outer copy spends `q + 1` of the envelope's `2q + 1 + 2ρ` and hands back `⟨k,η⟩^{−(q+2ρ)}`, which
is at most `⟨k,η⟩^{−2ρ}`.

`hint`, `habs` and `hIA` of `Limit.CancelLicense` are each one integration or summation of this.

Faithfulness: exact (helper; no source label). -/
theorem norm_shearPairingIntegrand_le_bare {q t rho S : ℝ} (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    {E : LatticeVec d → Fin d → ℂ} {g : MixedCoeffField d d}
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ (2 * q + 1 + 2 * rho) * ‖g k η‖ ≤ S)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖shearPairingIntegrand t E (sobolevMulCoeff q g) k l η‖
      ≤ shearRowMass E l * cancelMajorantConst t S * mixedBracket k η ^ (-(2 * rho)) := by
  classical
  have hS : (0 : ℝ) ≤ S :=
    le_trans (mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg (0 : LatticeVec d) 0) _)
      (norm_nonneg _)) (henv 0 0)
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have hB0 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hrow : (0 : ℝ) ≤ shearRowMass E l := shearRowMass_nonneg E l
  -- the shifted copy: bounded outright
  have hshift : ∀ (k' : LatticeVec d) (η' : EuclideanSpace ℝ (Fin d)),
      ‖sobolevMulCoeff q g k' η'‖ ≤ S :=
    fun k' η' => norm_sobolevMulCoeff_le henv (by linarith) k' η'
  -- the outer copy, with one bracket of the streaming symbol already absorbed
  have houter : mixedBracket k η * ‖sobolevMulCoeff q g k η‖
      ≤ S * mixedBracket k η ^ (-(2 * rho)) := by
    have h := envelope_descent (g := g) (sigma := q + 1) (tau := -(2 * rho)) henv
      (by linarith) k η
    have hmul : mixedBracket k η * ‖sobolevMulCoeff q g k η‖
        = mixedBracket k η ^ (q + 1) * ‖g k η‖ := by
      rw [norm_sobolevMulCoeff, ← mul_assoc]
      congr 1
      rw [add_comm q 1, Real.rpow_add (mixedBracket_pos k η), Real.rpow_one]
    rw [hmul]
    exact h
  -- the shear sum, with the streaming symbol's bracket kept explicit
  have hsum : ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * sobolevMulCoeff q g (k - l) (η - t • latticeToEuclidean l)‖
      ≤ shearRowMass E l * ((1 + |t|) * mixedBracket k η) * S := by
    calc ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * sobolevMulCoeff q g (k - l) (η - t • latticeToEuclidean l)‖
        ≤ ∑ j : Fin d, ‖E l j * Nonlinear.dtSymbol t k η j
            * sobolevMulCoeff q g (k - l) (η - t • latticeToEuclidean l)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖E l j‖ * ((1 + |t|) * mixedBracket k η) * S := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_dtSymbol_le t k η j) (norm_nonneg _))
            (hshift _ _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (mul_nonneg ht0 hB0))
      _ = shearRowMass E l * ((1 + |t|) * mixedBracket k η) * S := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, shearRowMass]
  calc ‖shearPairingIntegrand t E (sobolevMulCoeff q g) k l η‖
      = ‖sobolevMulCoeff q g k η‖
          * ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * sobolevMulCoeff q g (k - l) (η - t • latticeToEuclidean l)‖ := by
        rw [shearPairingIntegrand_apply, norm_mul, Complex.norm_conj]
    _ ≤ ‖sobolevMulCoeff q g k η‖
          * (shearRowMass E l * ((1 + |t|) * mixedBracket k η) * S) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (mixedBracket k η * ‖sobolevMulCoeff q g k η‖)
          * (shearRowMass E l * ((1 + |t|) * S)) := by ring
    _ ≤ (S * mixedBracket k η ^ (-(2 * rho)))
          * (shearRowMass E l * ((1 + |t|) * S)) := by
        refine mul_le_mul_of_nonneg_right houter ?_
        exact mul_nonneg hrow (mul_nonneg ht0 hS)
    _ ≤ shearRowMass E l * cancelMajorantConst t S * mixedBracket k η ^ (-(2 * rho)) := by
        have hbq : (0 : ℝ) ≤ mixedBracket k η ^ (-(2 * rho)) :=
          Real.rpow_nonneg hB0 _
        unfold cancelMajorantConst
        nlinarith [mul_nonneg hrow hbq, mul_nonneg ht0 (sq_nonneg S)]

/-- **The pointwise majorant of one `ℓ`-term of the commutator pairing.**

    ‖ conj(⟨∇⟩^q ĝ(k,η)) · Σ_j E(ℓ)_j p_j(k,η) (⟨k,η⟩^{q} − ⟨k−ℓ,η−tℓ⟩^{q}) ĝ(k−ℓ,η−tℓ) ‖
      ≤ Λ(ℓ) · C(t,S) · ⟨k,η⟩^{−2ρ} ,

the **same** majorant as the top-order integrand.  No cancellation is used: the commutator weight
is bounded crudely by `⟨k,η⟩^{q} + ⟨k−ℓ,·⟩^{q}`, whose two halves are absorbed by the two forms of
the envelope, and the resulting `2` is already inside `Limit.cancelMajorantConst`.  That is why
the outer copy must spend `2q + 1` here rather than `q + 1`, and it is what fixes the exponent of
the hypothesis `(★)`.

Faithfulness: exact (helper; no source label). -/
theorem norm_commTerm_le_bare {q t rho S : ℝ} (hq : 0 ≤ q) (hrho : 0 ≤ rho)
    {E : LatticeVec d → Fin d → ℂ} {g : MixedCoeffField d d}
    (henv : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ (2 * q + 1 + 2 * rho) * ‖g k η‖ ≤ S)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖(starRingEnd ℂ) (sobolevMulCoeff q g k η)
        * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((mixedBracket k η ^ q
                - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
            * g (k - l) (η - t • latticeToEuclidean l)‖
      ≤ shearRowMass E l * cancelMajorantConst t S * mixedBracket k η ^ (-(2 * rho)) := by
  classical
  have hS : (0 : ℝ) ≤ S :=
    le_trans (mul_nonneg (Real.rpow_nonneg (mixedBracket_nonneg (0 : LatticeVec d) 0) _)
      (norm_nonneg _)) (henv 0 0)
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  have hB0 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hrow : (0 : ℝ) ≤ shearRowMass E l := shearRowMass_nonneg E l
  have hkq : (1 : ℝ) ≤ mixedBracket k η ^ q := one_le_mixedBracket_rpow hq k η
  -- the commutator weight against the shifted copy, crudely
  have hweight : ∀ (k' : LatticeVec d) (η' : EuclideanSpace ℝ (Fin d)),
      |mixedBracket k η ^ q - mixedBracket k' η' ^ q| * ‖g k' η'‖
        ≤ 2 * S * mixedBracket k η ^ q := by
    intro k' η'
    have hbq : (0 : ℝ) ≤ mixedBracket k' η' ^ q :=
      Real.rpow_nonneg (mixedBracket_nonneg k' η') q
    have hkq0 : (0 : ℝ) ≤ mixedBracket k η ^ q := Real.rpow_nonneg hB0 q
    have habs : |mixedBracket k η ^ q - mixedBracket k' η' ^ q|
        ≤ mixedBracket k η ^ q + mixedBracket k' η' ^ q := by
      rw [abs_sub_le_iff]
      constructor <;> nlinarith
    have hflat : ‖g k' η'‖ ≤ S := by
      have h := envelope_descent (g := g) (sigma := 0) (tau := 0) henv (by linarith) k' η'
      simpa using h
    have hwq : mixedBracket k' η' ^ q * ‖g k' η'‖ ≤ S := by
      have h := envelope_descent (g := g) (sigma := q) (tau := 0) henv (by linarith) k' η'
      simpa using h
    calc |mixedBracket k η ^ q - mixedBracket k' η' ^ q| * ‖g k' η'‖
        ≤ (mixedBracket k η ^ q + mixedBracket k' η' ^ q) * ‖g k' η'‖ :=
          mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = mixedBracket k η ^ q * ‖g k' η'‖ + mixedBracket k' η' ^ q * ‖g k' η'‖ := by ring
      _ ≤ mixedBracket k η ^ q * S + S := by
          have := mul_le_mul_of_nonneg_left hflat hkq0
          linarith
      _ ≤ 2 * S * mixedBracket k η ^ q := by nlinarith
  -- the outer copy, spending `2q + 1` of the envelope
  have houter : mixedBracket k η ^ q * (mixedBracket k η * ‖sobolevMulCoeff q g k η‖)
      ≤ S * mixedBracket k η ^ (-(2 * rho)) := by
    have h := envelope_descent (g := g) (sigma := 2 * q + 1) (tau := -(2 * rho)) henv
      (by linarith) k η
    have hb : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
    have hpow : mixedBracket k η ^ (2 * q + 1)
        = mixedBracket k η ^ q * mixedBracket k η ^ q * mixedBracket k η ^ (1 : ℝ) := by
      rw [← Real.rpow_add hb, ← Real.rpow_add hb]
      congr 1
      ring
    have hmul : mixedBracket k η ^ q * (mixedBracket k η * ‖sobolevMulCoeff q g k η‖)
        = mixedBracket k η ^ (2 * q + 1) * ‖g k η‖ := by
      rw [norm_sobolevMulCoeff, hpow, Real.rpow_one]
      ring
    rw [hmul]
    exact h
  -- the shear sum
  have hsum : ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ q
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)‖
      ≤ shearRowMass E l * ((1 + |t|) * mixedBracket k η)
          * (2 * S * mixedBracket k η ^ q) := by
    set k' : LatticeVec d := k - l with hk'
    set η' : EuclideanSpace ℝ (Fin d) := η - t • latticeToEuclidean l with hη'
    calc ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * ((mixedBracket k η ^ q - mixedBracket k' η' ^ q : ℝ) : ℂ) * g k' η'‖
        ≤ ∑ j : Fin d, ‖E l j * Nonlinear.dtSymbol t k η j
            * ((mixedBracket k η ^ q - mixedBracket k' η' ^ q : ℝ) : ℂ) * g k' η'‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖E l j‖ * ((1 + |t|) * mixedBracket k η)
            * (2 * S * mixedBracket k η ^ q) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hw : ‖((mixedBracket k η ^ q - mixedBracket k' η' ^ q : ℝ) : ℂ)‖
              = |mixedBracket k η ^ q - mixedBracket k' η' ^ q| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
          have hstep : ‖Nonlinear.dtSymbol t k η j‖
                * (|mixedBracket k η ^ q - mixedBracket k' η' ^ q| * ‖g k' η'‖)
              ≤ ((1 + |t|) * mixedBracket k η) * (2 * S * mixedBracket k η ^ q) :=
            mul_le_mul (norm_dtSymbol_le t k η j) (hweight k' η')
              (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (mul_nonneg ht0 hB0)
          rw [norm_mul, norm_mul, norm_mul, hw]
          calc ‖E l j‖ * ‖Nonlinear.dtSymbol t k η j‖
                * |mixedBracket k η ^ q - mixedBracket k' η' ^ q| * ‖g k' η'‖
              = ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖
                  * (|mixedBracket k η ^ q - mixedBracket k' η' ^ q| * ‖g k' η'‖)) := by ring
            _ ≤ ‖E l j‖ * (((1 + |t|) * mixedBracket k η)
                  * (2 * S * mixedBracket k η ^ q)) :=
                mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
            _ = ‖E l j‖ * ((1 + |t|) * mixedBracket k η)
                  * (2 * S * mixedBracket k η ^ q) := by ring
      _ = shearRowMass E l * ((1 + |t|) * mixedBracket k η)
            * (2 * S * mixedBracket k η ^ q) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, shearRowMass]
  calc ‖(starRingEnd ℂ) (sobolevMulCoeff q g k η)
          * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * ((mixedBracket k η ^ q
                  - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
              * g (k - l) (η - t • latticeToEuclidean l)‖
      = ‖sobolevMulCoeff q g k η‖
          * ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * ((mixedBracket k η ^ q
                  - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
              * g (k - l) (η - t • latticeToEuclidean l)‖ := by
        rw [norm_mul, Complex.norm_conj]
    _ ≤ ‖sobolevMulCoeff q g k η‖
          * (shearRowMass E l * ((1 + |t|) * mixedBracket k η)
              * (2 * S * mixedBracket k η ^ q)) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = (mixedBracket k η ^ q * (mixedBracket k η * ‖sobolevMulCoeff q g k η‖))
          * (shearRowMass E l * ((1 + |t|) * (2 * S))) := by ring
    _ ≤ (S * mixedBracket k η ^ (-(2 * rho)))
          * (shearRowMass E l * ((1 + |t|) * (2 * S))) := by
        refine mul_le_mul_of_nonneg_right houter ?_
        exact mul_nonneg hrow (mul_nonneg ht0 (by linarith))
    _ = shearRowMass E l * cancelMajorantConst t S * mixedBracket k η ^ (-(2 * rho)) := by
        unfold cancelMajorantConst; ring

end

end Limit

end LandauDamping
