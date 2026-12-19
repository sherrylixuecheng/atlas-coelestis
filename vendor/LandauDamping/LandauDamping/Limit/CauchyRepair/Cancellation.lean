import LandauDamping.Limit.CauchyRepair.Shear
import LandauDamping.Limit.BareField

/-!
# P15a Layer B — the exact cancellation at order `q`

`find:I`'s repair, in one statement: pairing the Sobolev-rescaled profile `⟨∇⟩^q g` against
`⟨∇⟩^q (Φ·𝒟ₜ g)` produces **exactly** the commutator and nothing else — the top-order self-paired
term has real part *zero*, not merely a bounded one, so no derivative is lost.

## What the source does, and what is done here instead

`IntakeTex/P15a_cauchy_repair_pedantic.tex`'s `lem:P15a-exact-cancel` argues on the physical side:
`Φ·𝒟ₜ|g|²` integrates by parts against the divergence-free identity `𝒟ₜ·Φ = 0`, leaving no
boundary term. That route is unavailable on this carrier — **no integration-by-parts lemma exists
in either repository**, and `RegularizedVP.ShiftedDivIBP` is a hypothesis rather than a theorem
outside the P08 witness packet (which discharges it only for the finite-mode Schwartz packet at
`P = 2π` and carries `0 < d`, so it must not be routed through).

The Fourier-side argument is equivalent and elementary. Write

    S(k, ℓ) = ∫ conj(ĝ(k,η)) · (Σ_j E(ℓ)_j p_j(k,η)) · ĝ(k−ℓ, η−tℓ) dη

for the `(k, ℓ)`-term of the pairing. The map `Θ(k, ℓ) = (k−ℓ, −ℓ)` is an **involution** of the
index lattice `ℤ^d × ℤ^d`, and

    S(Θ(k, ℓ)) = − conj(S(k, ℓ))    (`shearPairing_orbit`),

because three signs conspire: the shear invariance of the streaming symbol
(`Nonlinear.dtSymbol_shift` — *this is the divergence-free identity in Fourier variables*), the
conjugate symmetry `E(−ℓ) = conj(E(ℓ))` of a real field, and `conj(i x) = −i x` for real `x`
(`conj_dtSymbol`, the anti-selfadjointness of `𝒟ₜ`). Summing over the lattice, the total `z`
satisfies `z = −conj z`, hence `Re z = 0`.

## The realness of the field is a hypothesis, and that is `MATH-P08-Wreal`

`ass:P00-potential` as landed in this repository carries neither realness nor evenness of `Ŵ`, so
the conjugate symmetry of the field coefficients cannot be derived — register entry
`MATH-P08-Wreal` records exactly this. Following `GATE-B(β)` of the blueprint the two *source-level*
facts are taken instead and the conclusion is derived: `bareFieldCoeff_conj` is that derivation, and
it is the register entry's **first live consumer**.

## Interval and regime

Every real `t`, with no sign condition, and every `d`. All powers are `Real.rpow`; the Sobolev
symbol is `mixedBracket k η ^ q = ⟨k, η⟩^q`, the convention of `AnalysisBase`'s `sobolevWeight`.

## Sesquilinearity

Mathlib conjugates the **first** slot of `inner`, and the statements below are written with `conj`
on the left factor to match; the source writes `⟨w, ⟨∇⟩^q(Φ·𝒟ₜw)⟩` with the conjugate on `w`, which
is the same convention.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `lem:P15a-exact-cancel`
(`eq:P15a-first-term-zero`, `eq:P15a-exact-cancel`); `GATE-B(β)` for `bareFieldCoeff_conj`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ComplexConjugate ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Item 10 — conjugate symmetry of the bare field coefficients (`GATE-B(β)`) -/

/-- **The bare field is real, given that `Ŵ` and the datum are conjugate-symmetric.**

`Ê[b](t, −k)_j = conj(Ê[b](t, k)_j)`, i.e. the field `E[b](t, ·)` synthesized from these
coefficients is real-valued. Three sign flips occur and two of them cancel:

* `(−k)_j = −(k_j)` — the explicit `k_j` factor in the symbol `−i k_j Ŵ(k)`;
* `Ŵ(−k) = conj(Ŵ(k))` — hypothesis `hWconj`, the transform of a real even potential;
* `b(−k, −tk) = conj(b(k, tk))` — hypothesis `hbconj`, the datum being real-valued, evaluated on
  the trace line `η = tk` (which is where `bareTrace` reads it; the line is compatible with
  `k ↦ −k` because `latticeToEuclidean (−k) = −latticeToEuclidean k`);

together with `conj(−i) = i`, which absorbs the first flip.

Regime: every `t` (no sign condition), every `d`, every `W` and `b` with the two symmetries. No
summability, no `k ≠ 0`.

Faithfulness: weaker: the realness of the field, which the tex uses without hypothesis, is obtained
here from two explicit added hypotheses — that `Ŵ` is conjugate-symmetric and that the datum's
coefficients are — because `ass:P00-potential` as landed in this repository carries neither, exactly
as register entry `MATH-P08-Wreal` records. -/
theorem bareFieldCoeff_conj (W : LatticeVec d → ℂ) (b : MixedCoeffField d d) {t : ℝ}
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (hbconj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      b (-k) (-η) = (starRingEnd ℂ) (b k η)) :
    ∀ (l : LatticeVec d) (j : Fin d),
      bareFieldCoeff W b t (-l) j = (starRingEnd ℂ) (bareFieldCoeff W b t l j) := by
  intro l j
  have htrace : bareTrace b t (-l) = (starRingEnd ℂ) (bareTrace b t l) := by
    change b (-l) (t • latticeToEuclidean (-l)) = (starRingEnd ℂ) (b l (t • latticeToEuclidean l))
    rw [latticeToEuclidean_neg, smul_neg]
    exact hbconj l (t • latticeToEuclidean l)
  change -Complex.I * (((-l) j : ℤ) : ℂ) * W (-l) * bareTrace b t (-l)
      = (starRingEnd ℂ) (-Complex.I * ((l j : ℤ) : ℂ) * W l * bareTrace b t l)
  rw [Pi.neg_apply, Int.cast_neg, hWconj l, htrace]
  simp only [map_mul, map_neg, Complex.conj_I, map_intCast]
  ring

/-! ## The streaming symbol is anti-selfadjoint -/

/-- **`conj(p_j(k,η)) = −p_j(k,η)`.** The symbol `p_j(k,η) = i(η − tk)_j` of `𝒟ₜ = ∇_v − t∇_z` is
`i` times a *real* number, so conjugation flips its sign: `𝒟ₜ` is anti-selfadjoint, which is the
"purely imaginary" half of `lem:P00-L2` in Fourier variables.

Regime: every `t`, `k`, `η`, `j`. Pure algebra. -/
theorem conj_dtSymbol (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (starRingEnd ℂ) (Nonlinear.dtSymbol t k η j) = -Nonlinear.dtSymbol t k η j := by
  rw [Nonlinear.dtSymbol_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-! ## The `(k, ℓ)`-term of the top-order pairing -/

/-- **The `(k, ℓ)`-integrand of the self-pairing `⟨g, Φ·𝒟ₜg⟩`.**

    conj(ĝ(k,η)) · Σ_j E(ℓ)_j p_j(k,η) ĝ(k−ℓ, η−tℓ) ,

with the streaming symbol already at the **outer** frequency, as `Shear.lean`'s
`shearDot_dtSymbol_termwise` puts it. The conjugate sits on the left factor, matching Mathlib's
`inner`. -/
def shearPairingIntegrand (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (starRingEnd ℂ) (g k η)
    * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * g (k - l) (η - t • latticeToEuclidean l)

theorem shearPairingIntegrand_apply (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d) (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearPairingIntegrand t E g k l η
      = (starRingEnd ℂ) (g k η)
        * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * g (k - l) (η - t • latticeToEuclidean l) := rfl

/-- **The `(k, ℓ)`-term of the top-order pairing**, `S(k, ℓ) = ∫ (the integrand above) dη`.

Total: Bochner integration takes the junk value `0` on the non-integrable branch, so no hypothesis
is needed to *write* this. Integrability enters only where the sum over `ℓ` is exchanged with the
`η`-integral, and it is carried as a hypothesis exactly there. -/
def shearPairing (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (k l : LatticeVec d) : ℂ :=
  ∫ η : EuclideanSpace ℝ (Fin d), shearPairingIntegrand t E g k l η

theorem shearPairing_apply (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (k l : LatticeVec d) :
    shearPairing t E g k l
      = ∫ η : EuclideanSpace ℝ (Fin d), shearPairingIntegrand t E g k l η := rfl

/-! ## The involution of the index lattice -/

/-- **`Θ(k, ℓ) = (k − ℓ, −ℓ)`, the involution that pairs the terms of `eq:P15a-first-term-zero`.**

`Θ` exchanges the outer and inner frequencies of a term of the sheared pairing while reversing the
shear index, and `Θ ∘ Θ = id`: `Θ(Θ(k, ℓ)) = ((k−ℓ) − (−ℓ), −(−ℓ)) = (k, ℓ)`. It is its own
inverse, hence a bijection of `ℤ^d × ℤ^d`, and that is what licenses the reindexing of the double
sum. -/
def shearOrbit (d : ℕ) : LatticeVec d × LatticeVec d ≃ LatticeVec d × LatticeVec d where
  toFun p := (p.1 - p.2, -p.2)
  invFun p := (p.1 - p.2, -p.2)
  left_inv p := by
    have h1 : p.1 - p.2 - -p.2 = p.1 := by abel
    have h2 : - -p.2 = p.2 := neg_neg _
    simp only [h1, h2]
  right_inv p := by
    have h1 : p.1 - p.2 - -p.2 = p.1 := by abel
    have h2 : - -p.2 = p.2 := neg_neg _
    simp only [h1, h2]

@[simp]
theorem shearOrbit_apply (d : ℕ) (p : LatticeVec d × LatticeVec d) :
    shearOrbit d p = (p.1 - p.2, -p.2) := rfl

/-- **The orbit identity — the mathematical content of `eq:P15a-first-term-zero`.**

    S(k − ℓ, −ℓ) = − conj(S(k, ℓ)) .

Three ingredients, and only three:

1. **the shear invariance of the streaming symbol**, `Nonlinear.dtSymbol_shift`, which says
   `p_j(k−ℓ, η−tℓ) = p_j(k, η)` — this **is** `lem:P15a-divfree` in Fourier variables, and it is
   the crux: without it the two terms of an orbit would carry different symbols and would not
   cancel;
2. **translation invariance of Lebesgue measure** in the velocity frequency, `η ↦ η − tℓ`, which
   turns the inner argument of the `Θ`-image back into the outer argument of the original;
3. **the two sign flips**, `E(−ℓ)_j = conj(E(ℓ)_j)` (hypothesis `hconj`, supplied by
   `bareFieldCoeff_conj`) and `conj(p_j) = −p_j` (`conj_dtSymbol`).

Regime: every real `t` (no sign condition), every `k`, `ℓ`, every `d`. No summability and no
integrability hypothesis: both sides are single Bochner integrals and the identity holds pointwise
under the integral sign, so it survives the junk value.

Faithfulness: exact — the Fourier-side form of the source's "`𝒟ₜ` is a real first-order operator
and `𝒟ₜ·Φ = 0`, so the top-order term is purely imaginary". -/
theorem shearPairing_orbit (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (hconj : ∀ (l : LatticeVec d) (j : Fin d), E (-l) j = (starRingEnd ℂ) (E l j))
    (k l : LatticeVec d) :
    shearPairing t E g (k - l) (-l) = -(starRingEnd ℂ) (shearPairing t E g k l) := by
  classical
  have hidx : k - l - -l = k := by abel
  -- the identity, pointwise under the integral sign, after undoing the shear translation
  have hstep : ∀ η : EuclideanSpace ℝ (Fin d),
      shearPairingIntegrand t E g (k - l) (-l) (η - t • latticeToEuclidean l)
        = -(starRingEnd ℂ) (shearPairingIntegrand t E g k l η) := by
    intro η
    have harg : η - t • latticeToEuclidean l - t • latticeToEuclidean (-l) = η := by
      rw [latticeToEuclidean_neg, smul_neg]
      abel
    simp only [shearPairingIntegrand_apply]
    rw [hidx, harg]
    simp only [Nonlinear.dtSymbol_shift, hconj, map_mul, map_sum, Complex.conj_conj,
      conj_dtSymbol]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc shearPairing t E g (k - l) (-l)
      = ∫ η : EuclideanSpace ℝ (Fin d),
          shearPairingIntegrand t E g (k - l) (-l) (η - t • latticeToEuclidean l) :=
        (integral_sub_right_eq_self (shearPairingIntegrand t E g (k - l) (-l))
          (t • latticeToEuclidean l)).symm
    _ = ∫ η : EuclideanSpace ℝ (Fin d),
          -(starRingEnd ℂ) (shearPairingIntegrand t E g k l η) :=
        integral_congr_ae (Filter.Eventually.of_forall hstep)
    _ = -(starRingEnd ℂ) (shearPairing t E g k l) := by
        rw [integral_neg, shearPairing_apply]
        exact neg_inj.mpr integral_conj

/-! ## Item 11 — `eq:P15a-first-term-zero` -/

/-- **Summability of the row sums, from absolute convergence on the product lattice.**

The hypothesis `habs` — absolute convergence of `S` over the *product* lattice `ℤ^d × ℤ^d` — is the
single license the reindexing of `eq:P15a-first-term-zero` needs, and it already implies that the
`k`-family of row sums `k ↦ Σ_ℓ S(k, ℓ)` is summable (`Summable.prod`: the fibrewise sums of an
absolutely summable family on a product are summable). Item 12 spends exactly this.

Regime: every `t`, every `E`, `g`, every `d`. Faithfulness: exact (helper). -/
theorem summable_tsum_shearPairing (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d)
    (habs : Summable fun p : LatticeVec d × LatticeVec d => ‖shearPairing t E g p.1 p.2‖) :
    Summable fun k : LatticeVec d => ∑' l : LatticeVec d, shearPairing t E g k l :=
  habs.of_norm.prod

/-- **`eq:P15a-first-term-zero`: the top-order self-paired term has real part exactly zero.**

    Re Σ_k ∫ conj(ĝ(k,η)) · (Σ_ℓ Σ_j E(ℓ)_j p_j(k,η) ĝ(k−ℓ, η−tℓ)) dη = 0 .

This is the whole of `find:I`'s repair. The inner factor is `Shear.lean`'s `shearDtDot t E g k η`,
i.e. the coefficient field of `𝒟ₜ·(Φ g) = Φ·𝒟ₜ g`, so the display is the pairing `⟨g, Φ·𝒟ₜ g⟩` at
order `0`; item 12 applies it at `⟨∇⟩^q g` and thereby kills the top-order term of
`eq:P15a-exact-cancel`.

## Proof, and why it is not the source's proof

`shearPairing_orbit` says the involution `Θ(k,ℓ) = (k−ℓ, −ℓ)` sends each term to minus the conjugate
of the other; reindexing the double sum along `Θ` therefore gives `z = −conj z` for the total `z`,
whence `Re z = 0`. The source instead integrates `Φ·𝒟ₜ|g|²` by parts. Both are the same
cancellation; only the Fourier one is available here (see the module docstring).

## The hypotheses, and which of them the source supplies silently

* `hconj` — the field is real. Supplied by `bareFieldCoeff_conj` under `GATE-B(β)`; the source
  asserts it without hypothesis (`MATH-P08-Wreal`).
* `hmeas`, `hint` — the license to exchange the `η`-integral with the `ℓ`-sum, in the exact shape
  `MeasureTheory.integral_tsum` consumes.
* `habs` — absolute convergence over the product lattice, which licenses `Summable.tsum_prod'` and
  the reindexing along `Θ`.

The last three are what the source's standing `g, 𝒟ₜg ∈ L²` supplies but does not state.

Regime: every real `t` (no sign condition), every `d`, every `E` and `g` satisfying the four
hypotheses. Nonvacuous: at `E = 0` all four hold and both sides are `0`.

Faithfulness: weaker: the source proves this by integrating `Φ·𝒟ₜ|g|²` by parts against the
divergence-free identity, which on this carrier is unavailable (no integration-by-parts lemma exists
in either repository, and `RegularizedVP.ShiftedDivIBP` is a hypothesis rather than a theorem
outside the P08 witness packet); the Lean proof is the equivalent Fourier-side involution argument,
and it additionally carries an absolute-convergence hypothesis that the source's `g, 𝒟ₜg ∈ L²`
supplies but does not state. -/
theorem re_tsum_integral_shear_pairing_eq_zero {t : ℝ} (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d)
    (hconj : ∀ (l : LatticeVec d) (j : Fin d), E (-l) j = (starRingEnd ℂ) (E l j))
    (hmeas : ∀ k l : LatticeVec d,
      AEStronglyMeasurable (shearPairingIntegrand t E g k l)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ k : LatticeVec d,
      (∑' l : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ‖shearPairingIntegrand t E g k l η‖ₑ) ≠ ⊤)
    (habs : Summable fun p : LatticeVec d × LatticeVec d => ‖shearPairing t E g p.1 p.2‖) :
    (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (g k η)
          * (∑' l : LatticeVec d, ∑ j : Fin d,
              E l j * Nonlinear.dtSymbol t k η j
                * g (k - l) (η - t • latticeToEuclidean l))).re = 0 := by
  classical
  -- Step 1: for each `k`, exchange the `η`-integral with the `ℓ`-sum
  have hrow : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (g k η)
          * (∑' l : LatticeVec d, ∑ j : Fin d,
              E l j * Nonlinear.dtSymbol t k η j
                * g (k - l) (η - t • latticeToEuclidean l)))
        = ∑' l : LatticeVec d, shearPairing t E g k l := by
    intro k
    have hpt : ∀ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (g k η)
              * (∑' l : LatticeVec d, ∑ j : Fin d,
                  E l j * Nonlinear.dtSymbol t k η j
                    * g (k - l) (η - t • latticeToEuclidean l))
          = ∑' l : LatticeVec d, shearPairingIntegrand t E g k l η := by
      intro η
      simp only [shearPairingIntegrand_apply]
      exact tsum_mul_left.symm
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_tsum (fun l => hmeas k l) (hint k)]
    simp only [shearPairing_apply]
  -- Step 2: assemble the double sum over the product lattice
  have hprodSummable : Summable fun p : LatticeVec d × LatticeVec d =>
      shearPairing t E g p.1 p.2 := habs.of_norm
  have hdouble : (∑' p : LatticeVec d × LatticeVec d, shearPairing t E g p.1 p.2)
      = ∑' (k : LatticeVec d) (l : LatticeVec d), shearPairing t E g k l :=
    hprodSummable.tsum_prod
  -- Step 3: the involution sends each term to minus the conjugate of its partner
  have hre : ∀ p : LatticeVec d × LatticeVec d,
      (shearPairing t E g (shearOrbit d p).1 (shearOrbit d p).2).re
        = -(shearPairing t E g p.1 p.2).re := by
    intro p
    simp only [shearOrbit_apply]
    rw [shearPairing_orbit t E g hconj p.1 p.2, Complex.neg_re, Complex.conj_re]
  have hzero : (∑' p : LatticeVec d × LatticeVec d, (shearPairing t E g p.1 p.2).re) = 0 := by
    have h1 : (∑' p : LatticeVec d × LatticeVec d,
          (shearPairing t E g (shearOrbit d p).1 (shearOrbit d p).2).re)
        = ∑' p : LatticeVec d × LatticeVec d, (shearPairing t E g p.1 p.2).re :=
      (shearOrbit d).tsum_eq fun p => (shearPairing t E g p.1 p.2).re
    have h2 : (∑' p : LatticeVec d × LatticeVec d,
          (shearPairing t E g (shearOrbit d p).1 (shearOrbit d p).2).re)
        = -∑' p : LatticeVec d × LatticeVec d, (shearPairing t E g p.1 p.2).re := by
      rw [← tsum_neg]
      exact tsum_congr hre
    have h3 : (∑' p : LatticeVec d × LatticeVec d, (shearPairing t E g p.1 p.2).re)
        = -∑' p : LatticeVec d × LatticeVec d, (shearPairing t E g p.1 p.2).re :=
      h1.symm.trans h2
    linarith
  calc (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (g k η)
          * (∑' l : LatticeVec d, ∑ j : Fin d,
              E l j * Nonlinear.dtSymbol t k η j
                * g (k - l) (η - t • latticeToEuclidean l))).re
      = (∑' (k : LatticeVec d) (l : LatticeVec d), shearPairing t E g k l).re := by
        rw [tsum_congr hrow]
    _ = (∑' p : LatticeVec d × LatticeVec d, shearPairing t E g p.1 p.2).re := by rw [hdouble]
    _ = ∑' p : LatticeVec d × LatticeVec d, (shearPairing t E g p.1 p.2).re :=
        Complex.re_tsum hprodSummable
    _ = 0 := hzero

/-! ## Item 12 — `eq:P15a-exact-cancel`: only the commutator survives -/

/-- **`⟨∇_z, ∇_v⟩^q` on the coefficient carrier**: multiplication of a coefficient field by the
Sobolev symbol `⟨k, η⟩^q = mixedBracket k η ^ q` (an `rpow`). The tex's `g := ⟨∇_z,∇_v⟩^q w`. -/
def sobolevMulCoeff (q : ℝ) (g : MixedCoeffField d d) : MixedCoeffField d d :=
  fun k η => ((mixedBracket k η ^ q : ℝ) : ℂ) * g k η

theorem sobolevMulCoeff_apply (q : ℝ) (g : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevMulCoeff q g k η = ((mixedBracket k η ^ q : ℝ) : ℂ) * g k η := rfl

/-- **`eq:P15a-exact-cancel`.** Pairing `⟨∇⟩^q g` against `⟨∇⟩^q (Φ·𝒟ₜ g)` leaves **exactly** the
commutator:

    Re ⟨⟨∇⟩^q g , ⟨∇⟩^q (Φ·𝒟ₜ g)⟩ = Re ⟨⟨∇⟩^q g , C[g]⟩ ,

with `C[g] = commCoeff q t E g` the coefficient field of `𝒟ₜ·[⟨∇⟩^q, Φ·]g`.

**`find:I`'s repair in one statement: the top-order self-paired term is *exactly* zero, so the only
surviving quantity is the commutator.** Nothing is estimated here and nothing is lost — one
derivative is gained by the commutator and one spent by `𝒟ₜ`, net zero, and the term that would have
cost a derivative is not merely bounded but absent.

Route: `sobolevWeight_shearDot_dt_eq` (item 6) splits the integrand pointwise into the top-order
term and the commutator; the top-order term is `re_tsum_integral_shear_pairing_eq_zero` (item 11) at
the field `sobolevMulCoeff q g`, and vanishes in real part; linearity of `∫` and of `Σ'` finishes.

## Hypotheses

`h1`, `h2` are item 6's two summability licenses, needed at every `(k, η)` because the split of one
`tsum` into two is not free. `hmeas`, `hint`, `habs`, `hconj` are item 11's, at the *rescaled* field
`sobolevMulCoeff q g` — that is the field the top-order term is a self-pairing of. `hIA`, `hIC` and
`hSC` are the absolute convergence that licenses splitting the `η`-integral and the `k`-sum into
their two halves. Nonvacuous: at `E = 0` every hypothesis holds and both sides are `0`.

Regime: every real `t` (no sign condition), every real `q`, every `d`.

**Faithfulness: weaker** — the *identity* is the source's, exactly (nothing is estimated and nothing
is lost), but it is stated under **nine** hypotheses the source's `lem:P15a-exact-cancel` does not
carry. One is mathematical: `hconj`, the conjugate symmetry of the field coefficient, which the
source asserts as a *fact* ("`Φ` is real-valued") rather than a hypothesis — this repository cannot
derive it, per register entries `MATH-P08-Wreal` and `MATH-P08-conjsym-open`, and GATE-B branch
(β) supplies it from source-level facts via `bareFieldCoeff_conj`. The other eight are analytic
licences that the source's standing `g, 𝒟ₜg ∈ L²` supplies but never states: `h1`, `h2` (item 6's
pointwise summability, needed because splitting one `tsum` into two is not free — Mathlib's `tsum`
is `0` on the divergent branch, so the split is false without them), `hmeas`, `hint`, `habs` (item
11's licences at the rescaled field), and `hIA`, `hIC`, `hSC` (integrability of each half of the
`η`-integral and summability of the `k`-sum of the commutator half). The last three appear in no
blueprint item; they arose in elaboration. All are simultaneously satisfiable — at `E = 0` every
hypothesis holds and both sides are `0` — so the statement is not vacuous. -/
theorem re_inner_sobolev_shear_eq_re_inner_comm (q : ℝ) {t : ℝ} (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d)
    (hconj : ∀ (l : LatticeVec d) (j : Fin d), E (-l) j = (starRingEnd ℂ) (E l j))
    (h1 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Summable fun l : LatticeVec d => ∑ j : Fin d,
        E l j * Nonlinear.dtSymbol t k η j
          * ((mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
          * g (k - l) (η - t • latticeToEuclidean l))
    (h2 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Summable fun l : LatticeVec d => ∑ j : Fin d,
        E l j * Nonlinear.dtSymbol t k η j
          * ((mixedBracket k η ^ q
              - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
          * g (k - l) (η - t • latticeToEuclidean l))
    (hmeas : ∀ k l : LatticeVec d,
      AEStronglyMeasurable (shearPairingIntegrand t E (sobolevMulCoeff q g) k l)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ k : LatticeVec d,
      (∑' l : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ‖shearPairingIntegrand t E (sobolevMulCoeff q g) k l η‖ₑ) ≠ ⊤)
    (habs : Summable fun p : LatticeVec d × LatticeVec d =>
      ‖shearPairing t E (sobolevMulCoeff q g) p.1 p.2‖)
    (hIA : ∀ k : LatticeVec d,
      Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
          ∑' l : LatticeVec d, shearPairingIntegrand t E (sobolevMulCoeff q g) k l η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hIC : ∀ k : LatticeVec d,
      Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
          (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η) * commCoeff q t E g k η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSC : Summable fun k : LatticeVec d => ∫ η : EuclideanSpace ℝ (Fin d),
      (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η) * commCoeff q t E g k η) :
    (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
          * (((mixedBracket k η ^ q : ℝ) : ℂ)
              * shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * g k' η') k η)).re
      = (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
            * commCoeff q t E g k η).re := by
  classical
  -- item 6's split, with the top-order half recognized as the pairing integrand of item 11
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
            * (((mixedBracket k η ^ q : ℝ) : ℂ)
                * shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * g k' η') k η)
        = (∑' l : LatticeVec d, shearPairingIntegrand t E (sobolevMulCoeff q g) k l η)
          + (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
              * commCoeff q t E g k η := by
    intro k η
    have hA : shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j
          * ((mixedBracket k' η' ^ q : ℝ) : ℂ) * g k' η') k η
        = ∑' l : LatticeVec d, ∑ j : Fin d,
            E l j * Nonlinear.dtSymbol t k η j
              * sobolevMulCoeff q g (k - l) (η - t • latticeToEuclidean l) := by
      rw [shearDot_apply]
      refine tsum_congr fun l => Finset.sum_congr rfl fun j _ => ?_
      simp only [Nonlinear.dtSymbol_shift, sobolevMulCoeff_apply]
      ring
    have hAsum : (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
          * (∑' l : LatticeVec d, ∑ j : Fin d,
              E l j * Nonlinear.dtSymbol t k η j
                * sobolevMulCoeff q g (k - l) (η - t • latticeToEuclidean l))
        = ∑' l : LatticeVec d, shearPairingIntegrand t E (sobolevMulCoeff q g) k l η := by
      simp only [shearPairingIntegrand_apply, sobolevMulCoeff_apply]
      exact tsum_mul_left.symm
    rw [sobolevWeight_shearDot_dt_eq q t E g k η (h1 k η) (h2 k η), mul_add, hA, hAsum]
  -- the `η`-integral splits into the two halves
  have hstep2 : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
            * (((mixedBracket k η ^ q : ℝ) : ℂ)
                * shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j * g k' η') k η))
        = (∫ η : EuclideanSpace ℝ (Fin d),
              ∑' l : LatticeVec d, shearPairingIntegrand t E (sobolevMulCoeff q g) k l η)
          + ∫ η : EuclideanSpace ℝ (Fin d),
              (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η)
                * commCoeff q t E g k η := by
    intro k
    rw [← integral_add (hIA k) (hIC k)]
    exact integral_congr_ae (Filter.Eventually.of_forall (hpt k))
  -- the top-order row is the pairing row, hence summable in `k`
  have hbridge : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d),
          ∑' l : LatticeVec d, shearPairingIntegrand t E (sobolevMulCoeff q g) k l η)
        = ∑' l : LatticeVec d, shearPairing t E (sobolevMulCoeff q g) k l := fun k =>
    integral_tsum (fun l => hmeas k l) (hint k)
  have hSA : Summable fun k : LatticeVec d => ∫ η : EuclideanSpace ℝ (Fin d),
      ∑' l : LatticeVec d, shearPairingIntegrand t E (sobolevMulCoeff q g) k l η :=
    (summable_tsum_shearPairing t E (sobolevMulCoeff q g) habs).congr fun k => (hbridge k).symm
  -- item 11, at the Sobolev-rescaled field
  have hzeroA : (∑' k : LatticeVec d, ∫ η : EuclideanSpace ℝ (Fin d),
      ∑' l : LatticeVec d, shearPairingIntegrand t E (sobolevMulCoeff q g) k l η).re = 0 := by
    have h11 := re_tsum_integral_shear_pairing_eq_zero (t := t) E (sobolevMulCoeff q g)
      hconj hmeas hint habs
    have hcong : ∀ k : LatticeVec d,
        (∫ η : EuclideanSpace ℝ (Fin d),
            ∑' l : LatticeVec d, shearPairingIntegrand t E (sobolevMulCoeff q g) k l η)
          = ∫ η : EuclideanSpace ℝ (Fin d),
              (starRingEnd ℂ) (sobolevMulCoeff q g k η)
                * (∑' l : LatticeVec d, ∑ j : Fin d,
                    E l j * Nonlinear.dtSymbol t k η j
                      * sobolevMulCoeff q g (k - l) (η - t • latticeToEuclidean l)) := by
      intro k
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simp only [shearPairingIntegrand_apply]
      exact tsum_mul_left
    rw [tsum_congr hcong]
    exact h11
  rw [tsum_congr hstep2, Summable.tsum_add hSA hSC, Complex.add_re, hzeroA, zero_add]

end

end Limit

end LandauDamping
