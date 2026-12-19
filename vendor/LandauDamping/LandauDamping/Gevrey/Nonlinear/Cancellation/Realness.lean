import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Shear
import LandauDamping.Base.FieldTrace.Defs
import LandauDamping.Gevrey.Nonlinear.Regions

/-!
# P08 slice 6, items 51, 53-55 — conjugate symmetry, and how `S_ε`, `B` and the Poisson
solve preserve it

`lem:P08-real` of `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`.

The source's `lem:P08-real` has three clauses, and every one of them is the same one-line
computation: a Fourier multiplier whose symbol is **real** and **even** under
`(k,η) ↦ (−k,−η)` preserves the symmetry `ĥ_{−k}(−η) = conj (ĥ_k(η))`.  That symmetry is
`ConjSymmetric` below, and `ConjSymmetric.mul_real_even` is the engine; everything else in this
file is an instance of it plus one change of variables in the velocity frequency.

## What is proved here, and what the missing equivalence costs

The source opens its proof with an *elementary characterization*: `h` is real-valued a.e. **iff**
`ĥ_{−k}(−η) = conj (ĥ_k(η))`.  That equivalence is blueprint item 52, and **it is not formalized**
— see the module page and register entry `MATH-P08-conjsym-open`.  Consequently every statement
below is phrased on the *coefficient* side: conjugate symmetry in, conjugate symmetry out.  The
translation to and from a.e.-realness of the underlying function is exactly the missing item, and
no declaration here silently assumes it.

The one clause of `lem:P08-real`(iii) that is **not** a coefficient statement is the `v^γ` factor.
Multiplication by `v^γ` is not a Fourier multiplier — on the coefficient side it is the
differential operator `(i∂_η)^γ` — so the source's own phrasing ("`v^γ` is multiplication by a
real function") is a *physical-space* statement, and `realValued_velocityMul` is where it lands.

## Evenness is `mixedBracket_neg`, and that lemma is this packet's

Both symbols factor through `CylinderFourier.mixedBracket`, whose evenness is
`Regions.lean`'s `mixedBracket_neg` — absent from `AnalysisBase` and added by slice 1 of this
packet.  `sepsSymbol_neg` and `sobolevGevreyWeight_neg` are the two consequences, and they are the
whole content of `lem:P08-real`'s "real and *even*" hypothesis on the two symbols.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-real` (i), (ii), (iii),
`ass:P08-W` (the realness and evenness of `Ŵ`, which is the *only* place this packet uses them),
`eq:P08-ft` (the transform convention the characterization is read off).
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier PeriodicBox FieldTrace
open scoped ComplexConjugate

noncomputable section

/-! ## Item 51 — conjugate symmetry, and the one engine behind all of `lem:P08-real` -/

/-- **Item 51.** A mixed coefficient field is *conjugate symmetric* when
`a(−k, −η) = conj (a(k, η))`.

This is the right-hand side of the source's elementary characterization in the proof of
`lem:P08-real`: `h ∈ L¹+L²(𝕋^d × ℝ^d)` is real-valued a.e. iff its mixed transform
`eq:P08-ft` satisfies this.  **Only the symmetry is defined here**; the equivalence with
a.e.-realness is blueprint item 52 and is not formalized (`MATH-P08-conjsym-open`).

Regime: every `(d, n)` and every field `a`.  No integrability, measurability or decay is
assumed — this is a pointwise algebraic condition on the coefficient family. -/
def ConjSymmetric {d n : ℕ} (a : MixedCoeffField d n) : Prop :=
  ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)),
    a (-k) (-η) = starRingEnd ℂ (a k η)

theorem conjSymmetric_def {d n : ℕ} (a : MixedCoeffField d n) :
    ConjSymmetric a ↔ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)),
      a (-k) (-η) = starRingEnd ℂ (a k η) :=
  Iff.rfl

/-- **Item 51, the engine.**  Multiplication by a symbol that is **real** (`hre`) and **even**
(`hev`) preserves conjugate symmetry.

This single lemma is the entire content of all three clauses of `lem:P08-real`: the source proves
(i) for `S_ε`, (ii) for the Poisson symbol `−i ℓ Ŵ(ℓ)` and (iii) for `S_ε` and `B(t,·)` by
literally the same two-line computation, quoted once in the proof of (i) and referred back to
twice.

Regime: every `(d, n)`, every field `a` and every symbol `μ`; no positivity, boundedness or
measurability of `μ` is used. -/
theorem ConjSymmetric.mul_real_even {d n : ℕ} {a : MixedCoeffField d n}
    {μ : LatticeVec d → EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ConjSymmetric a)
    (hev : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)), μ (-k) (-η) = μ k η)
    (hre : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)), (μ k η).im = 0) :
    ConjSymmetric (fun k η => μ k η * a k η) := by
  intro k η
  have hconj : starRingEnd ℂ (μ k η) = μ k η := Complex.conj_eq_iff_im.mpr (hre k η)
  calc μ (-k) (-η) * a (-k) (-η) = μ k η * starRingEnd ℂ (a k η) := by
        rw [hev k η, ha k η]
    _ = starRingEnd ℂ (μ k η * a k η) := by rw [map_mul, hconj]

/-! ## The two even real symbols -/

/-- The Gaussian regularizer symbol is **even**: `σ_ε(−k, −η) = σ_ε(k, η)`.

Regime: every `ε` (the symbol depends on `ε` only through `ε²`), every `(k, η)`.  This is the
"even" half of `lem:P08-real`'s hypothesis on `σ_ε`; the "real" half is that `sepsSymbol` is
`ℝ`-valued by construction. -/
theorem sepsSymbol_neg {d n : ℕ} (ε : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) :
    sepsSymbol (n := n) ε (-k) (-η) = sepsSymbol ε k η := by
  rw [sepsSymbol_def, sepsSymbol_def, mixedBracket_neg]

/-- The Sobolev–Gevrey weight is **even**: `B(−k, −η) = B(k, η)`.

Regime: every `(σ, lam, s)` and every `(k, η)`; both factors of the weight see `(k, η)` only
through `mixedBracket`, which is even.  This is the "even" half of `lem:P08-real`(iii)'s
hypothesis on `B(t,·)`; the bare-parameter spelling `sobolevGevreyWeight σ lam s` is used rather
than `Gevrey.symbolB`, because the latter is stated over `LDParameters` and `rem:P08-unused`
forbids importing that bundle into this packet. -/
theorem sobolevGevreyWeight_neg {d n : ℕ} (σ lam s : ℝ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) :
    sobolevGevreyWeight (d := d) (n := n) σ lam s (-k) (-η)
      = sobolevGevreyWeight σ lam s k η := by
  simp only [sobolevGevreyWeight, mixedBracket_neg]

/-! ## Item 53 — `S_ε` and `B(t,·)` preserve conjugate symmetry -/

/-- **Item 53, the `σ_ε` clause of `lem:P08-real`(iii).**  The Gaussian Fourier multiplier
`S_ε` preserves conjugate symmetry, its symbol being real and even.

Blueprint name `conjSymmetric_sepsSymbol_smul`; renamed to the operator it is about, `Seps`.

Regime: every `ε`, every `(d, n)`, every conjugate-symmetric `a`. -/
theorem conjSymmetric_Seps {d n : ℕ} (ε : ℝ) {a : MixedCoeffField d n}
    (ha : ConjSymmetric a) : ConjSymmetric (Seps ε a) := by
  intro k η
  exact ha.mul_real_even (μ := fun k η => ((sepsSymbol ε k η : ℝ) : ℂ))
    (fun k η => by simp only [sepsSymbol_neg]) (fun k η => Complex.ofReal_im _) k η

/-- **Item 53, the `B(t,·)` clause of `lem:P08-real`(iii).**  Multiplication by the
Sobolev–Gevrey weight preserves conjugate symmetry, the weight being real and even.

Regime: every `(σ, lam, s)`, every `(d, n)`, every conjugate-symmetric `a`.  No sign condition on
`σ`, `lam` or `s` is needed: only evenness and realness of the weight are used. -/
theorem conjSymmetric_sobolevGevreyWeight_smul {d n : ℕ} (σ lam s : ℝ)
    {a : MixedCoeffField d n} (ha : ConjSymmetric a) :
    ConjSymmetric (fun k η => (sobolevGevreyWeight σ lam s k η : ℂ) * a k η) :=
  ha.mul_real_even (μ := fun k η => ((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ))
    (fun k η => by simp only [sobolevGevreyWeight_neg]) (fun k η => Complex.ofReal_im _)

/-- **Item 53, the `v^γ` clause of `lem:P08-real`(iii)**, stated where the source states it — in
physical space.  Multiplication by a real-valued function preserves a.e.-realness.

`v^γ` is *not* a Fourier multiplier: on the coefficient side it is the differential operator
`(i∂_η)^γ`, so the source's "`v^γ` is multiplication by a real function" has no
`ConjSymmetric`-shaped restatement.  Transporting this clause to the coefficient side is exactly
blueprint item 52 (`MATH-P08-conjsym-open`).

Regime: any measure space, any real-valued weight `w`, any `u` real a.e. -/
theorem realValued_velocityMul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (w : α → ℝ) {u : α → ℂ} (hu : ∀ᵐ p ∂ν, (u p).im = 0) :
    ∀ᵐ p ∂ν, ((w p : ℂ) * u p).im = 0 := by
  filter_upwards [hu] with p hp
  simp [Complex.mul_im, hp]

/-! ## Item 54 — the regularized density trace

`J_ε = M_{ϑ_ε} S_ε` is **not** a Fourier multiplier: multiplying by `ϑ_ε(v)` in velocity space is
convolution with `ϑ̂_ε` in the velocity frequency `η`.  So the engine above does not apply
directly, and the extra step is "convolution with a real even kernel preserves conjugate
symmetry", which is `conjSymmetric_Jeps`. -/

/-- The velocity Gaussian's `η`-transform is **even**: `ϑ̂_ε(−η) = ϑ̂_ε(η)`.

Regime: every `ε` and every `η`; the definition sees `η` only through `‖η‖²`.  Unconditional —
no `0 < ε` is needed, since only the exponential factor moves. -/
theorem thetaepsFourier_neg {n : ℕ} (ε : ℝ) (η : EuclideanSpace ℝ (Fin n)) :
    thetaepsFourier ε (-η) = thetaepsFourier ε η := by
  rw [thetaepsFourier_def, thetaepsFourier_def, norm_neg]

/-- **Item 54, the convolution step.**  The composite regularizer `J_ε` preserves conjugate
symmetry: `ϑ̂_ε` is real and even, so convolving in `η` commutes with the symmetry.

This is the "one extra helper" the blueprint flags: `M_{ϑ_ε}` is convolution in `η`, not a
multiplier, so `ConjSymmetric.mul_real_even` handles only the `S_ε` half and the `ξ ↦ −ξ` change
of variables handles the other.

Regime: every `ε`, every `(d, n)`, every conjugate-symmetric `a`.  `Jeps` is a Bochner integral
and hence junk (zero) where its integrand is not integrable; **the statement is unconditional
anyway**, because the change of variables `ξ ↦ −ξ` is measure preserving and so maps the
non-integrable case to the non-integrable case.

**Proof repaired in P11 slice 3, statement unchanged.**  The repaired `J^♭_ε` convolves the bare
coefficient against the unit-mass heat kernel `Θ_ε` and multiplies by the mode cutoff `Π_ε(k)`.
Both new ingredients are real and even (`thetaepsHeat_neg`, `Pieps_neg`), which is exactly what the
argument needs, so the `S_ε` half of the old proof is simply replaced by the `Π_ε` factor -- the
`ξ ↦ −ξ` change of variables is untouched. -/
theorem conjSymmetric_Jeps {d n : ℕ} (ε : ℝ) {a : MixedCoeffField d n}
    (ha : ConjSymmetric a) : ConjSymmetric (Jeps ε a) := by
  haveI hneg : (volume : Measure (EuclideanSpace ℝ (Fin n))).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  intro k η
  have hcj : starRingEnd ℂ (∫ ξ : EuclideanSpace ℝ (Fin n),
        (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ)
      = ∫ ξ : EuclideanSpace ℝ (Fin n),
        starRingEnd ℂ ((thetaepsHeat ε (η - ξ) : ℂ) * a k ξ) :=
    integral_conj.symm
  have hcov : (∫ ξ : EuclideanSpace ℝ (Fin n),
        (thetaepsHeat ε (η + -ξ) : ℂ) * a (-k) (-ξ))
      = ∫ ξ : EuclideanSpace ℝ (Fin n),
        (thetaepsHeat ε (η + ξ) : ℂ) * a (-k) ξ :=
    integral_neg_eq_self
      (fun ζ : EuclideanSpace ℝ (Fin n) => (thetaepsHeat ε (η + ζ) : ℂ) * a (-k) ζ)
      (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have hstep : starRingEnd ℂ (∫ ξ : EuclideanSpace ℝ (Fin n),
        (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ)
      = ∫ ξ : EuclideanSpace ℝ (Fin n),
        (thetaepsHeat ε (η + ξ) : ℂ) * a (-k) ξ := by
    rw [hcj, ← hcov]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hsub : η + -ξ = η - ξ := by abel
    simp only [map_mul, Complex.conj_ofReal, ha k ξ, hsub]
  have hinner : (∫ ξ : EuclideanSpace ℝ (Fin n),
        (thetaepsHeat ε (-η - ξ) : ℂ) * a (-k) ξ)
      = starRingEnd ℂ (∫ ξ : EuclideanSpace ℝ (Fin n),
        (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ) := by
    rw [hstep]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hsub : (-η : EuclideanSpace ℝ (Fin n)) - ξ = -(η + ξ) := by abel
    simp only [hsub, thetaepsHeat_neg]
  rw [Jeps_apply, Jeps_apply, hinner, Pieps_neg, map_mul, Complex.conj_ofReal]

/-- **Item 54 — `lem:P08-real`(i).**  If the profile coefficient field is conjugate symmetric then
so is the regularized density trace: `ρ̂_ε(t, −k) = conj (ρ̂_ε(t, k))`.

This is the source's "evaluating at `η = kt` and using `−kt = (−k)t`" step: the density trace is
the fiber `η ↦ Ĵ_ε h_k(η)` read at the *on-line* frequency `η = t·k`, and negating `k` negates
that frequency, which is exactly the argument `conjSymmetric_Jeps` supplies.

Regime: `n = d` (forced by the on-line evaluation), every `ε`, every `t`, every `k`. -/
theorem densityTrace_conjSymmetric {d : ℕ} (ε : ℝ) {a : MixedCoeffField d d}
    (ha : ConjSymmetric a) (t : ℝ) (k : LatticeVec d) :
    densityTrace ε a t (-k) = starRingEnd ℂ (densityTrace ε a t k) := by
  rw [densityTrace_def, densityTrace_def, latticeToEuclidean_neg, smul_neg]
  exact conjSymmetric_Jeps ε ha k (t • latticeToEuclidean k)

/-! ## Item 55 — the field coefficient

`ass:P08-W` carries two clauses this packet is the **only** consumer of: `Ŵ` real and `Ŵ` even.
The repo's standing hypothesis on `W` (`‖W k‖ ≤ C_W |k|^{−1−γ_W}`) carries neither, so both appear
here as explicit hypotheses `hWre`, `hWev` and nowhere else — `rem:P08-W-real`, flag F3. -/

/-- **Item 55 — `lem:P08-real`(ii).**  With `Ŵ` real and even, conjugate symmetry of the density
passes to the field coefficient: `Ê_ε(t, −k) = conj (Ê_ε(t, k))`, componentwise.

The source's computation, verbatim:
`Ê(−ℓ) = −i(−ℓ)Ŵ(−ℓ)ρ̂(−ℓ) = iℓŴ(ℓ)conj(ρ̂(ℓ)) = conj(−iℓŴ(ℓ)ρ̂(ℓ)) = conj(Ê(ℓ))`.
The source adds "and both sides vanish for `ℓ = 0`"; here that is not a case, since the `−i k`
prefactor makes both sides `0` at `k = 0` by `fieldCoeff_zero` and the displayed identity covers
it uniformly.

Regime: `n = d`, every `ε`, `t`, `k`, `j`, and every kernel symbol `W` that is real and even.
**No decay hypothesis on `W` is used** — this is exact algebra, not an estimate. -/
theorem fieldCoeff_conjSymmetric {d : ℕ} (ε : ℝ) {W : LatticeVec d → ℂ}
    (hWre : ∀ ℓ : LatticeVec d, (W ℓ).im = 0)
    (hWev : ∀ ℓ : LatticeVec d, W (-ℓ) = W ℓ)
    {a : MixedCoeffField d d} (ha : ConjSymmetric a) (t : ℝ) (k : LatticeVec d) (j : Fin d) :
    fieldCoeff ε W a t (-k) j = starRingEnd ℂ (fieldCoeff ε W a t k j) := by
  have hd := densityTrace_conjSymmetric ε ha t k
  have hWc : starRingEnd ℂ (W k) = W k := Complex.conj_eq_iff_im.mpr (hWre k)
  have hkj : ((((-k) j : ℤ) : ℂ)) = -(((k j : ℤ) : ℂ)) := by
    simp
  rw [fieldCoeff_apply, fieldCoeff_apply, hd, hWev k, hkj]
  simp only [map_mul, map_neg, Complex.conj_I, hWc, map_intCast]
  ring

end

end LandauDamping.Nonlinear
