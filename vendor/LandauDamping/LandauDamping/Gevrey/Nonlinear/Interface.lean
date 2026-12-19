import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Shear
import LandauDamping.Base.FieldTrace.Defs
import LandauDamping.Gevrey.Background.Field
import LandauDamping.Gevrey.Nonlinear.Regions

/-!
# P08 slice 7, items 58–60 — the P02 Packet C coefficient identities

`lem:P08-NLfourier` (`eq:P08-NLfourier`, `eq:P08-prodfourier`, `eq:P08-prodfourier2`) and
`lem:P08-mult-diag-note` of `IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`.

**This module is the statement boundary of gate G2.** `PacketCFourier` bundles the three P02
Packet C facts that P08 consumes and nothing else from that packet. Keeping the structure rather
than inlining its fields into the consumers is deliberate: branch A of the gate — carry the
identities and file `MATH-P08-PCnl` — stays reachable without touching any consumer, which is
exactly the fallback the blueprint pre-authorizes if the discharge stalls.

## All three fields are proved, and the structure has a term

`Interface/Discharge.lean` discharges every field of `PacketCFourier` — `prod_plain_of_shear`,
`prod_deriv_of_shear`, `summable_of_shear` — and assembles them into
`packetCFourier_of_shear : PacketCFourier d`. Gate G2-B is therefore **fully** discharged, and
nothing stated against this structure (`NLeps_coeff` here, `commutator_coeff` at item 65) is
conditional on an interface with no term. The structure is retained anyway, exactly as the blueprint
directs: it is the statement boundary, so a consumer never sees whether a field is proved or
carried.

## `𝒟ₜ` is a Fourier multiplier, and that is how the source defines it

`def:P08-field` reads `𝒟ₜ := ∇_v − t∇_z`, "**a Fourier multiplier with symbol `i(η − tk)`
componentwise**". This module takes the source at its word and works with the symbol: `dtSymbol`
is `i(η − tk)_j` and `IsDtCoeff` says that a given family is the `𝒟ₜ`-image of a profile on the
coefficient side.

That is not evasion; it is the only faithful option available here. The repository's differential
`CoordSobolev.shiftedVelocityDeriv` lives on the sup-normed `Geometry.X d`, while the mixed
transform lives on `CylinderFourier.Cylinder d d = UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)`.
**No declaration in this module connects them**, and slice 7 does not need one: what slice 7 owes,
and pays, is the *algebra* of the symbol.

⚠️ **Updated 2026-08-07.** This paragraph used to continue "no declaration in either repository
connects them — there is no lemma computing any mixed coefficient of `shiftedVelocityDeriv`", and
that is no longer true. `Nonlinear.isDtCoeff_of_shiftedVelocityDeriv`
(`Gevrey/Nonlinear/DtBridge.lean`) discharges `IsDtCoeff` from `shiftedVelocityDeriv` of the
canonical `2π`-periodic lift, so the differentiation-under-the-integral development
`MATH-P08-Dt-carrier-seam` describes has been done.

⚠️ **Updated again 2026-08-07.** This paragraph used to end "nothing proves
`MemLp (shiftedVelocityDeriv t g · · j) 2 (cylinderMeasure d d)`, so no `IsDtCoeff` at nonzero data
exists in the tree yet". **That `MemLp` is now proved**, in `Gevrey/Nonlinear/DtWitness.lean`
(`Nonlinear.memLp_dtField`), from an `L¹`-and-`L²` velocity envelope on the representative, and
`exists_isDtCoeff_of_mFourier_mul_schwartz` exhibits an `IsDtCoeff` at every `t`, every `d`, an
arbitrary lattice mode and an arbitrary Schwartz profile, with `norm_isDtCoeff_witness` computing
the profile's norm as `‖χ‖_{L²}`. `ProfileSliceRegular` is exhibited there too
(`profileSliceRegular_dtField`). **Claim the narrow thing only:** what is still not derived is that
envelope bundle for `S_ε f_ε` itself (`MATH-P08-Seps-dtbundle`), so a consumer at the packet's own
profile carries it as a hypothesis; `IsWeightCoeff` is exhibited nowhere; and no declaration
exhibits `IsDtCoeff` and `IsWeightCoeff` jointly at one datum, which is what `commutator_coeff`
consumes.

## The one point the source records, proved here

`eq:P08-prodfourier`'s proof says: "The only point to record is the cancellation
`(η − tℓ) − t(k − ℓ) = η − tk`, i.e. that the symbol of `𝒟ₜ` evaluated at the *shifted* frequency
`Y` equals `i(η − tk)` and is therefore independent of `ℓ`; this is why `𝒟ₜ` produces a single
scalar factor rather than an `ℓ`-dependent one."

That is `dtSymbol_shift`, and it is **proved, not assumed**. It is what lets `prod_deriv`'s
right-hand side carry an `ℓ`-independent scalar `∑_j Ê_j(ℓ)·i(η − tk)`.

## The shear sign, checked here for the first time in P08

`eq:P08-prodfourier` is about `E(t, z + t·v)`. Here that object is spelled
`fieldOfCoeff E (p.1 + torusShift (t • p.2)) j`, and the spelling is **not** a guess: P07's
`Gevrey/Background/Identity.lean` pins the convention under its own heading *"The shear sign —
verified, not assumed"*, where `shearMap d t : (x,v) ↦ (x − t·v, v)` and hence
`shearMap_neg_apply : shearMap d (−t) (x,v) = (x + t·v, v)`. So the transported field is the shear
at **`−t`**, `affineShear d (−t)` delivers `η − t·k`, and `coeFn_shear_neg_background` records the
physical reading. Every frequency shift below is `η − t·(·)`, matching `eq:P08-prodfourier` on the
nose. This is the first of the two checks the blueprint requires; the second is owed at item 65.

## The `ℓ`-sum runs over the whole lattice

The source sums over `𝒦* = ℤ^d \ {0}`; every sum here runs over all of `ℤ^d`. That is **not** a
weakening: `eq:P08-rhoE` sets `Ê_ε(t,0) = 0`, so the zero mode contributes nothing and the two sums
are equal at the packet's own field, while the statements below hold for a general coefficient
family. Same convention, and the same reason, as `Nonlinear/Trilinear.lean`; tracked by
`LBL-P07-F4`.

## `ass:P08-S` appears as `ProfileSliceRegular`

The source's standing regularity — "`f_ε(t,·,·)` is smooth in `z` and **Schwartz in `v`**, so that
`S_ε f_ε`, `𝒟ₜ S_ε f_ε` and `v^γ S_ε f_ε` are too" — is what makes both `ℓ`-sums converge and both
Fubini interchanges legitimate. `ProfileSliceRegular` is that hypothesis in the exact shape the
proofs consume: slicewise integrability on the torus, integrability of each slice coefficient in
`v`, and a **uniform** `L¹` bound on those coefficients. The bound is bound *outside* the mode
index (`∃ M, ∀ m`), never mode-by-mode.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `def:P08-field` (`eq:P08-rhoE`,
`eq:P08-Feps`, `eq:P08-NL`), `lem:P08-NLfourier` (`eq:P08-NLfourier`, `eq:P08-prodfourier`,
`eq:P08-prodfourier2`), `lem:P08-mult-diag-note`, `ass:P08-S`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace LandauDamping.Background
open scoped ComplexConjugate CylinderFourier

noncomputable section

variable {d : ℕ}

/-! ## The symbol of `𝒟ₜ` -/

/-- **`def:P08-field`.** The componentwise symbol of `𝒟ₜ = ∇_v − t∇_z`, namely `i(η − t k)_j`.

Regime: every `t` (no sign condition), every `(k, η)` and every component `j`. -/
def dtSymbol (t : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℂ :=
  Complex.I * ((((η - t • latticeToEuclidean k) j : ℝ)) : ℂ)

theorem dtSymbol_apply (t : ℝ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    dtSymbol t k η j = Complex.I * ((((η - t • latticeToEuclidean k) j : ℝ)) : ℂ) :=
  rfl

/-- **The cancellation `eq:P08-prodfourier`'s proof records**, and the only thing it records:
`(η − tℓ) − t(k − ℓ) = η − tk`, so the symbol of `𝒟ₜ` at the shifted frequency `Y = (k−ℓ, η−tℓ)`
is the symbol at `X = (k, η)` — **independent of `ℓ`**.

This is why `𝒟ₜ` contributes a single scalar factor `i(η − tk)` to `eq:P08-prodfourier` rather than
an `ℓ`-dependent one, and hence why that factor can be pulled out of the `ℓ`-sum.

Regime: every `t`, `k`, `ℓ`, `η`, `j`. Pure algebra; no summability, no `ℓ ≠ 0`. -/
theorem dtSymbol_shift (t : ℝ) (k ℓ : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    dtSymbol t (k - ℓ) (η - t • latticeToEuclidean ℓ) j = dtSymbol t k η j := by
  have hvec : (η - t • latticeToEuclidean ℓ) - t • latticeToEuclidean (k - ℓ)
      = η - t • latticeToEuclidean (d := d) k := by
    rw [latticeToEuclidean_sub, smul_sub]
    abel
  rw [dtSymbol_apply, dtSymbol_apply, hvec]

/-- **`𝒟ₜ` on the coefficient side.** `Dth` is the `𝒟ₜ`-image of the profile `h` when its mixed
coefficients are those of `h` multiplied by the symbol — which is `def:P08-field`'s own
description of `𝒟ₜ` ("a Fourier multiplier with symbol `i(η − tk)` componentwise").

Stated against `srcCoeffIntegral`, hence **pointwise** in `(k, η)` rather than a.e.: every
statement in this module is pointwise, because the shifted arguments `η − t·ℓ` are null sets for
the `Lp`-based `srcCoeff`. Same choice, for the same reason, as `AnalysisBase`'s `affineShear`. -/
def IsDtCoeff (t : ℝ) (h : CylinderL2 d d) (Dth : Fin d → CylinderL2 d d) : Prop :=
  ∀ (j : Fin d) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
    srcCoeffIntegral d d (Dth j) k η = dtSymbol t k η j * srcCoeffIntegral d d h k η

/-! ## `ass:P08-S`, in the shape the coefficient identities consume -/

/-- **`ass:P08-S` (standing regularity), as used.** The source assumes the profile smooth in `z`
and Schwartz in `v`; what the coefficient identities actually spend is the three consequences
below — and spelling them out is what keeps the interface honest about which part of (S) is
load-bearing.

The `L¹` bound on the slice coefficients is **uniform in the mode**: `∃ M, ∀ m`, never
`∀ m, ∃ M`. It is what dominates the `ℓ`-sum after the velocity integral is taken. -/
structure ProfileSliceRegular (d : ℕ) (h : CylinderL2 d d) : Prop where
  /-- Almost every position slice is integrable on the (mass-one) torus.

  **`∀ᵐ v`, not `∀ v`, and that is forced.** `h` is an `L²` *class*, so `Lp.coeFn h` is an
  arbitrary member of it; a profile handed over as `MemLp.toLp` of a representative satisfies the
  slice statement only off a null set of velocities (`ae_slice_of_ae_cylinderMeasure`), and no
  `∀ v` form is derivable — the same obstruction `DtBridge.lean`'s docstring records for refusing
  to state regularity on `Lp.coeFn h`. A.e. is also all the consumers spend: both
  `srcCoeffIntegral_transported_mul` and `srcCoeffIntegral_transported_sum_mul` use it exclusively
  inside an `∀ᵐ v` `have`. -/
  slice_integrable : ∀ᵐ v : EuclideanSpace ℝ (Fin d) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
    Integrable (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) (torusMeasure d)
  /-- Each slice coefficient is integrable in the velocity variable. -/
  coeff_integrable : ∀ m : Fin d → ℤ,
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => UnitAddTorus.mFourierCoeff
      (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) m)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- The slice coefficients are uniformly `L¹` in the velocity variable. -/
  coeff_l1_bounded : ∃ M : ℝ, ∀ m : Fin d → ℤ,
    (∫ v : EuclideanSpace ℝ (Fin d), ‖UnitAddTorus.mFourierCoeff
      (fun x : UnitAddTorus (Fin d) => (h : Cylinder d d → ℂ) (x, v)) m‖) ≤ M

/-! ## Item 60 — a Fourier multiplier distributes over the `ℓ`-sum -/

/-- **Item 60 — `lem:P08-mult-diag-note`.** A Fourier multiplier distributes over an `ℓ`-sum:
the scalar `μ(k,η)` is fixed on the mode `(k,η)`, so it may be moved inside the sum.

**This is the one P02 Packet C lemma that is proved here rather than interfaced.**

The source states it "if the sum is absolutely convergent"; the Lean needs **no summability
hypothesis at all**, because a `tsum` of a non-summable family is `0` and both sides are then `0`.
That is a strengthening, and it is why item 60 does not appear in `PacketCFourier`.

Regime: every index type, every `(d, n)`, every symbol and every family. -/
theorem multiplier_tsum_comm {ι : Type*} {n : ℕ}
    (μ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (c : ι → (Fin d → ℤ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    μ k η * ∑' i : ι, c i k η = ∑' i : ι, μ k η * c i k η :=
  tsum_mul_left.symm

/-! ## Item 58 — the `PacketCFourier` interface -/

/-- **Item 58 — the three P02 Packet C coefficient identities P08 consumes.**

`prod_plain` is `eq:P08-prodfourier2`, `prod_deriv` is `eq:P08-prodfourier`, and `summable` is the
absolute convergence both displays assert. Nothing else from P02 Packet C enters P08.

**The transported field is spelled `fieldOfCoeff E (z + torusShift (t • v))`** — the shear at
`−t`, per the module docstring. **The `ℓ`-sums run over all of `ℤ^d`**, which agrees with the
source's punctured sum whenever `Ê(0) = 0`, as `eq:P08-rhoE` sets. **`ass:P08-S` enters as
`ProfileSliceRegular`** on each factor being multiplied. -/
structure PacketCFourier (d : ℕ) : Prop where
  /-- `eq:P08-prodfourier2`: the transform of `E_j(t, z+tv)·h` is the shifted convolution of
  `Ê_j` with `ĥ`. -/
  prod_plain : ∀ (t : ℝ) (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (j : Fin d)
      (h G : CylinderL2 d d),
      Summable (fun ℓ : Fin d → ℤ => ‖E ℓ‖) →
      ProfileSliceRegular d h →
      ((G : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
        fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (h : Cylinder d d → ℂ) p) →
      ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
        srcCoeffIntegral d d G k η
          = ∑' ℓ : Fin d → ℤ,
              E ℓ j * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ)
  /-- `eq:P08-prodfourier`: the transform of `E(t, z+tv)·𝒟ₜh`, with the `ℓ`-independent scalar
  `Ê(ℓ)·i(η − tk)` supplied by `dtSymbol_shift`. -/
  prod_deriv : ∀ (t : ℝ) (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
      (h : CylinderL2 d d) (Dth : Fin d → CylinderL2 d d) (G : CylinderL2 d d),
      Summable (fun ℓ : Fin d → ℤ => ‖E ℓ‖) →
      (∀ j : Fin d, ProfileSliceRegular d (Dth j)) →
      IsDtCoeff t h Dth →
      ((G : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
        ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dth j : Cylinder d d → ℂ) p) →
      ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
        srcCoeffIntegral d d G k η
          = ∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
              * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ)
  /-- The absolute convergence of both `ℓ`-sums. -/
  summable : ∀ (t : ℝ) (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (j : Fin d)
      (h : CylinderL2 d d),
      Summable (fun ℓ : Fin d → ℤ => ‖E ℓ‖) →
      ProfileSliceRegular d h →
      ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
        Summable fun ℓ : Fin d → ℤ =>
          E ℓ j * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ)

/-! ## Item 59 — the Fourier action of the regularized nonlinear term -/

/-- **Item 59 — `lem:P08-NLfourier` (`eq:P08-NLfourier`).** The mixed coefficient of
`NL_ε = S_ε(𝓕_ε · 𝒟ₜ S_ε f_ε)` is the outer regularizer symbol times the shifted convolution.

The proof is the blueprint's sketch verbatim: apply `prod_deriv` to the inner product, then
distribute the outer `σ_ε` across the `ℓ`-sum by item 60.

The outer regularizer is carried as the pointwise hypothesis `hNL` rather than through the
repository's `srcRealizes`, which is an a.e. statement at the `Lp`-based `srcCoeff` and does not
compose with the pointwise `srcCoeffIntegral` statements this slice is built from.

Regime: every `ε`, `t`, every field family with summable modulus, every profile satisfying
`ass:P08-S`. -/
theorem NLeps_coeff (S : PacketCFourier d) (ε t : ℝ)
    (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (h : CylinderL2 d d) (Dth : Fin d → CylinderL2 d d) (G NL : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖E ℓ‖)
    (hreg : ∀ j : Fin d, ProfileSliceRegular d (Dth j))
    (hDt : IsDtCoeff t h Dth)
    (hG : (G : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dth j : Cylinder d d → ℂ) p)
    (hNL : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      srcCoeffIntegral d d NL k η
        = (sepsSymbol ε k η : ℂ) * srcCoeffIntegral d d G k η)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d NL k η
      = ∑' ℓ : Fin d → ℤ, (sepsSymbol ε k η : ℂ) * ((∑ j, E ℓ j * dtSymbol t k η j)
          * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ)) := by
  rw [hNL k η, S.prod_deriv t E h Dth G hE hreg hDt hG k η]
  exact multiplier_tsum_comm (n := d) (fun k η => (sepsSymbol ε k η : ℂ))
    (fun ℓ k η => (∑ j, E ℓ j * dtSymbol t k η j)
      * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ)) k η

end

end LandauDamping.Nonlinear
