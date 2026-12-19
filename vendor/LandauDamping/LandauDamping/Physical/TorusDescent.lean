import LandauDamping.Base.FieldTrace.Field
import AnalysisBase.HarmonicAnalysis.Cylinder.Internal.TorusBox

/-!
# Descent along `boxToTorus`, and the pointwise Fourier series of a periodic function

The physical-uniqueness layer meets a `2π`-periodic continuous function `u : X d → ℂ` on the
Euclidean cover and needs its **pointwise** Fourier expansion in the repo's own mode family
`PeriodicSynthesis.fourierMode`.  Mathlib supplies exactly one such expansion,
`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`, and it lives on the mass-one torus.
This module is the bridge between the two: it shows that `boxToTorus` is an *open quotient map*,
so a continuous periodic function on the cover descends to a continuous function on the torus,
and then transports Mathlib's expansion back to the cover in the source's normalization.

* `boxToTorus_surjective`, `boxToTorus_eq_iff` — the two set-level facts: every torus point is
  hit, and two cover points have the same image exactly when they differ by a lattice shift
  `PeriodicBox.twoPiShift`.  So the fibres of `boxToTorus` *are* the orbits of the relation whose
  invariants are the `PeriodicBox.PeriodicX2pi` functions.
* `continuous_boxToTorus`, `isOpenQuotientMap_boxToTorus`, `isQuotientMap_boxToTorus` — the
  topological upgrade.  `boxToTorus` factors as a coordinate dilation (a homeomorphism) followed
  by the coordinatewise quotient `ℝ → UnitAddCircle`, and both factors are open quotient maps.
* `exists_continuous_torusDescent` — the descent: a continuous `2π`-periodic `u` on the cover is
  `U ∘ boxToTorus` for a *continuous* `U` on the torus.
* `hasSum_fourierMode_series_of_periodic` — Mathlib's expansion, pulled back to the cover in the
  bare exponential normalization `e^{i k·z}`.
* `hasSum_fourierMode_series_of_periodic'` — the same expansion written against
  `PeriodicSynthesis.fourierMode`, i.e. with the `(2π)^{-d/2}` prefactor divided out.  This is the
  form the physical-uniqueness layer consumes.

## Regime

Generic harmonic analysis: every dimension `d`, every continuous `2π`-periodic `u : X d → ℂ`,
every torus representative `U` of it, and every point `z : X d`.  No Landau-damping object (no
Vlasov equation, no field, no profile class) appears anywhere in this file.  The summability of
`UnitAddTorus.mFourierCoeff U` is a hypothesis throughout; nothing here asserts convergence.

## Fidelity

Helpers only; no source label, hence no `alignment:` row.  The one normalization claim of this
module — that the `(2π)^{-d/2}` carried by `PeriodicSynthesis.fourierMode` cancels *exactly*
against the compensating `(fourierModeNormalization d)⁻¹`, with no residual constant — is proved
inside `hasSum_fourierMode_series_of_periodic'` (R10 blueprint risk R3), not asserted.
-/

open CylinderFourier Geometry MeasureTheory PeriodicBox PeriodicSynthesis
open CylinderFourier.Internal.TorusBox

namespace LandauDamping.Limit

variable {d : ℕ}

/-! ## The fibres of `boxToTorus` -/

/-- **Surjectivity of the quotient.**  Every point of the mass-one torus is `boxToTorus x` for
some `x` on the `2π`-periodic Euclidean cover.

Regime: every `d`. -/
theorem boxToTorus_surjective (d : ℕ) :
    Function.Surjective (CylinderFourier.Internal.TorusBox.boxToTorus (d := d)) := by
  intro y
  choose r hr using fun i : Fin d => QuotientAddGroup.mk_surjective (y i)
  refine ⟨fun i => 2 * Real.pi * r i, ?_⟩
  funext i
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  change ((2 * Real.pi * r i / (2 * Real.pi) : ℝ) : UnitAddCircle) = y i
  rw [mul_div_cancel_left₀ _ hpi]
  exact hr i

/-- Two reals have the same image in `UnitAddCircle` exactly when they differ by an integer. -/
private theorem unitAddCircle_coe_eq_iff (a b : ℝ) :
    ((a : ℝ) : UnitAddCircle) = ((b : ℝ) : UnitAddCircle) ↔ ∃ n : ℤ, b = a + (n : ℝ) := by
  constructor
  · intro h
    have h0 : ((b - a : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    have hn' : (n : ℝ) = b - a := by simpa using hn
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    have hz : ((n : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨n, by simp⟩
    rw [AddCircle.coe_add, hz, add_zero]

/-- **The fibres of `boxToTorus` are the `2π`-lattice orbits.**  Two points of the cover have the
same image on the torus exactly when they differ by a shift `PeriodicBox.twoPiShift m`.

Regime: every `d` and every pair `x, y : X d`. -/
theorem boxToTorus_eq_iff (x y : X d) :
    boxToTorus x = boxToTorus y ↔ ∃ m : LatticeVec d, y = x + twoPiShift m := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hi : ∀ i : Fin d,
        ∃ n : ℤ, y i / (2 * Real.pi) = x i / (2 * Real.pi) + (n : ℝ) := fun i =>
      (unitAddCircle_coe_eq_iff _ _).mp (congrFun h i)
    choose m hm using hi
    refine ⟨m, ?_⟩
    funext i
    have key : y i = x i + 2 * Real.pi * (m i : ℝ) := by
      have h1 : (2 * Real.pi) * (y i / (2 * Real.pi)) = y i := by field_simp
      calc y i = (2 * Real.pi) * (y i / (2 * Real.pi)) := h1.symm
        _ = (2 * Real.pi) * (x i / (2 * Real.pi) + (m i : ℝ)) := by rw [hm i]
        _ = x i + 2 * Real.pi * (m i : ℝ) := by field_simp
    simpa [twoPiShift] using key
  · rintro ⟨m, rfl⟩
    exact (boxToTorus_add_twoPiShift m x).symm

/-! ## `boxToTorus` is an open quotient map -/

/-- Continuity of the coordinatewise quotient `x ↦ (x i / (2π))ᵢ`.  `AnalysisBase` records only
its measurability, which is what the measure bridge needs; the descent needs continuity.

Regime: every `d`. -/
theorem continuous_boxToTorus (d : ℕ) :
    Continuous (CylinderFourier.Internal.TorusBox.boxToTorus (d := d)) :=
  continuous_pi fun i =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply i).div_const _)

/-- The coordinate dilation `x ↦ (x i · (2π)⁻¹)ᵢ` of the cover, as a homeomorphism. -/
private noncomputable def coordDilation (d : ℕ) : X d ≃ₜ X d :=
  Homeomorph.piCongrRight fun _ : Fin d =>
    Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (by positivity)

/-- `boxToTorus` factors as the dilation followed by the coordinatewise group quotient. -/
private theorem boxToTorus_eq_comp (d : ℕ) :
    CylinderFourier.Internal.TorusBox.boxToTorus (d := d)
      = (Pi.map fun _ : Fin d => ((↑·) : ℝ → UnitAddCircle)) ∘ (coordDilation d) := by
  funext x i
  change ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)
      = ((x i * (2 * Real.pi)⁻¹ : ℝ) : UnitAddCircle)
  rw [div_eq_mul_inv]

/-- **`boxToTorus` is an open quotient map.**  It factors as the coordinate dilation
`x ↦ (x i · (2π)⁻¹)ᵢ`, a homeomorphism, followed by the coordinatewise group quotient
`ℝ → ℝ / ℤ`, which is an open quotient map in each slot.

Regime: every `d`. -/
theorem isOpenQuotientMap_boxToTorus (d : ℕ) :
    IsOpenQuotientMap (CylinderFourier.Internal.TorusBox.boxToTorus (d := d)) := by
  rw [boxToTorus_eq_comp d]
  refine IsOpenQuotientMap.comp ?_ ?_
  · exact IsOpenQuotientMap.piMap fun _ : Fin d =>
      QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))
  · exact ⟨(coordDilation d).surjective, (coordDilation d).continuous,
      (coordDilation d).isOpenMap⟩

/-- **`boxToTorus` is a quotient map**: the torus carries exactly the quotient topology of the
`2π`-periodic cover.  This is what makes a descended function continuous as soon as its pullback
is.

Regime: every `d`. -/
theorem isQuotientMap_boxToTorus (d : ℕ) :
    Topology.IsQuotientMap (CylinderFourier.Internal.TorusBox.boxToTorus (d := d)) :=
  (isOpenQuotientMap_boxToTorus d).isQuotientMap

/-! ## Descent of a continuous periodic function -/

/-- **The descent.**  A continuous `2π`-periodic function on the Euclidean cover is the pullback
along `boxToTorus` of a *continuous* function on the mass-one torus.

Regime: every `d` and every continuous `PeriodicBox.PeriodicX2pi` function `u : X d → ℂ`. -/
theorem exists_continuous_torusDescent {u : X d → ℂ}
    (hc : Continuous u) (hp : PeriodicX2pi u) :
    ∃ U : UnitAddTorus (Fin d) → ℂ, Continuous U ∧ ∀ x : X d, U (boxToTorus x) = u x := by
  classical
  have hU : ∀ x : X d,
      u (Classical.choose (boxToTorus_surjective d (boxToTorus x))) = u x := by
    intro x
    obtain ⟨m, hm⟩ := (boxToTorus_eq_iff _ _).mp
      (Classical.choose_spec (boxToTorus_surjective d (boxToTorus x)))
    calc u (Classical.choose (boxToTorus_surjective d (boxToTorus x)))
        = u (Classical.choose (boxToTorus_surjective d (boxToTorus x)) + twoPiShift m) :=
          (hp m _).symm
      _ = u x := by rw [← hm]
  refine ⟨fun y => u (Classical.choose (boxToTorus_surjective d y)), ?_, hU⟩
  rw [(isQuotientMap_boxToTorus d).continuous_iff]
  exact hc.congr fun x => (hU x).symm

/-! ## The pointwise Fourier expansion on the cover -/

/-- **Mathlib's Fourier expansion, transported to the cover.**  If a continuous `U` on the torus
represents `u` and has summable Fourier coefficients, then at *every* point `z` of the cover the
series `∑_k mFourierCoeff U k · e^{i k·z}` converges to `u z`.

Regime: every `d`, every continuous torus representative `U` of `u` with
`Summable (UnitAddTorus.mFourierCoeff U)`, and every `z : X d`.  The exponential is written in
the source convention `e^{i k·z}` (period `2π` in each coordinate), with no `2π` in the
exponent. -/
theorem hasSum_fourierMode_series_of_periodic {u : X d → ℂ}
    {U : UnitAddTorus (Fin d) → ℂ} (hUc : Continuous U)
    (hU : ∀ x : X d, U (boxToTorus x) = u x)
    (hsum : Summable fun k : LatticeVec d => UnitAddTorus.mFourierCoeff U k)
    (z : X d) :
    HasSum (fun k : LatticeVec d =>
      UnitAddTorus.mFourierCoeff U k *
        Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * z i : ℝ) : ℂ))) (u z) := by
  have hfun : ∀ k : LatticeVec d,
      UnitAddTorus.mFourierCoeff U k *
          Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * z i : ℝ) : ℂ))
        = UnitAddTorus.mFourierCoeff U k • UnitAddTorus.mFourier k (boxToTorus z) := fun k => by
    rw [CylinderFourier.Internal.TorusBox.mFourier_boxToTorus, smul_eq_mul]
  have hms := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (f := (⟨U, hUc⟩ : C(UnitAddTorus (Fin d), ℂ))) hsum (boxToTorus z)
  simp only [hfun]
  rw [← hU z]
  exact hms

/-- **The expansion in this repo's mode normalization.**  Same statement as
`hasSum_fourierMode_series_of_periodic`, written against `PeriodicSynthesis.fourierMode`, whose
`(2π)^{-d/2}` prefactor is divided back out by `(fourierModeNormalization d)⁻¹`.  The two
constants cancel *exactly*: no compensating factor is inserted anywhere.

Regime: every `d`, every continuous torus representative `U` of `u` with
`Summable (UnitAddTorus.mFourierCoeff U)`, and every `z : X d`. -/
theorem hasSum_fourierMode_series_of_periodic' {u : X d → ℂ}
    {U : UnitAddTorus (Fin d) → ℂ} (hUc : Continuous U)
    (hU : ∀ x : X d, U (boxToTorus x) = u x)
    (hsum : Summable fun k : LatticeVec d => UnitAddTorus.mFourierCoeff U k)
    (z : X d) :
    HasSum (fun k : LatticeVec d =>
      ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourierCoeff U k *
        fourierMode k z) (u z) := by
  have hpos : (0 : ℝ) < fourierModeNormalization d := by
    rw [fourierModeNormalization]
    have hs : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hN : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hfun : ∀ k : LatticeVec d,
      ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourierCoeff U k *
          fourierMode k z
        = UnitAddTorus.mFourierCoeff U k *
            Complex.exp (Complex.I * ((∑ i, (k i : ℝ) * z i : ℝ) : ℂ)) := fun k => by
    rw [fourierMode_def, mixedIntRealDot_def]
    field_simp
  simpa only [hfun] using hasSum_fourierMode_series_of_periodic (u := u) hUc hU hsum z

end LandauDamping.Limit
