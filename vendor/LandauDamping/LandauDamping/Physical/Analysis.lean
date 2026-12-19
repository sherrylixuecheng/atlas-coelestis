import LandauDamping.Physical.MomentSobolev
import LandauDamping.Physical.TorusDescent
import LandauDamping.Physical.VelocityInversion
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction
import LandauDamping.Limit.CauchyRepair.UniquenessPointwise

/-!
# The analysis map: from a physical function to its mixed coefficient field

`Limit.profileReconstruction` is this repository's **synthesis** map: it turns a coefficient
field `b : MixedCoeffField d d` into a function of `(z, v)` by summing the position lattice
against `Limit.fourierMode` and integrating the velocity frequency against
`Limit.velocitySynthesis`.  A physical competitor arrives as a *function*, so the uniqueness
argument needs the map in the other direction.  This module fixes it.

## The normalization is derived, not chosen

`boxCoeff` carries the factor `(fourierModeNormalization d)⁻¹ · ((2π)^d)⁻¹`, and that factor is
**forced** by the equation `profileReconstruction (physCoeff u) = u` (proved in
`LandauDamping/Physical/Inversion.lean`), not selected for convenience.  Four normalizations
coexist in this development and each is correct in its own layer:

| object | constant |
|---|---|
| `Limit.fourierMode` | `(2π)^{-d/2}` (`fourierModeNormalization`) |
| `Limit.latticeChar` | none |
| `Limit.velocitySynthesis` | `(2π)^{-d}` (`velocitySynthesisNormalization`) |
| `CylinderFourier.Internal.TorusBox.boxMeasure` | total mass `(2π)^d` |

Writing `w(z) = ∑_k c_k e^{i⟪k,z⟫}` with `c_k = (2π)^{-d}∫_{Q_d} w e^{-i⟪k,·⟫}` (Mathlib's
mass-one `UnitAddTorus.mFourierCoeff`, transported to the box by
`CylinderFourier.Internal.TorusBox.mFourierCoeff_eq_boxFourierCoeff`) and
`fourierMode k z = (2π)^{-d/2} e^{i⟪k,z⟫}`, the coefficient that `latticeProfile` must be fed is
`(2π)^{d/2}·c_k` — which is exactly `boxCoeff`.  `boxCoeff_eq_mFourierCoeff` is that statement.

## Regime

Every `d`, every `u`, every `k`, `η`.  All three maps are Bochner integrals, hence carry the
junk value `0` where their integrand is not integrable; nothing in this module asserts
convergence.  `LandauDamping/Physical/MomentIntegrability.lean` supplies the integrability, and
`LandauDamping/Physical/Inversion.lean` the two inversion identities.

## Fidelity

Helpers throughout; no source label.  Register entries: `MATH-R9-reconstruction-injectivity`
(closed by `Physical/Inversion.lean`), `DEC-2` (narrowed by `boxCoeff_eq_mFourierCoeff`, which
supplies the pointwise-box/`mFourierCoeff` pairing it left unbridged).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The position analysis map on the source box -/

/-- **The position analysis map**, normalized so that `Limit.latticeProfile` inverts it:

    boxCoeff u k = (2π)^{d/2} · (2π)^{-d} ∫_{Q_d} u(x) e^{-i⟪k,x⟫} dx .

The leading `(fourierModeNormalization d)⁻¹ = (2π)^{d/2}` is what compensates the normalization
carried by `Limit.fourierMode`, against which `Limit.latticeProfile` sums; the `((2π)^d)⁻¹` is
the box's total mass.  Neither factor is a choice — see the module docstring.

Regime: every `d`, `u`, `k`.  A Bochner integral over `Q_d = (0, 2π]^d`, hence junk (`0`) where
`u` is not integrable on the box. -/
def boxCoeff (u : X d → ℂ) (k : LatticeVec d) : ℂ :=
  ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
    ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
      u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))

theorem boxCoeff_def (u : X d → ℂ) (k : LatticeVec d) :
    boxCoeff u k
      = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) :=
  rfl

/-- `fourierModeNormalization d`, as a nonzero complex scalar. -/
theorem fourierModeNormalization_ne_zero_complex (d : ℕ) :
    ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 := by
  have hpos : (0 : ℝ) < fourierModeNormalization d := by
    rw [fourierModeNormalization]
    have : (0 : ℝ) < Real.sqrt ((2 * Real.pi) ^ d) := by
      refine Real.sqrt_pos.mpr ?_
      positivity
    positivity
  exact_mod_cast hpos.ne'

/-- **GATE U5-a's compatibility statement.**  The pointwise box coefficient of a `2π`-periodic
function is `(2π)^{d/2}` times Mathlib's mass-one `UnitAddTorus.mFourierCoeff` of any torus
representative of it.

No integrability hypothesis is needed: both sides are the same Bochner integral, the two
integrands agreeing at **every** point of the box through `hU`, so the identity holds at the
junk value too.

This is the pairing `DEC-2` left deliberately unbridged; the register entry is narrowed, not
restated, in the commit that lands this declaration.

Regime: every `d`, `u`, `U` with `U ∘ boxToTorus = u`, every `k`. -/
theorem boxCoeff_eq_mFourierCoeff (u : X d → ℂ) (U : UnitAddTorus (Fin d) → ℂ)
    (hU : ∀ x : X d, U (CylinderFourier.Internal.TorusBox.boxToTorus x) = u x)
    (k : LatticeVec d) :
    boxCoeff u k
      = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourierCoeff U k := by
  have hmeas : CylinderFourier.Internal.TorusBox.boxMeasure d
      = (volume : Measure (X d)).restrict
          (CylinderFourier.Internal.TorusBox.sourceBox d) := rfl
  have hint : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
      = ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))
            * U (CylinderFourier.Internal.TorusBox.boxToTorus x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hU x, mul_comm]
  rw [boxCoeff_def, CylinderFourier.Internal.TorusBox.mFourierCoeff_eq_boxFourierCoeff U k,
    Complex.real_smul, hmeas, hint]
  push_cast
  ring

/-- **Box Fourier inversion, in the `boxCoeff`/`fourierMode` pairing.**

A continuous `2π`-periodic function is the sum of its own box coefficients against
`Limit.fourierMode`, with *no* normalization left over — which is the statement that fixes
`boxCoeff`'s constant (module docstring).  The descent to `UnitAddTorus` is
`Limit.exists_continuous_torusDescent`, and the series is Mathlib's
`UnitAddTorus.hasSum_mFourier_series_apply_of_summable` transported by
`boxCoeff_eq_mFourierCoeff`.

Regime: every `d`, every continuous `2π`-periodic `u` with absolutely summable box
coefficients, every `z`. -/
theorem hasSum_boxCoeff_fourierMode {u : X d → ℂ} (hc : Continuous u)
    (hp : PeriodicX2pi u)
    (hsum : Summable fun k : LatticeVec d => ‖boxCoeff u k‖) (z : X d) :
    HasSum (fun k : LatticeVec d => boxCoeff u k * fourierMode k z) (u z) := by
  obtain ⟨U, hUc, hU⟩ := exists_continuous_torusDescent hc hp
  have hbox : ∀ k : LatticeVec d,
      boxCoeff u k = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * UnitAddTorus.mFourierCoeff U k :=
    fun k => boxCoeff_eq_mFourierCoeff u U hU k
  have hne : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
    fourierModeNormalization_ne_zero_complex d
  have hcoeff : ∀ k : LatticeVec d,
      UnitAddTorus.mFourierCoeff U k
        = ((fourierModeNormalization d : ℝ) : ℂ) * boxCoeff u k := by
    intro k
    rw [hbox k, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hsumU : Summable fun k : LatticeVec d => UnitAddTorus.mFourierCoeff U k := by
    have habs : Summable fun k : LatticeVec d =>
        ‖((fourierModeNormalization d : ℝ) : ℂ) * boxCoeff u k‖ := by
      simpa only [norm_mul] using hsum.mul_left ‖((fourierModeNormalization d : ℝ) : ℂ)‖
    refine (Summable.of_norm habs).congr fun k => ?_
    rw [hcoeff k]
  have hHS := hasSum_fourierMode_series_of_periodic' hUc hU hsumU z
  refine hHS.congr_fun fun k => ?_
  rw [hbox k]

/-! ## The mass-one coefficient — the pairing with `latticeChar` -/

/-- **The textbook Fourier coefficient of a `2π`-periodic function on the cover**, normalized by
the box's total mass:

    massOneCoeff u k = (2π)^{-d} ∫_{Q_d} u(x) e^{-i⟪k,x⟫} dx ,

so that `u = ∑_k massOneCoeff u k · e^{i⟪k,x⟫}` with **no** constant in front of the character
(`hasSum_massOneCoeff_latticeChar`).  It is Mathlib's mass-one `UnitAddTorus.mFourierCoeff`
transported to the `2π`-cover (`massOneCoeff_eq_mFourierCoeff`) — i.e. the `ρ̂(k)` of every
textbook display, `cleanLD.tex`'s included.

**Why both this and `Limit.boxCoeff`.**  The two differ by exactly `fourierModeNormalization d`,
and each is the coefficient adapted to one of the two characters this development carries.  The
statement that *falsifies* a wrong pairing is `Limit.boxCoeff_fourierMode` — `boxCoeff` of a single
mode is the Kronecker delta, proved from Mathlib's `UnitAddTorus.orthonormal_mFourier` — and not
`massOneCoeff_eq_mFourierCoeff`, which shares this module's own algebra.  The pairing is:
`boxCoeff` pairs with `Limit.fourierMode = ν_d e^{i⟪k,·⟫}` (so that
`profileReconstruction (physCoeff u) = u`), this one pairs with `Limit.latticeChar = e^{i⟪k,·⟫}`
(so that a lattice *synthesis* against `latticeChar` — which is how `Limit.physicalDensity` and
`Limit.physicalField` are spelled — reads off its own coefficients).  Neither normalization is a
choice; each is forced by the character it is stated against.

Regime: every `d`, `u`, `k`.  A Bochner integral over `Q_d = (0, 2π]^d`, hence junk (`0`) where
`u` is not integrable on the box. -/
def massOneCoeff (u : X d → ℂ) (k : LatticeVec d) : ℂ :=
  (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
    ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
      u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))

theorem massOneCoeff_def (u : X d → ℂ) (k : LatticeVec d) :
    massOneCoeff u k
      = (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹ *
        ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) :=
  rfl

/-- The two position coefficients differ by exactly the mode normalization. -/
theorem massOneCoeff_eq_nu_mul_boxCoeff (u : X d → ℂ) (k : LatticeVec d) :
    massOneCoeff u k = ((fourierModeNormalization d : ℝ) : ℂ) * boxCoeff u k := by
  rw [massOneCoeff_def, boxCoeff_def, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul]

/-- `boxCoeff`, read from the mass-one coefficient. -/
theorem boxCoeff_eq_nu_inv_mul_massOneCoeff (u : X d → ℂ) (k : LatticeVec d) :
    boxCoeff u k = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * massOneCoeff u k := by
  rw [massOneCoeff_eq_nu_mul_boxCoeff, ← mul_assoc,
    inv_mul_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul]

/-- **`massOneCoeff` is Mathlib's `UnitAddTorus.mFourierCoeff`**, with no constant at all — which
is what identifies it as *the* Fourier coefficient a source display means.  Same hypothesis-free
statement as `boxCoeff_eq_mFourierCoeff`: both sides are the same Bochner integral. -/
theorem massOneCoeff_eq_mFourierCoeff (u : X d → ℂ) (U : UnitAddTorus (Fin d) → ℂ)
    (hU : ∀ x : X d, U (CylinderFourier.Internal.TorusBox.boxToTorus x) = u x)
    (k : LatticeVec d) :
    massOneCoeff u k = UnitAddTorus.mFourierCoeff U k := by
  rw [massOneCoeff_eq_nu_mul_boxCoeff, boxCoeff_eq_mFourierCoeff u U hU k, ← mul_assoc,
    mul_inv_cancel₀ (fourierModeNormalization_ne_zero_complex d), one_mul]

/-- A scalar factors out of the mass-one coefficient, unconditionally. -/
theorem massOneCoeff_const_mul (c : ℂ) (u : X d → ℂ) (k : LatticeVec d) :
    massOneCoeff (fun x : X d => c * u x) k = c * massOneCoeff u k := by
  have hmul : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        c * u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
      = c * ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) := by
    have hassoc : (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          c * u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
        = ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
            c * (u x * Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    rw [hassoc]
    exact integral_const_mul c _
  rw [massOneCoeff_def, massOneCoeff_def, hmul]
  ring

/-- **Box Fourier inversion in the mass-one pairing**: a continuous `2π`-periodic function with
absolutely summable coefficients is the sum of its own mass-one coefficients against the
*unnormalized* character `Limit.latticeChar`.  Termwise identical to
`hasSum_boxCoeff_fourierMode`, the two normalizations cancelling against each other.

Regime: every `d`, every continuous `2π`-periodic `u` with `ℓ¹` coefficients, every `z`. -/
theorem hasSum_massOneCoeff_latticeChar {u : X d → ℂ} (hc : Continuous u)
    (hp : PeriodicX2pi u)
    (hsum : Summable fun k : LatticeVec d => ‖boxCoeff u k‖) (z : X d) :
    HasSum (fun k : LatticeVec d => massOneCoeff u k * latticeChar k z) (u z) := by
  refine (hasSum_boxCoeff_fourierMode hc hp hsum z).congr_fun fun k => ?_
  rw [massOneCoeff_eq_nu_mul_boxCoeff, fourierMode_eq_latticeChar]
  ring

/-! ## The mixed analysis map -/

/-- **The analysis map**: the velocity analysis map in `v` (unnormalized, the convention of
`Limit.velocityAnalysis`) followed by the position analysis map in `x`.

    physCoeff u k η = boxCoeff (x ↦ ∫_{ℝ^d} u(x, v) e^{-i⟪η,v⟫} dv) k .

Regime: every `d`, `u`, `k`, `η`; junk where the integrands are not integrable. -/
def physCoeff (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : MixedCoeffField d d :=
  fun k eta => boxCoeff (fun x => velocityAnalysis (u x) eta) k

theorem physCoeff_apply (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff u k eta = boxCoeff (fun x => velocityAnalysis (u x) eta) k := rfl

/-- **The `α`-th velocity moment's coefficient field**, `physCoeff` applied to `v^α u`.  This is
the family a physical competitor contributes to `Limit.UnregProfileSolutionOn.a`.

Regime: every `d`, `u`, `α`, `k`, `η`. -/
def physMomentCoeff (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ) :
    MixedCoeffField d d :=
  physCoeff (fun x v => CylinderFourier.velMonomial α v * u x v)

theorem physMomentCoeff_apply (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin d → ℕ)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physMomentCoeff u α k eta
      = boxCoeff (fun x => velocityAnalysis (fun v => CylinderFourier.velMonomial α v * u x v)
          eta) k := rfl

/-- The zeroth moment's coefficient field is the analysis map itself. -/
theorem physMomentCoeff_zero (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    physMomentCoeff u (0 : Fin d → ℕ) = physCoeff u := by
  have hmon : ∀ v : EuclideanSpace ℝ (Fin d),
      CylinderFourier.velMonomial (0 : Fin d → ℕ) v = 1 := by
    intro v
    rw [CylinderFourier.velMonomial]
    refine Finset.prod_eq_one ?_
    intro j _
    simp
  funext k eta
  rw [physMomentCoeff_apply, physCoeff_apply]
  congr 1
  funext x
  congr 1
  funext v
  rw [hmon v, one_mul]

/-! ## The synthesis is a function of the coefficient field -/

/-- **Item 19.11.**  Two coefficient fields with continuous velocity fibres that agree
`coeffMeasure`-a.e. have the *same* `Limit.profileReconstruction`, at every `(z, v)`.

The a.e.-to-everywhere upgrade is the landed
`Limit.eq_of_ae_eq_coeffMeasure_of_continuous_fibre` (counting measure in the lattice direction
has no nonempty null set; the velocity direction is Lebesgue against continuous fibres), after
which the conclusion is a congruence rather than an estimate.  No integrability or summability
hypothesis appears, which is why this form — rather than the fibre-by-fibre `integral_congr_ae`
one — is what the physical competitor can actually meet.

Regime: every `d`, every pair of fields with continuous fibres, every `z`, `v`. -/
theorem profileReconstruction_congr_of_ae {b b' : MixedCoeffField d d}
    (hb : ∀ k : LatticeVec d, Continuous (b k))
    (hb' : ∀ k : LatticeVec d, Continuous (b' k))
    (hae : mixedCoeffUncurry b =ᵐ[coeffMeasure d d] mixedCoeffUncurry b')
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction b z v = profileReconstruction b' z v := by
  have huncurry : mixedCoeffUncurry b = mixedCoeffUncurry b' :=
    eq_of_ae_eq_coeffMeasure_of_continuous_fibre hb hb' hae
  have hbb : b = b' := by
    funext k eta
    exact congrFun huncurry (k, eta)
  rw [hbb]

end

end Limit

end LandauDamping
