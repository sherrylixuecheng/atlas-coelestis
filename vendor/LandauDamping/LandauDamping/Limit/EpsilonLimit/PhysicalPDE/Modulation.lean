import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction

/-!
# R8 Stage 3/4 — the modulation law of the double Fourier inversion

The one algebraic identity the physical-space equation rests on: **a shear translation of the
coefficient field is a modulation of its reconstruction.**  For a lattice mode `l` and a time `t`,

    (coeffShift t l b)(k, η) := b(k − l, η − t·l)

is the coefficient field of `b`'s reconstruction multiplied by the *pullback character*
`e^{i l·(z + t·v)}`, and that is exactly the character whose lattice superposition is
`Limit.barePullbackField`.  So `Limit/CauchyRepair/Shear.lean`'s `shearDot` — the sheared
convolution that carries the nonlinearity of the profile equation — inverts to an honest pointwise
product in `(z, v)`, which is the content of `PhysicalPDE/ShearInversion.lean` one file down.

## Why the unnormalized character has to be named

`PeriodicSynthesis.fourierMode k z = (2π)^{-d/2} e^{i k·z}` carries a normalization, so it is
**not** multiplicative: `e_{k+l}(z) = (2π)^{d/2}·e_k(z)·e_l(z)`.  Every convolution identity below
would then carry a stray `(2π)^{d/2}` per shift.  `latticeChar k z = e^{i k·z}` is the genuine
character — `latticeChar_add` is the multiplicativity that `fourierMode` does not have — and the
single normalization factor is confined to `fourierMode_eq_latticeChar`.

This is the `2π` bookkeeping the blueprint's risk 2 warns about, isolated in one place: the
physical field of `cleanLD.tex`'s definition is `(2π)^{d/2}` times the repo's
`Limit.bareField`, precisely because `bareField` synthesizes the unnormalized coefficients
`bareFieldCoeff` against the *normalized* character.  `PhysicalPDE/Density.lean` pins that factor
as a theorem rather than leaving it in prose.

## Interval and regime

**No hypotheses at all.**  Every statement here is an identity between totals: the lattice series
is a `tsum` and the velocity leg a Bochner integral, both junk (`0`) off their convergence
domains, and the two operations used — reindexing a `tsum` along the group translation
`m ↦ m + l`, and the translation invariance of Lebesgue measure — are unconditional.  Convergence
enters only when these identities are *combined* with an interchange, which is the next file's
business.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis
open scoped RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The unnormalized lattice character -/

/-- **The genuine lattice character `e^{i k·z}`**, without `fourierMode`'s `(2π)^{-d/2}`.

Regime: every `d`, `k`, `z`; unimodular everywhere.  It exists so that the convolution algebra of
this file is normalization-free: `latticeChar` is multiplicative in the mode
(`latticeChar_add`) and `fourierMode` is not. -/
def latticeChar (k : LatticeVec d) (z : X d) : ℂ :=
  Complex.exp (Complex.I * (mixedIntRealDot k z : ℂ))

theorem latticeChar_def (k : LatticeVec d) (z : X d) :
    latticeChar k z = Complex.exp (Complex.I * (mixedIntRealDot k z : ℂ)) := rfl

/-- The normalization, isolated: `e_k(z) = (2π)^{-d/2}·latticeChar k z`. -/
theorem fourierMode_eq_latticeChar (k : LatticeVec d) (z : X d) :
    fourierMode k z = (fourierModeNormalization d : ℂ) * latticeChar k z := rfl

@[simp] theorem norm_latticeChar (k : LatticeVec d) (z : X d) : ‖latticeChar k z‖ = 1 := by
  rw [latticeChar_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The character is continuous in the position — the input every uniform-convergence statement
about a lattice series of characters consumes. -/
theorem continuous_latticeChar (k : LatticeVec d) : Continuous (latticeChar k) := by
  have hdot : Continuous (fun z : X d => (mixedIntRealDot k z : ℝ)) := by
    simp only [mixedIntRealDot_def]
    exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (continuous_apply i)
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))

/-- The pairing is additive in the lattice slot. -/
theorem mixedIntRealDot_add_left (k l : LatticeVec d) (z : X d) :
    mixedIntRealDot (k + l) z = mixedIntRealDot k z + mixedIntRealDot l z := by
  rw [mixedIntRealDot_def, mixedIntRealDot_def, mixedIntRealDot_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  push_cast
  ring

/-- **The character is multiplicative in the mode** — the identity `fourierMode` fails to have. -/
theorem latticeChar_add (k l : LatticeVec d) (z : X d) :
    latticeChar (k + l) z = latticeChar k z * latticeChar l z := by
  rw [latticeChar_def, latticeChar_def, latticeChar_def, ← Complex.exp_add, ← mul_add]
  congr 2
  rw [mixedIntRealDot_add_left]
  push_cast
  ring

/-- The shifted mode, in the form the reindexed lattice series produces it. -/
theorem fourierMode_add (k l : LatticeVec d) (z : X d) :
    fourierMode (k + l) z = latticeChar l z * fourierMode k z := by
  rw [fourierMode_eq_latticeChar, fourierMode_eq_latticeChar, latticeChar_add]
  ring

/-- **The velocity character is multiplicative in the frequency** — the `η`-side companion of
`latticeChar_add`.  `velocityMode` carries no normalization, so unlike `fourierMode` it is
multiplicative as it stands. -/
theorem velocityMode_add (eta xi v : EuclideanSpace ℝ (Fin d)) :
    velocityMode (eta + xi) v = velocityMode eta v * velocityMode xi v := by
  rw [velocityMode_def, velocityMode_def, velocityMode_def, ← Complex.exp_add, ← mul_add]
  congr 2
  rw [inner_add_left]
  push_cast
  ring

/-- The velocity character at a translated frequency, in the form the shear inversion consumes. -/
theorem velocityMode_eq_sub_mul (eta xi v : EuclideanSpace ℝ (Fin d)) :
    velocityMode eta v = velocityMode (eta - xi) v * velocityMode xi v := by
  have h := velocityMode_add (eta - xi) xi v
  rwa [sub_add_cancel] at h

/-! ## The pullback character -/

/-- **The character of the free-transport characteristic**: the position character at `z` times
the velocity character at the trace frequency `t·l` is the position character at the characteristic
point `z + t·v`.

This is the identity that makes `Limit.barePullbackField`'s evaluation at `z + t•v` and
`Limit.bareTrace`'s evaluation at `η = t·k` the *same* convention, read on the two sides of the
inversion. -/
theorem latticeChar_mul_velocityMode (t : ℝ) (l : LatticeVec d) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    latticeChar l z * velocityMode (t • latticeToEuclidean l) v
      = latticeChar l (z + t • euclideanToX v) := by
  rw [latticeChar_def, velocityMode_def, latticeChar_def, ← Complex.exp_add, ← mul_add]
  congr 2
  have hreal : ∀ p q : ℝ, (inner ℝ p q : ℝ) = q * p := fun _ _ => rfl
  have hinner : (⟪t • latticeToEuclidean l, v⟫ : ℝ) = ∑ i, t * (l i : ℝ) * v i := by
    rw [real_inner_smul_left, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hreal, latticeToEuclidean_apply]
    ring
  have hdot : mixedIntRealDot l (z + t • euclideanToX v)
      = mixedIntRealDot l z + ∑ i, t * (l i : ℝ) * v i := by
    rw [mixedIntRealDot_def, mixedIntRealDot_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (l i : ℝ) * (z i + t * v i) = (l i : ℝ) * z i + t * (l i : ℝ) * v i
    ring
  rw [hdot, hinner]
  push_cast
  ring

/-! ## Scalar homogeneity of the inversion -/

/-- The lattice series is homogeneous in the coefficient field.  Unconditional: `tsum_mul_left`
holds over `ℂ` without summability. -/
theorem latticeProfile_const_mul (c : ℂ) (b : MixedCoeffField d d) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    latticeProfile (fun k xi => c * b k xi) z eta = c * latticeProfile b z eta := by
  rw [latticeProfile_def, latticeProfile_def, ← tsum_mul_left]
  exact tsum_congr fun k => by ring

/-- **The double inversion is homogeneous.**  Unconditional — both legs are: `tsum_mul_left` over
`ℂ` and `integral_const_mul`, which holds at the Bochner integral's junk value too. -/
theorem profileReconstruction_const_mul (c : ℂ) (b : MixedCoeffField d d) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (fun k xi => c * b k xi) z v = c * profileReconstruction b z v := by
  rw [profileReconstruction_def, profileReconstruction_def, velocitySynthesis_def,
    velocitySynthesis_def]
  have hpull : (∫ eta : EuclideanSpace ℝ (Fin d),
        c * (latticeProfile b z eta * velocityMode eta v))
      = c * ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile b z eta * velocityMode eta v :=
    integral_const_mul _ _
  have hint : (∫ eta : EuclideanSpace ℝ (Fin d),
        latticeProfile (fun k xi => c * b k xi) z eta * velocityMode eta v)
      = c * ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile b z eta * velocityMode eta v := by
    rw [← hpull]
    refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
    dsimp only
    rw [latticeProfile_const_mul]
    ring
  rw [hint]
  ring

/-! ## The shifted coefficient field -/

/-- **The shear translation of a coefficient field**, `(k, η) ↦ (k − l, η − t·l)`.

This is the argument shift each term of `Limit.shearDot` applies: the lattice mode moves by `l`
and the velocity frequency by the *characteristic* amount `t·l`, which is exactly the free-transport
trace line `η = t k`. -/
def coeffShift (t : ℝ) (l : LatticeVec d) (b : MixedCoeffField d d) : MixedCoeffField d d :=
  fun k eta => b (k - l) (eta - t • latticeToEuclidean l)

theorem coeffShift_apply (t : ℝ) (l : LatticeVec d) (b : MixedCoeffField d d)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    coeffShift t l b k eta = b (k - l) (eta - t • latticeToEuclidean l) := rfl

/-! ## The modulation law, in two legs -/

/-- **The `k`-leg.**  Shifting the lattice mode multiplies the lattice profile by the character of
the shift and translates the velocity frequency.

Unconditional: reindexing a `tsum` along `m ↦ m + l` is an `Equiv`, and `tsum_mul_left` needs no
summability over `ℂ`. -/
theorem latticeProfile_coeffShift (t : ℝ) (l : LatticeVec d) (b : MixedCoeffField d d)
    (z : X d) (eta : EuclideanSpace ℝ (Fin d)) :
    latticeProfile (coeffShift t l b) z eta
      = latticeChar l z * latticeProfile b z (eta - t • latticeToEuclidean l) := by
  rw [latticeProfile_def, latticeProfile_def, ← tsum_mul_left]
  refine ((Equiv.addRight l).tsum_eq
    (fun k : LatticeVec d => coeffShift t l b k eta * fourierMode k z)).symm.trans ?_
  refine tsum_congr fun m => ?_
  change coeffShift t l b (m + l) eta * fourierMode (m + l) z
      = latticeChar l z * (b m (eta - t • latticeToEuclidean l) * fourierMode m z)
  rw [coeffShift_apply, add_sub_cancel_right, fourierMode_add]
  ring

/-- **The full modulation law.**  The double Fourier inversion turns the shear translation into
multiplication by the pullback character `e^{i l·(z + t·v)}`:

    profileReconstruction (coeffShift t l b) z v
      = e^{i l·(z + t·v)} · profileReconstruction b z v .

Unconditional: the `k`-leg is `latticeProfile_coeffShift`, and the `η`-leg is the translation
invariance of Lebesgue measure, which holds for the Bochner integral at its junk value too. -/
theorem profileReconstruction_coeffShift (t : ℝ) (l : LatticeVec d) (b : MixedCoeffField d d)
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    profileReconstruction (coeffShift t l b) z v
      = latticeChar l (z + t • euclideanToX v) * profileReconstruction b z v := by
  set xi0 : EuclideanSpace ℝ (Fin d) := t • latticeToEuclidean l with hxi0
  have hmode : ∀ xi : EuclideanSpace ℝ (Fin d),
      velocityMode (xi + xi0) v = velocityMode xi v * velocityMode xi0 v :=
    fun xi => velocityMode_add xi xi0 v
  have htrans : (∫ eta : EuclideanSpace ℝ (Fin d),
        latticeProfile b z (eta - xi0) * velocityMode eta v)
      = velocityMode xi0 v *
          ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile b z eta * velocityMode eta v := by
    have hshift := integral_add_right_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun eta : EuclideanSpace ℝ (Fin d) => latticeProfile b z (eta - xi0) * velocityMode eta v)
      xi0
    have hpull : (∫ xi : EuclideanSpace ℝ (Fin d),
          velocityMode xi0 v * (latticeProfile b z xi * velocityMode xi v))
        = velocityMode xi0 v *
            ∫ xi : EuclideanSpace ℝ (Fin d), latticeProfile b z xi * velocityMode xi v :=
      integral_const_mul _ _
    rw [← hshift, ← hpull]
    refine integral_congr_ae (Filter.Eventually.of_forall fun xi => ?_)
    dsimp only
    rw [add_sub_cancel_right, hmode]
    ring
  rw [profileReconstruction_def, profileReconstruction_def, velocitySynthesis_def,
    velocitySynthesis_def]
  have hint : (∫ eta : EuclideanSpace ℝ (Fin d),
        latticeProfile (coeffShift t l b) z eta * velocityMode eta v)
      = latticeChar l z * velocityMode xi0 v *
          ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile b z eta * velocityMode eta v := by
    have hcongr : (∫ eta : EuclideanSpace ℝ (Fin d),
          latticeProfile (coeffShift t l b) z eta * velocityMode eta v)
        = latticeChar l z *
            ∫ eta : EuclideanSpace ℝ (Fin d),
              latticeProfile b z (eta - xi0) * velocityMode eta v := by
      have hpull2 : (∫ eta : EuclideanSpace ℝ (Fin d),
            latticeChar l z * (latticeProfile b z (eta - xi0) * velocityMode eta v))
          = latticeChar l z *
              ∫ eta : EuclideanSpace ℝ (Fin d),
                latticeProfile b z (eta - xi0) * velocityMode eta v :=
        integral_const_mul _ _
      rw [← hpull2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun eta => ?_)
      dsimp only
      rw [latticeProfile_coeffShift]
      ring
    rw [hcongr, htrans]
    ring
  rw [hint, ← latticeChar_mul_velocityMode t l z v]
  ring

end

end Limit

end LandauDamping
