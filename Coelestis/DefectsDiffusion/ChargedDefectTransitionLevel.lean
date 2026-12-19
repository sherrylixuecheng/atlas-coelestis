import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Charged-defect formation energy and thermodynamic transition levels

**Theory.** In the supercell formalism for point defects (Zhang–Northrup 1991; review
Freysoldt et al. 2014), a defect `X` in charge state `q` has formation energy

  `E_f(X^q; E_F) = E_def(q) − E_bulk − Σᵢ nᵢ μᵢ + q (E_F + E_VBM) + E_corr(q)`,

where `E_def(q)` and `E_bulk` are total energies of the supercell with and without the defect,
`nᵢ` atoms of species `i` have been added (`nᵢ > 0`) or removed (`nᵢ < 0`) and exchanged with
reservoirs at chemical potentials `μᵢ`, the electrons are exchanged with a reservoir at the
Fermi level `E_F` measured from the valence-band maximum `E_VBM`, and `E_corr(q)` is a
finite-size (image-charge and potential-alignment) correction.

* `E_f(q; ·)` is affine in `E_F` with slope `q` (`formationEnergy_eq_affine`,
  `hasDerivAt_formationEnergy`).
* For `q ≠ q'` the thermodynamic transition level
  `ε(q/q') = (E_f(q; 0) − E_f(q'; 0)) / (q' − q)` is exactly the Fermi level where the two lines
  cross (`formationEnergy_eq_iff`); it depends only on the supercell energies, the corrections and
  `E_VBM`, not on the chemical potentials or the bulk energy (`transitionLevel_eq`).
* For `q' < q` the more positive charge state `q` has strictly lower formation energy exactly
  when `E_F < ε(q/q')`, and the less positive state `q'` exactly when `E_F > ε(q/q')`: the stable
  charge state switches at the transition level (`formationEnergy_lt_iff`,
  `formationEnergy_gt_iff`).

**Setting and assumptions.** Scalars only. The total energies, corrections, chemical potentials
and `E_VBM` are given numbers (`DefectData`); nothing about how they are computed is assumed.
Charge states are integers.

**Version.** The standard first-principles formula with an additive correction term; the
transition level is the thermodynamic (relaxed-geometry, both states in their own equilibrium
geometry) level, as a crossing of two lines.

**Not covered.** The computation of `E_corr` (Makov–Payne, Freysoldt–Neugebauer–Van de Walle),
band-gap and chemical-potential bounds, optical (vertical) levels, defect concentrations and the
self-consistent Fermi level from charge neutrality, more than two charge states at once (the lower
envelope), and negative-U ordering.

**Proof sketch.** Expand the definition; the differences are affine in `E_F` with slope `q − q'`.

Catalogue id: unassigned (new). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- First-principles input data for one defect in a supercell, indexed by species `ι`:
total energy `Edef q` of the defected supercell in charge state `q`, finite-size correction
`Ecorr q`, bulk supercell energy `Ebulk`, numbers `n i` of atoms of species `i` added (negative:
removed), reservoir chemical potentials `μ i`, and the valence-band maximum `EVBM`. -/
structure DefectData (ι : Type) where
  Edef : ℤ → ℝ
  Ecorr : ℤ → ℝ
  Ebulk : ℝ
  n : ι → ℝ
  μ : ι → ℝ
  EVBM : ℝ

variable {ι : Type} [Fintype ι]

/-- Formation energy `E_f(q; E_F) = E_def(q) − E_bulk − Σᵢ nᵢ μᵢ + q (E_F + E_VBM) + E_corr(q)`. -/
noncomputable def formationEnergy (D : DefectData ι) (q : ℤ) (EF : ℝ) : ℝ :=
  D.Edef q - D.Ebulk - ∑ i, D.n i * D.μ i + q * (EF + D.EVBM) + D.Ecorr q

/-- Thermodynamic transition level `ε(q/q') = (E_f(q; 0) − E_f(q'; 0)) / (q' − q)`. -/
noncomputable def transitionLevel (D : DefectData ι) (q q' : ℤ) : ℝ :=
  (formationEnergy D q 0 - formationEnergy D q' 0) / ((q' : ℝ) - q)

/-- The formation energy is affine in the Fermi level with slope `q`. -/
theorem formationEnergy_eq_affine (D : DefectData ι) (q : ℤ) (EF : ℝ) :
    formationEnergy D q EF = formationEnergy D q 0 + q * EF := by
  simp only [formationEnergy]; ring

/-- The slope of `E_f(q; ·)` is the charge `q`. -/
theorem hasDerivAt_formationEnergy (D : DefectData ι) (q : ℤ) (EF : ℝ) :
    HasDerivAt (formationEnergy D q) (q : ℝ) EF := by
  have e : formationEnergy D q = fun x => formationEnergy D q 0 + (q : ℝ) * x :=
    funext (formationEnergy_eq_affine D q)
  rw [e]
  simpa using ((hasDerivAt_id EF).const_mul (q : ℝ)).const_add (formationEnergy D q 0)

/-- The transition level does not depend on the chemical potentials or on the bulk energy:
`ε(q/q') = (E_def(q) + E_corr(q) − E_def(q') − E_corr(q')) / (q' − q) − E_VBM`. -/
theorem transitionLevel_eq (D : DefectData ι) {q q' : ℤ} (hq : q ≠ q') :
    transitionLevel D q q' =
      (D.Edef q + D.Ecorr q - D.Edef q' - D.Ecorr q') / ((q' : ℝ) - q) - D.EVBM := by
  have h : (q' : ℝ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.symm)
  simp only [transitionLevel, formationEnergy]
  field_simp
  ring

/-- The transition level is symmetric in the two charge states. -/
theorem transitionLevel_comm (D : DefectData ι) (q q' : ℤ) :
    transitionLevel D q q' = transitionLevel D q' q := by
  simp only [transitionLevel]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

/-- **Crossing.** For `q ≠ q'` the two formation-energy lines meet exactly at `E_F = ε(q/q')`. -/
theorem formationEnergy_eq_iff (D : DefectData ι) {q q' : ℤ} (hq : q ≠ q') (EF : ℝ) :
    formationEnergy D q EF = formationEnergy D q' EF ↔ EF = transitionLevel D q q' := by
  have h : (q' : ℝ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.symm)
  rw [formationEnergy_eq_affine D q, formationEnergy_eq_affine D q', transitionLevel,
    eq_div_iff h]
  constructor <;> intro e <;> linarith

/-- **Stability below the level.** For `q' < q`, the more positive charge state `q` is strictly
more stable exactly when `E_F < ε(q/q')`. -/
theorem formationEnergy_lt_iff (D : DefectData ι) {q q' : ℤ} (hlt : q' < q) (EF : ℝ) :
    formationEnergy D q EF < formationEnergy D q' EF ↔ EF < transitionLevel D q q' := by
  have h : 0 < (q : ℝ) - q' := sub_pos.mpr (by exact_mod_cast hlt)
  have e : transitionLevel D q q' =
      (formationEnergy D q' 0 - formationEnergy D q 0) / ((q : ℝ) - q') := by
    rw [transitionLevel, div_eq_div_iff (by linarith) h.ne']; ring
  rw [e, formationEnergy_eq_affine D q, formationEnergy_eq_affine D q', lt_div_iff₀ h]
  constructor <;> intro e <;> linarith

/-- **Stability above the level.** For `q' < q`, the less positive charge state `q'` is strictly
more stable exactly when `E_F > ε(q/q')`. -/
theorem formationEnergy_gt_iff (D : DefectData ι) {q q' : ℤ} (hlt : q' < q) (EF : ℝ) :
    formationEnergy D q' EF < formationEnergy D q EF ↔ transitionLevel D q q' < EF := by
  have h : 0 < (q : ℝ) - q' := sub_pos.mpr (by exact_mod_cast hlt)
  have e : transitionLevel D q q' =
      (formationEnergy D q' 0 - formationEnergy D q 0) / ((q : ℝ) - q') := by
    rw [transitionLevel, div_eq_div_iff (by linarith) h.ne']; ring
  rw [e, formationEnergy_eq_affine D q, formationEnergy_eq_affine D q', div_lt_iff₀ h]
  constructor <;> intro e <;> linarith

end Coelestis.DefectsDiffusion
