import Coelestis.PhaseTransformations.SpinodalInstability

/-!
# Coherent spinodal: elastic shift of the spinodal instability (proof)

**Theory.** In a crystalline solid solution whose lattice parameter `a` depends on composition,
a coherent composition modulation is accompanied by elastic strain. In the linear theory of
spinodal decomposition this strain energy adds a positive term to the curvature `f''` of the
free energy of mixing per unit volume, so the linearized Cahn–Hilliard growth rate of PT-13 becomes
`R_coh(k) = −M k² (f'' + 2η²Y + 2κ k²)`,
with `η = (1/a) da/dc` the linear expansion per unit composition change and `Y` an elastic modulus
(`Y = E/(1 − ν)` for an elastically isotropic solid; for a cubic crystal `Y` depends on the
direction of the wave vector and is taken here as the value for one fixed direction).
Consequences, for `M, κ > 0`, `η ≠ 0`, `Y > 0`:
* some mode grows iff `f'' + 2η²Y < 0` (coherent spinodal criterion);
* the coherent instability region `{f'' | f'' + 2η²Y < 0}` is a strict subset of the chemical
  spinodal `{f'' | f'' < 0}`; for `−2η²Y ≤ f'' < 0` the incoherent (chemical) analysis predicts
  growth but no coherent mode grows;
* for every `k ≠ 0` the coherent rate is strictly below the chemical rate,
  `R_coh(k) = R(k) − 2 M η² Y k²`.

**Setting.** Real parameters; one space dimension along the wave vector. `f2` stands for `f''(c₀)`
per unit volume (it must carry the units of `η²Y`), `η` and `Y` are given real parameters, and
`M > 0`, `κ > 0`, `η ≠ 0`, `Y > 0` are explicit hypotheses where used. The coherent growth rate is
the PT-13 rate `spinodalGrowthRate` evaluated at the effective curvature `f2 + 2η²Y`
(`coherentGrowthRate_eq_spinodalGrowthRate`); this file reuses PT-13 and copies none of it.
The elastic term `2η²Y` is a hypothesis-free parametrisation: its factor and normalisation are to be
checked against cahn1961spinodal; this file does not claim the factor is verified.

**Proof sketch.** `R_coh` is `R` with `f''` replaced by `f'' + 2η²Y` (`ring`), so the existence
criterion and the unstable band are PT-13's. With `η ≠ 0`, `Y > 0`, the shift `2η²Y` is positive:
`f'' + 2η²Y < 0` forces `f'' < 0`, while `f'' = −η²Y` lies in the chemical spinodal and not in the
coherent one; and `R_coh(k) − R(k) = −2Mη²Y k² < 0` for `M > 0`, `k ≠ 0`.

**Not covered.** The derivation of the elastic energy `η²Y` per unit squared amplitude from
linear elasticity (Vegard's law, coherency, the plane-wave strain field), the anisotropic
direction dependence of `Y` and the choice of the softest direction, the nonlinear Cahn–Hilliard
equation (PT-12) and its linearization, completeness of Fourier modes, coherency loss, and any
regular-solution form of the coherent spinodal (that would need `f''` per unit volume, not per
site).

Catalogue id: PT-18 (extension of PT-13). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.PhaseTransformations

/-- Growth rate of a coherent composition modulation of wavenumber `k`:
`R_coh(k) = −M k² (f'' + 2η²Y + 2κ k²)`. -/
def coherentGrowthRate (M f2 η Y κ k : ℝ) : ℝ := -M * k ^ 2 * (f2 + 2 * η ^ 2 * Y + 2 * κ * k ^ 2)

/-- The coherent rate is the PT-13 rate at the effective curvature `f'' + 2η²Y`. -/
theorem coherentGrowthRate_eq_spinodalGrowthRate (M f2 η Y κ k : ℝ) :
    coherentGrowthRate M f2 η Y κ k = spinodalGrowthRate M (f2 + 2 * η ^ 2 * Y) κ k := by
  unfold coherentGrowthRate spinodalGrowthRate; ring

/-- Coherent spinodal criterion: for `M, κ > 0`, some coherent mode grows iff `f'' + 2η²Y < 0`. -/
theorem exists_coherentGrowthRate_pos_iff {M f2 η Y κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    (∃ k, 0 < coherentGrowthRate M f2 η Y κ k) ↔ f2 + 2 * η ^ 2 * Y < 0 := by
  simp only [coherentGrowthRate_eq_spinodalGrowthRate]
  exact exists_spinodalGrowthRate_pos_iff hM hκ

/-- Coherent unstable band: for `M, κ > 0`, `R_coh(k) > 0` iff `k ≠ 0` and
`k² < −(f'' + 2η²Y)/(2κ)`. -/
theorem coherentGrowthRate_pos_iff {M f2 η Y κ k : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    0 < coherentGrowthRate M f2 η Y κ k ↔ k ≠ 0 ∧ k ^ 2 < -(f2 + 2 * η ^ 2 * Y) / (2 * κ) := by
  rw [coherentGrowthRate_eq_spinodalGrowthRate]
  exact spinodalGrowthRate_pos_iff hM hκ

/-- The coherent instability region lies strictly inside the chemical spinodal when `η ≠ 0`
and `Y > 0`. -/
theorem coherentSpinodal_ssubset_chemical {η Y : ℝ} (hη : η ≠ 0) (hY : 0 < Y) :
    {f2 : ℝ | f2 + 2 * η ^ 2 * Y < 0} ⊂ {f2 : ℝ | f2 < 0} := by
  have hη2 : 0 < η ^ 2 := sq_pos_iff.mpr hη
  have hshift : 0 < η ^ 2 * Y := mul_pos hη2 hY
  have hsub : {f2 : ℝ | f2 + 2 * η ^ 2 * Y < 0} ⊆ {f2 : ℝ | f2 < 0} := by
    intro f2 hf
    simp only [Set.mem_setOf_eq] at hf ⊢
    linarith
  rw [Set.ssubset_iff_of_subset hsub]
  refine ⟨-(η ^ 2 * Y), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]; linarith
  · simp only [Set.mem_setOf_eq, not_lt]; linarith

/-- Gap between the two spinodals: for `−2η²Y ≤ f'' < 0` some chemical mode grows but no coherent
mode grows. -/
theorem coherent_stable_of_chemical_unstable {M f2 η Y κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hGap : -(2 * η ^ 2 * Y) ≤ f2) (hf : f2 < 0) :
    (∃ k, 0 < spinodalGrowthRate M f2 κ k) ∧ ∀ k, coherentGrowthRate M f2 η Y κ k ≤ 0 := by
  refine ⟨(exists_spinodalGrowthRate_pos_iff hM hκ).mpr hf, fun k => ?_⟩
  rw [coherentGrowthRate_eq_spinodalGrowthRate]
  exact spinodalGrowthRate_nonpos hM.le hκ.le (by linarith) k

/-- Coherency strain slows every non-uniform mode: for `M > 0`, `η ≠ 0`, `Y > 0` and `k ≠ 0`,
the coherent rate is strictly below the chemical rate. -/
theorem coherentGrowthRate_lt_spinodalGrowthRate {M f2 η Y κ k : ℝ} (hM : 0 < M) (hη : η ≠ 0)
    (hY : 0 < Y) (hk : k ≠ 0) :
    coherentGrowthRate M f2 η Y κ k < spinodalGrowthRate M f2 κ k := by
  have hη2 : 0 < η ^ 2 := sq_pos_iff.mpr hη
  have hk2 : 0 < k ^ 2 := sq_pos_iff.mpr hk
  have hdiff : coherentGrowthRate M f2 η Y κ k =
      spinodalGrowthRate M f2 κ k - 2 * (M * k ^ 2) * (η ^ 2 * Y) := by
    unfold coherentGrowthRate spinodalGrowthRate; ring
  have hpos : 0 < 2 * (M * k ^ 2) * (η ^ 2 * Y) :=
    mul_pos (mul_pos two_pos (mul_pos hM hk2)) (mul_pos hη2 hY)
  rw [hdiff]; linarith

end Coelestis.PhaseTransformations
