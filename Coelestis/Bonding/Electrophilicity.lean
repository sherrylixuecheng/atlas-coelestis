import Coelestis.Bonding.ChemicalHardness

/-!
# Electrophilicity index ω = μ²/(2η) as the maximal energy lowering (CB-07 extension)

**Theory.** Parr, Szentpály and Liu (1999) model a ligand that soaks up electrons from an ideal
sea of zero chemical potential by the second-order energy change
`ΔE(ΔN) = μ ΔN + ½ η ΔN²`, where `μ` is the electronic chemical potential and `η` the
curvature hardness `∂²E/∂N²`. For `η > 0` the uptake that minimizes `ΔE` is `ΔN_max = −μ/η`
and the energy lowering there is `ΔE_min = −μ²/(2η) = −ω`, the electrophilicity index.

**Setting and assumptions.**
* `η` here is the *curvature* hardness (`hardnessCurvature I A = I − A` in CB-07), not the
  Parr–Pearson `hardness = (I − A)/2`; in the latter convention `ω = μ²/(4 η_PP)`
  (`electrophilicityIndex_eq_hardness`).
* The positivity `0 < η` is an explicit hypothesis (`hHard`); in the three-point model it reads
  `A < I` (`hConvex`).
* The energy model is CB-07's `quadEnergyChange μ (η/2)`, equal to the three-point quadratic
  `threePointQuad` minus `E(N)`.

**Version.** Quadratic (second-order) energy model with constant `μ` and `η`; the three-point
finite-difference values `μ = −(I+A)/2`, `η = I − A` give `ω = (I+A)²/(8(I−A))`.

**Not covered.** Whether the electrophilicity index correlates with reactivity, higher-order
terms in `ΔN`, the response of `μ` to the external potential, and nucleophilicity indices.

**Proof sketch.** Complete the square: `μ x + η x²/2 = (η/2)(x + μ/η)² − μ²/(2η)`.

Catalogue: extension of CB-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Bonding

/-- Electrophilicity index `ω = μ²/(2η)` (Parr, Szentpály, Liu 1999), `η` the curvature hardness. -/
noncomputable def electrophilicityIndex (μ η : ℝ) : ℝ := μ ^ 2 / (2 * η)

/-- **Maximal energy lowering.** For `η > 0` the model `ΔE(x) = μ x + ½ η x²` attains its strict
global minimum `−ω` exactly at `x = −μ/η`. -/
theorem electrophilicity_max_lowering (μ η : ℝ) (hHard : 0 < η) :
    quadEnergyChange μ (η / 2) (-μ / η) = -electrophilicityIndex μ η ∧
      ∀ x, x ≠ -μ / η → -electrophilicityIndex μ η < quadEnergyChange μ (η / 2) x := by
  have hne : η ≠ 0 := hHard.ne'
  have key : ∀ x, quadEnergyChange μ (η / 2) x =
      η / 2 * (x + μ / η) ^ 2 - electrophilicityIndex μ η := by
    intro x
    unfold quadEnergyChange electrophilicityIndex
    field_simp
    ring
  refine ⟨?_, fun x hx => ?_⟩
  · rw [key]
    have : -μ / η + μ / η = 0 := by ring
    rw [this]
    ring
  · rw [key]
    have hne' : x + μ / η ≠ 0 := by
      intro h
      apply hx
      rw [neg_div]
      linarith
    have hsq : 0 < (x + μ / η) ^ 2 := by positivity

    have : 0 < η / 2 * (x + μ / η) ^ 2 := by positivity
    linarith

/-- In Parr–Pearson units `η_PP = (I − A)/2`, the index reads `μ²/(4 η_PP)`. -/
theorem electrophilicityIndex_eq_hardness (μ I A : ℝ) :
    electrophilicityIndex μ (hardnessCurvature I A) = μ ^ 2 / (4 * hardness I A) := by
  unfold electrophilicityIndex hardnessCurvature hardness
  congr 1
  ring

/-- **Three-point form.** If `A < I`, the CB-07 quadratic through `E(N−1), E(N), E(N+1)`
reaches its strict global minimum `E(N) − ω` at `ΔN = −μ/η` with `μ = −(I+A)/2`, `η = I − A`,
and `ω = (I + A)²/(8(I − A))`. -/
theorem threePointQuad_electrophilicity (Em E0 Ep : ℝ)
    (hConvex : electronAffinity E0 Ep < ionizationEnergy Em E0) :
    threePointQuad Em E0 Ep
        (-chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep) /
          hardnessCurvature (ionizationEnergy Em E0) (electronAffinity E0 Ep)) =
      E0 - electrophilicityIndex (chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep))
        (hardnessCurvature (ionizationEnergy Em E0) (electronAffinity E0 Ep)) ∧
    (∀ x, x ≠ -chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep) /
          hardnessCurvature (ionizationEnergy Em E0) (electronAffinity E0 Ep) →
      E0 - electrophilicityIndex (chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep))
        (hardnessCurvature (ionizationEnergy Em E0) (electronAffinity E0 Ep)) <
        threePointQuad Em E0 Ep x) ∧
    electrophilicityIndex (chemPotential (ionizationEnergy Em E0) (electronAffinity E0 Ep))
        (hardnessCurvature (ionizationEnergy Em E0) (electronAffinity E0 Ep)) =
      (ionizationEnergy Em E0 + electronAffinity E0 Ep) ^ 2 /
        (8 * (ionizationEnergy Em E0 - electronAffinity E0 Ep)) := by
  set I := ionizationEnergy Em E0
  set A := electronAffinity E0 Ep
  have hHard : 0 < hardnessCurvature I A := by unfold hardnessCurvature; linarith
  have hq : ∀ x, threePointQuad Em E0 Ep x =
      E0 + quadEnergyChange (chemPotential I A) (hardnessCurvature I A / 2) x := by
    intro x
    unfold threePointQuad quadEnergyChange hardness hardnessCurvature
    ring
  obtain ⟨h1, h2⟩ := electrophilicity_max_lowering (chemPotential I A) _ hHard
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · rw [hq, h1]; ring
  · rw [hq]; linarith [h2 x hx]
  · unfold electrophilicityIndex chemPotential hardnessCurvature
    rw [div_pow]
    field_simp
    ring

end Coelestis.Bonding
