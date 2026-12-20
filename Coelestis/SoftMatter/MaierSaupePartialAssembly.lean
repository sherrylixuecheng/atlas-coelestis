import Coelestis.SoftMatter.MaierSaupeContinuumCoexistence
import Coelestis.SoftMatter.MaierSaupeSignedDensities
import Coelestis.SoftMatter.MaierSaupeBranch

/-!
# PS-14 · Restricted Maier–Saupe coexistence assembly

This parent-level result collects the continuum nonnegative uniaxial branch
and the signed fixed-axis density result already proved in their respective
modules.  It does not assert coexistence against biaxial or unrestricted
orientational competitors.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

/-- The two established restricted Maier–Saupe coexistence results hold together. -/
theorem maierSaupe_partial_assembly :
    (let F := fun b x : ℝ => b * x ^ 2 - Real.log (maierSaupeAngularZ x)
      ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧ F b 0 = 0 ∧ F b y = 0 ∧
        (∀ x, 0 ≤ x → 0 ≤ F b x) ∧
        (∀ c, b < c → ∀ x, 0 < x → 0 < F c x) ∧
        (∀ c, c < b → ∀ x ∈ Set.Ico 0 y, F c y < F c x)) ∧
      (∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧
        IsMaierSaupeUniaxialDensity (fun _ => 1) ∧
        IsMaierSaupeUniaxialDensity (maierSaupeGibbsDensity y) ∧
        maierSaupeDensityMoment (maierSaupeGibbsDensity y) = 2 * b * y ∧
        maierSaupeDensityEnergy b (fun _ => 1) = 0 ∧
        maierSaupeDensityEnergy b (maierSaupeGibbsDensity y) = 0 ∧
        (∀ f, IsMaierSaupeUniaxialDensity f → 0 ≤ maierSaupeDensityEnergy b f) ∧
        (∀ f, IsMaierSaupeUniaxialDensity f → maierSaupeDensityMoment f < 0 →
          0 < maierSaupeDensityEnergy b f)) := by
  exact ⟨maierSaupe_continuum_prolate_coexistence, maierSaupe_signed_density_coexistence⟩

/-! The finite quadrature and restricted continuum witnesses are assembled
without promoting them to the unrestricted Maier--Saupe phase diagram. -/
theorem maierSaupe_parent_assembly :
    (∀ {ι : Type*} [Fintype ι] [Nonempty ι]
      (w p : ι → ℝ) (a s : ℝ),
      (∀ i, 0 < w i) → 0 < a →
      deriv (maierSaupeEnergy w p a) s = 0 ↔
        s = maierSaupeMean w p a s) ∧
    (let a : ℝ := 8 * Real.log 2 / 3
      let F := maierSaupeEnergy maierSaupeTwoWeights maierSaupeTwoNodes a
      deriv F 0 = 0 ∧ deriv F (1 / 2) = 0 ∧ F 0 = F (1 / 2)) ∧
    maierSaupe_partial_assembly := by
  refine ⟨?_, maierSaupe_twoNode_equal_stationary_energy,
    maierSaupe_partial_assembly⟩
  intro ι _ _ w p a s hw ha
  exact maierSaupe_stationary_iff w p a s hw ha

end Coelestis.SoftMatter
