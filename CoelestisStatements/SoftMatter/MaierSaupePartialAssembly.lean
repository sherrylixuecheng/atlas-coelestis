import CoelestisStatements.SoftMatter.MaierSaupeContinuumCoexistence
import CoelestisStatements.SoftMatter.MaierSaupeSignedDensities
import CoelestisStatements.SoftMatter.MaierSaupeBranch

/-!
# PS-14 · Restricted Maier–Saupe coexistence assembly

This statement combines the already scoped continuum prolate branch with the
fixed-axis signed-density result. It does not cover biaxial or unrestricted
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
  sorry

/-!
The parent exposes three already proved layers without identifying their
domains.  The first is finite-quadrature stationarity, the second is the
explicit two-node stationary-branch calculation, and the third is the
restricted continuum/fixed-axis coexistence assembly above.  In particular,
the last conjunct does not promote either finite quadrature to the continuum
or add biaxial competitors.
-/

/-- The finite-quadrature, branch, and restricted coexistence results hold
together.  The finite-quadrature statement is the self-consistency result
used in the Maier--Saupe mean-field construction of Maier and Saupe (1958).
-/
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
