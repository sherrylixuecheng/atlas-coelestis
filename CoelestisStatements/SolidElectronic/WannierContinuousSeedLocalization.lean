import CoelestisStatements.SolidElectronic.WannierFourierApproximation
import CoelestisStatements.SolidElectronic.WannierSectionAnalyticNormalization
import CoelestisStatements.SolidElectronic.WannierStripDecay

/-!
# BS-10 · Exponential localization from a continuous Bloch seed

Project entire Fourier approximants to a continuous nowhere-zero Bloch
section, normalize on a narrower strip, and shift the Fourier contours.
This gives a periodic normalized gauge with exponential coefficient
decay for a finite analytic projector, including models where no
single fixed orbital overlaps the band at every momentum. A continuous
section and an analytic projector are inputs.
-/

set_option autoImplicit false
open Set Complex Matrix
open scoped Matrix BigOperators

namespace Coelestis.SolidElectronic

theorem wannier_continuous_seed_exponential {ι : Type*} [Fintype ι]
    (P : ℂ → Matrix ι ι ℂ) (u : ι → C(UnitAddTorus Unit, ℂ)) (b B : ℝ)
    (hb : 0 < b) (hB : 0 < B)
    (hCont : ∀ i j, Continuous (fun z => P z i j))
    (hPer : Function.Periodic P (2 * Real.pi : ℂ))
    (hHol : ∀ i j z, |z.im| < b → DifferentiableAt ℂ (fun w => P w i j) z)
    (hIdem : ∀ x : ℝ, P x * P x = P x)
    (hBound : ∀ (x : ℝ) (v : ι → ℂ), ‖P x *ᵥ v‖ ≤ B * ‖v‖)
    (hUnit : ∀ x : ℝ, ‖fun i => u i (wannierAngularTorus (fun _ => x))‖ = 1)
    (hFix : ∀ x : ℝ, P x *ᵥ (fun i => u i (wannierAngularTorus (fun _ => x))) =
      (fun i => u i (wannierAngularTorus (fun _ => x)))) :
    ∃ g : ℂ → ι → ℂ, Function.Periodic g (2 * Real.pi : ℂ) ∧
      (∀ x : ℝ, P x *ᵥ g x = g x ∧ ∑ i, ‖g x i‖ ^ 2 = 1) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
        ‖wannierStripCoeff (fun z => g z i) n‖ ≤ M * Real.exp (-d * |(n : ℝ)|) := by
  sorry

end Coelestis.SolidElectronic
