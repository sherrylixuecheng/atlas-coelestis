import Coelestis.GeneralRelativity.NullCutAreaRigidity
open MeasureTheory
namespace Coelestis.GeneralRelativity
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f l : X → ℝ) (n : Y → ℝ)
    (hf : Integrable f μ) (hl : Integrable l μ) (hn : Integrable n ν)
    (ho : f ≤ᵐ[μ] l) (hnn : 0 ≤ᵐ[ν] n)
    (h : (∫ x, f x ∂μ) = (∫ x, l x ∂μ) + (∫ y, n y ∂ν)) :
    l =ᵐ[μ] f ∧ n =ᵐ[ν] 0 := null_cut_area_rigidity μ ν f l n hf hl hn ho hnn h

/-- Concrete rigidity on `Bool` with Dirac masses: `first = (1, 3)`, `later = (8, 3)` (indexed
`(false, true)`), `μ = δ_true`, and new generators `new = (0, 4)` with `ν = δ_false`. Areas
`3 = 3 + 0` agree, so the theorem gives `later = first` and `new = 0` almost everywhere; the
functions differ only at points the Dirac masses do not see. -/
example :
    (fun b : Bool => if b then (3 : ℝ) else 8) =ᵐ[Measure.dirac true]
        (fun b : Bool => if b then (3 : ℝ) else 1) ∧
      (fun b : Bool => if b then (4 : ℝ) else 0) =ᵐ[Measure.dirac false] 0 := by
  apply null_cut_area_rigidity
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · rw [Filter.EventuallyLE, ae_dirac_eq, Filter.eventually_pure]
    norm_num
  · rw [Filter.EventuallyLE, ae_dirac_eq, Filter.eventually_pure]
    norm_num
  · simp [integral_dirac]

end Coelestis.GeneralRelativity
