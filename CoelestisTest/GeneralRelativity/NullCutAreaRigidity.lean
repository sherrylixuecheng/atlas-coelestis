import Coelestis.GeneralRelativity.NullCutAreaRigidity
open MeasureTheory
namespace Coelestis.GeneralRelativity
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f l : X → ℝ) (n : Y → ℝ)
    (hf : Integrable f μ) (hl : Integrable l μ) (hn : Integrable n ν)
    (ho : f ≤ᵐ[μ] l) (hnn : 0 ≤ᵐ[ν] n)
    (h : (∫ x, f x ∂μ) = (∫ x, l x ∂μ) + (∫ y, n y ∂ν)) :
    l =ᵐ[μ] f ∧ n =ᵐ[ν] 0 := null_cut_area_rigidity μ ν f l n hf hl hn ho hnn h
end Coelestis.GeneralRelativity
