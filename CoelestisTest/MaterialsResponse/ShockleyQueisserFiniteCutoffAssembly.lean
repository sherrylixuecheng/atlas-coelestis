import Coelestis.MaterialsResponse.ShockleyQueisserFiniteCutoffAssembly
set_option autoImplicit false
open Set
namespace Coelestis.MaterialsResponse

example : ∃ x ∈ Icc (1 : ℝ) 2 ×ˢ Icc 0 3,
    IsMaxOn (spectralWindowEfficiency 2 1 3 1 4) (Icc 1 2 ×ˢ Icc 0 3) x := by
  exact (shockley_queisser_finite_cutoff_assembly 2 1 3 1 1 1 2 3 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1

example : ∃ v : ℝ, 0 < v ∧ v < Real.log (1 + (2 : ℝ) / 1) := by
  have h := (shockley_queisser_finite_cutoff_assembly 2 1 3 1 1 1 2 3 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  exact h.imp (fun v hv => ⟨hv.1, hv.2.1⟩)

end Coelestis.MaterialsResponse
