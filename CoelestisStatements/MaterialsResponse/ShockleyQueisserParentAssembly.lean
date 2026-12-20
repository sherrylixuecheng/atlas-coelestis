import CoelestisStatements.MaterialsResponse.ShockleyQueisserDiode
import CoelestisStatements.MaterialsResponse.ShockleyQueisserSpectralWindow
import Mathlib
set_option autoImplicit false
open Set
namespace Coelestis.MaterialsResponse
theorem shockley_queisser_parent_assembly
    (source cell cutoff gain emission incident lo hi vmax : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hLo : 0 < lo)
    (hGap : lo ≤ hi) (hCutoff : hi ≤ cutoff) (hV : 0 ≤ vmax)
    (G D : ℝ) (hG : 0 < G) (hD : 0 < D) :
    (∃ x ∈ Icc lo hi ×ˢ Icc 0 vmax,
      IsMaxOn (spectralWindowEfficiency source cell cutoff gain emission incident)
        (Icc lo hi ×ˢ Icc 0 vmax) x) ∧
    (let power := fun x : ℝ => x * (G - D * (Real.exp x - 1))
      ∃ v : ℝ, 0 < v ∧ v < Real.log (1 + G / D) ∧
        (1 + v) * Real.exp v = 1 + G / D ∧ power v = D * Real.exp v * v^2 ∧
        ∀ x : ℝ, 0 ≤ x → x ≠ v → power x < power v) := by
  exact ⟨radiative_spectral_window_optimum source cell cutoff gain emission incident lo hi vmax
      hSource hCell hLo hGap hCutoff hV,
    radiative_diode_optimum G D hG hD⟩
end Coelestis.MaterialsResponse
