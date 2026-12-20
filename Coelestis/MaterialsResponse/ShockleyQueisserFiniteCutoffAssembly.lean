import Coelestis.MaterialsResponse.ShockleyQueisserDiode
import Coelestis.MaterialsResponse.ShockleyQueisserSpectralWindow
set_option autoImplicit false
open Set
namespace Coelestis.MaterialsResponse

theorem shockley_queisser_finite_cutoff_assembly
    (source cell cutoff gain emission incident lo hi vmax G D : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hLo : 0 < lo)
    (hGap : lo ≤ hi) (hCutoff : hi ≤ cutoff) (hV : 0 ≤ vmax)
    (hG : 0 < G) (hD : 0 < D) :
    (∃ x ∈ Icc lo hi ×ˢ Icc 0 vmax,
      IsMaxOn (spectralWindowEfficiency source cell cutoff gain emission incident)
        (Icc lo hi ×ˢ Icc 0 vmax) x) ∧
    (∃ v : ℝ, 0 < v ∧ v < Real.log (1 + G / D) ∧
      (1 + v) * Real.exp v = 1 + G / D ∧
      (v * (G - D * (Real.exp v - 1)) = D * Real.exp v * v^2) ∧
      ∀ u : ℝ, 0 ≤ u → u ≠ v →
        u * (G - D * (Real.exp u - 1)) <
          v * (G - D * (Real.exp v - 1))) := by
  exact ⟨radiative_spectral_window_optimum source cell cutoff gain emission incident lo hi vmax
      hSource hCell hLo hGap hCutoff hV,
    radiative_diode_optimum G D hG hD⟩

end Coelestis.MaterialsResponse
