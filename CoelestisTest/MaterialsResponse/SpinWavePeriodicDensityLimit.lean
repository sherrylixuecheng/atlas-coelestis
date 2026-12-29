import Coelestis.MaterialsResponse.SpinWavePeriodicDensityLimit

/-!
# MR-09 · Small periodic boxes

An odd grid with three sites along a direction has the first nonzero negative
wavevector coordinate −2π/3 at unit spacing. A one-site cube contains only
the excluded zero mode, so its finite occupation density is zero.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.MaterialsResponse

example : spinWavePeriodicMode 1 1 (fun i => if i = 0 then 0 else 1) 0 =
    -(2 * Real.pi / 3) := by
  norm_num [spinWavePeriodicMode]

example : spinWavePeriodicDensity 1 1 1 1 0 = 0 := by
  classical
  have hUniv : (Finset.univ : Finset (Fin 3 → Fin (2 * 0 + 1))) =
      {fun _ => (⟨0, by omega⟩ : Fin (2 * 0 + 1))} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i => Fin.ext (by have h := (m i).isLt; omega)
  unfold spinWavePeriodicDensity
  rw [hUniv]
  simp

end Coelestis.MaterialsResponse
