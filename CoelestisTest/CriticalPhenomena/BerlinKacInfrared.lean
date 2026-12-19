import Coelestis.CriticalPhenomena.BerlinKacInfrared

/-! CP-19 · Origin, zone edge and the adjacent dimensions across the threshold. -/

open MeasureTheory Real
namespace Coelestis.CriticalPhenomena

example : (0 : EuclideanSpace ℝ (Fin 2)) ∈ berlinKacZone 2 ∧
    berlinKacGap (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  simp [berlinKacZone, berlinKacGap, Real.pi_pos.le]

example : berlinKacGap (WithLp.toLp 2 (fun _ : Fin 1 => Real.pi)) = 4 := by
  norm_num [berlinKacGap, Fin.sum_univ_one]

example : ¬ IntegrableOn (fun k : EuclideanSpace ℝ (Fin 2) => (berlinKacGap k)⁻¹)
    (berlinKacZone 2) := by
  rw [berlinKac_infrared_iff]
  decide

example : IntegrableOn (fun k : EuclideanSpace ℝ (Fin 3) => (berlinKacGap k)⁻¹)
    (berlinKacZone 3) :=
  berlinKac_infrared_iff.mpr (by decide)

end Coelestis.CriticalPhenomena
