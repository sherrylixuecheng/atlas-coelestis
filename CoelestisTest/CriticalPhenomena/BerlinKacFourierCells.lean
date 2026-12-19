import Coelestis.CriticalPhenomena.BerlinKacFourierCells

open Coelestis.CriticalPhenomena MeasureTheory

example : (volume.restrict (bkCube 3)).real
    (bkTile (L := 1) (fun _ : Fin 3 => 0)) = 1/8 := by
  rw [bk_tile_volume]
  norm_num [Fintype.card_fun]

example : bkCubeGap (fun _ : Fin 3 => 0) = 0 := by
  simp [bkCubeGap]

example : bkCell 1 (fun _ : Fin 1 => (1/2:ℝ)) 0 = 1 := by
  norm_num [bkCell]
