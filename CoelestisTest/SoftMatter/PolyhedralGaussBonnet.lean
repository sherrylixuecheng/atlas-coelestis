import Coelestis.SoftMatter.PolyhedralGaussBonnet

open Coelestis.SoftMatter

private def tetraVertex (f : Fin 4) (j : Fin 3) : Fin 4 := f + (Fin.castLE (by decide) j) + 1

example :
    (∑ v : Fin 4, (2 * Real.pi - ∑ f : Fin 4, ∑ j : Fin 3,
      if tetraVertex f j = v then Real.pi / 3 else 0)) = 4 * Real.pi := by
  convert polyhedral_gauss_bonnet tetraVertex (fun _ _ => Real.pi / 3) 6 ?_ (by decide) using 1
  · simp [Fintype.card_fin]
    ring
  · intro f
    simp [Fin.sum_univ_three]
    ring
