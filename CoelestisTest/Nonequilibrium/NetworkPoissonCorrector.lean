import Coelestis.Nonequilibrium.NetworkPoissonCorrector

open Coelestis.Nonequilibrium

example : ∃! f : Fin 2 → ℝ, (1 / 2 * f 0 + 1 / 2 * f 1 = 0) ∧
    networkJumpGenerator (fun _ _ => 1) f = ![1, -1] := by
  simpa [Fin.sum_univ_two] using network_poisson_corrector
    (fun _ _ : Fin 2 => 1) (fun _ => 1 / 2) (![1, -1] : Fin 2 → ℝ)
    (by norm_num) (fun _ _ => Relation.ReflTransGen.single (by norm_num))
    (by norm_num [Fin.sum_univ_two])
    (by intro f; simp [networkJumpGenerator, Fin.sum_univ_two]; ring)
    (by norm_num [Fin.sum_univ_two])
