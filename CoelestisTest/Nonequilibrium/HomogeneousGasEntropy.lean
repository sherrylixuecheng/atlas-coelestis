import Coelestis.Nonequilibrium.HomogeneousGasEntropy

open Coelestis.Nonequilibrium BoltzmannGaussian MeasureTheory

example (t : ℝ) : gasH (fun _ _ => 1) t = 0 := by simp [gasH]

example {μ : Measure GasCollision} [μ.IsOpenPosMeasure]
    {K : GasCollision → ℝ} {f df : ℝ → Velocity3 → ℝ}
    (A : GasEvolution μ K Set.univ f df) (t u : ℝ) (htu : t ≤ u) :
    gasH f u ≤ gasH f t :=
  (homogeneous_gas_H_theorem A isOpen_univ convex_univ).1
    (Set.mem_univ t) (Set.mem_univ u) htu
