import Coelestis.QuantumInformation.LiebRobinsonExplicitCone

open Coelestis.QuantumInformation

open LocalityLean LocalityLean.Qudit
open scoped Matrix.Norms.L2Operator

example {Λ ι : Type} {σ : Λ → Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [∀ u, Fintype (σ u)] [∀ u, DecidableEq (σ u)] [∀ u, Nonempty (σ u)] [Fintype ι]
    (Φ : QuditInteraction ι σ) (B : Φ.toGenerators.BoundedGeometry) :
    ‖comm (Φ.toGenerators.evolve 0 (0 : QuditAlgebra σ)) (0 : QuditAlgebra σ)‖ ≤
      2 * ‖(0 : QuditAlgebra σ)‖ * ‖(0 : QuditAlgebra σ)‖ *
        (Φ.toGenerators.boundary (∅ : Set Λ)).card * Real.exp (-1) := by
  have h := qudit_explicit_spacelike_bound Φ B ∅ ∅ (r := 1) (by norm_num) (by simp)
    (by intro y hy x hx; simp [LocalGenerators.regionSites] at hx)
    (a := 0) (b := 0) (t := 0) (by exact Subalgebra.zero_mem _) (by exact Subalgebra.zero_mem _)
    (by norm_num)
  simpa using h

example {Λ ι : Type} {σ : Λ → Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    [∀ u, Fintype (σ u)] [∀ u, DecidableEq (σ u)] [∀ u, Nonempty (σ u)] [Fintype ι]
    (Φ : QuditInteraction ι σ) (B : Φ.toGenerators.BoundedGeometry) (hv : 0 < B.v) :
    ‖comm (Φ.toGenerators.evolve (1 / (2 * B.v)) (0 : QuditAlgebra σ))
      (0 : QuditAlgebra σ)‖ ≤ 0 := by
  have hvt : B.v * (1 / (2 * B.v)) = 1 / 2 := by field_simp [hv.ne']
  have h := qudit_optimized_spacelike_bound Φ B ∅ ∅ (r := 1) (by norm_num) (by simp)
    (by intro y hy x hx; simp [LocalGenerators.regionSites] at hx)
    (a := 0) (b := 0) (t := 1 / (2 * B.v))
    (by exact Subalgebra.zero_mem _) (by exact Subalgebra.zero_mem _)
    (by positivity) (by rw [hvt]; norm_num) (by rw [hvt]; norm_num)
  simpa using h
