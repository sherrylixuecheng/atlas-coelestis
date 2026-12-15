/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-!
# Core Definitions (`MatrixSplitDSP.Defs`)

Minimal, proof-free mathematical definitions shared between the proof-free specification file
(`Statement.lean`) and the zero-`sorry` implementation (`Solution.lean`). Every definition uses
standard Mathlib primitives (`ℝ`, `ℂ`, `Matrix`, `ContDiffOn`, `derivWithin`, `Real.sqrt`)
with zero custom axiom structures.
-/

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace MatrixSplitDSP

/-- Real part of the Hermitian quadratic form `vᴴ M v = ∑ i j, star (v i) * M i j * v j`. -/
def sdspQuadFormRe {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) : ℝ :=
  (star v ⬝ᵥ M *ᵥ v).re

/-- Block dissipation matrix `𝒟` for the Hermitian Lyapunov form `yᴴ M y` (`y = (w, w')ᵀ`)
along `w'' + P w = 0`. -/
def lyapunovD {n : Type*} [Fintype n] (P Q S R Q' S' R' : Matrix n n ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (Q' - P * Sᴴ - S * P) (S' + Q - P * R)
    (S'ᴴ + Q - R * P) (R' + S + Sᴴ)

/-- Exact Lyapunov Hermitian block matrix `M = [[Q, S], [Sᴴ, R]]`. -/
def lyapunovM {n : Type*} [Fintype n] (Q S R : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks Q S Sᴴ R

/-- Exact `2 × 2` symmetric spectral matching ceiling `λ_max(u₀, q₀)` at `u₀ = t₀^2 - 1`. -/
noncomputable def heunLmax (u₀ q₀ : ℝ) : ℝ :=
  q₀ + (1 + 2 / u₀ + Real.sqrt ((1 + 2 / u₀) ^ 2 + 4 * (1 + 1 / u₀) * q₀)) / 2

/-- Dimension-free scalar envelope `α(t) = 1 - 2 β_Γ / (t + 1) - β_K / t^2` for Matrix Confluent
Heun-Type systems. -/
noncomputable def matHeunAlpha (βΓ βK t : ℝ) : ℝ :=
  1 - 2 * βΓ / (t + 1) - βK / t ^ 2

/-- Exact derivative `α'(t) = 2 β_Γ / (t + 1)^2 + 2 β_K / t^3`. -/
noncomputable def matHeunAlphaDeriv (βΓ βK t : ℝ) : ℝ :=
  2 * βΓ / (t + 1) ^ 2 + 2 * βK / t ^ 3

/-- Matrix Confluent Heun-Type potential `Q(t) = t^2 C^2 + t Γ - X + (1 / t^2) K`. -/
noncomputable def matHeunQ {n : Type*} [Fintype n] (C X Γ K : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  (t ^ 2 : ℝ) • (C * C) + t • Γ - X + (1 / t ^ 2 : ℝ) • K

/-- Derivative `Q'(t) = 2 t C^2 + Γ - (2 / t^3) K`. -/
noncomputable def matHeunQDeriv {n : Type*} [Fintype n] (C Γ K : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ :=
  (2 * t : ℝ) • (C * C) + Γ - (2 / t ^ 3 : ℝ) • K

/-- A `C²([1, ∞))` vector solution `Ψ : ℝ → n → ℂ` of the Matrix Confluent Heun-Type ODE
`((t^2 - 1) Ψ')' + Q(t) Ψ = 0` on `[1, ∞)` (standard matrix confluent Heun when `K = 0`,
transforming via `u = t^2` into a reduced matrix confluent Heun equation when `Γ = 0`, and a
three-finite-regular-singular-point confluent Heun-type extension at `t = -1, 0, 1` plus `∞`
when both `Γ ≠ 0` and `K ≠ 0`). -/
def SolvesMatrixConfluentHeunODE {n : Type*} [Fintype n] (C X Γ K : Matrix n n ℂ)
    (Ψ : ℝ → n → ℂ) : Prop :=
  (∀ i : n, ContDiffOn ℝ 2 (fun t => Ψ t i) (Set.Ici (1 : ℝ))) ∧
    ∀ t ∈ Set.Ici (1 : ℝ),
      let Ψ' : ℝ → n → ℂ := fun s i => derivWithin (fun u => Ψ u i) (Set.Ici 1) s
      let Ψ'' : ℝ → n → ℂ := fun s i => derivWithin (fun u => Ψ' u i) (Set.Ici 1) s
      (t ^ 2 - 1 : ℝ) • Ψ'' t + (2 * t : ℝ) • Ψ' t + matHeunQ C X Γ K t *ᵥ Ψ t = 0

end MatrixSplitDSP
