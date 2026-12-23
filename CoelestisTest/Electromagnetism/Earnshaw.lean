import Coelestis.Electromagnetism.Earnshaw

/-!
# Tests for EL-19 · Earnshaw's theorem

1. **The hypotheses can hold together** (the statements are not vacuous): a constant potential is
   harmonic everywhere in `ℝ³`, and every point is a (non-strict) local minimum of its energy, yet
   by `earnshaw` not a stable equilibrium: strictness is what the theorem excludes. The Coulomb
   hypothesis `x₀ ≠ a_k` holds for two charges at `±e₁` and the midpoint `x₀ = 0`.
2. **Known answers**:
   - `Δ ‖x‖² = 6` in `ℝ³`;
   - the confining (non-harmonic) potential `‖x‖²` does have a stable equilibrium at the origin for
     `q = 1`, so the harmonic hypothesis cannot be dropped;
   - two fixed point charges at `±e₁`: the midpoint is not a stable equilibrium for any test charge.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism InnerProductSpace Laplacian Filter Topology

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Test 1a: a constant potential is harmonic. -/
example (x₀ : R3) : HarmonicAt (fun _ : R3 => (1 : ℝ)) x₀ := harmonicAt_const _

/-- Test 1b: for a constant potential every point is a non-strict local minimum of the energy, but
not a stable (strict) equilibrium. -/
example (q : ℝ) (x₀ : R3) :
    IsLocalMin (fun _ : R3 => q * (1 : ℝ)) x₀ ∧
      ¬ IsStableEquilibrium q (fun _ : R3 => (1 : ℝ)) x₀ :=
  ⟨Filter.Eventually.of_forall fun _ => le_rfl, earnshaw q (harmonicAt_const _)⟩

/-- Test 2a: `Δ ‖x‖² = 6` in `ℝ³`. -/
example (z : R3) : Δ (fun y : R3 => (1 : ℝ) * ‖y - 0‖ ^ 2) z = 6 := by
  rw [laplacian_normSq_sub, finrank_euclideanSpace_fin]
  norm_num

/-- Test 2b: the non-harmonic confining potential `‖x‖²` has a stable equilibrium at the origin. -/
example : IsStableEquilibrium 1 (fun y : R3 => ‖y‖ ^ 2) 0 := by
  unfold IsStableEquilibrium
  filter_upwards [self_mem_nhdsWithin] with y hy
  have : 0 < ‖y‖ := norm_pos_iff.mpr hy
  simpa using pow_pos this 2

/-- The two source positions `±e₁`. -/
private noncomputable def pair : Fin 2 → R3 :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1)]

/-- Test 1c and 2c: the midpoint of two fixed charges is away from both, so it is not a stable
equilibrium for any test charge, whatever the source charges. -/
example (q ε₀ : ℝ) (hε₀ : 0 < ε₀) (Q : Fin 2 → ℝ) :
    ¬ IsStableEquilibrium q (coulombPotential ε₀ Q pair) 0 := by
  refine earnshaw_coulomb q ε₀ hε₀ Q pair fun k => ?_
  intro h
  have h0 := congrArg (fun x : R3 => x 0) h
  fin_cases k <;> simp [pair] at h0

end Coelestis.Electromagnetism.Test
