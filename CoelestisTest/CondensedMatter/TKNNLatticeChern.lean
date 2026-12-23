import Coelestis.CondensedMatter.TKNNLatticeChern
import Mathlib.Data.ZMod.Basic

/-!
# Tests for CD-53 (finite-grid TKNN)

A witness that the link hypotheses hold together (the constant rank-one frame on any
finite grid), and known answers: the trivial band has zero lattice Berry flux and zero
grid Hall conductance, and the quantization theorem then returns the integer `0`.
-/

set_option autoImplicit false

open Matrix QM.Finite Coelestis.CondensedMatter

-- Witness: the constant rank-one frame has nonzero links in both directions.
example {K : Type*} [AddCommGroup K] [Fintype K] (x y : K) :
    (∀ k, overlapLink (fun _ : K => (1 : Matrix (Fin 1) (Fin 1) ℂ)) x k ≠ 0) ∧
      (∀ k, overlapLink (fun _ : K => (1 : Matrix (Fin 1) (Fin 1) ℂ)) y k ≠ 0) :=
  ⟨fun _ => by simp [overlapLink], fun _ => by simp [overlapLink]⟩

-- Known answer: every plaquette of the constant frame carries zero Berry flux.
example {K : Type*} [AddCommGroup K] [Fintype K] (x y k : K) :
    latticeBerryFlux (fun _ : K => (1 : Matrix (Fin 1) (Fin 1) ℂ)) x y k = 0 := by
  simp [latticeBerryFlux, chernPlaquette, overlapLink]

-- Known answer: the trivial band has zero grid Hall conductance.
example {K : Type*} [AddCommGroup K] [Fintype K] (e h : ℝ) (x y : K) :
    gridHallConductance e h (fun _ : K => (1 : Matrix (Fin 1) (Fin 1) ℂ)) x y = 0 := by
  simp [gridHallConductance, latticeBerryFlux, chernPlaquette, overlapLink]

-- The quantization theorem applies to the witness.
example {K : Type*} [AddCommGroup K] [Fintype K] (e h : ℝ) (x y : K) :
    ∃ m : ℤ, gridHallConductance e h (fun _ : K => (1 : Matrix (Fin 1) (Fin 1) ℂ)) x y =
      e ^ 2 / h * m ∧
      latticeChernNumber (fun _ : K => (1 : Matrix (Fin 1) (Fin 1) ℂ)) x y = m :=
  gridHallConductance_quantized e h _ x y (fun _ => by simp [overlapLink])
    (fun _ => by simp [overlapLink])

open Coelestis.CondensedMatter Matrix
open scoped Matrix

-- TKNN: a sign-gauged frame on ZMod 3 has nonzero links, an integer Chern number,
-- and the same (zero) Hall conductance as the constant frame.
private noncomputable def signFrame (k : ZMod 3) : Matrix (Fin 1) (Fin 1) ℂ :=
  if k = 0 then -1 else 1

private theorem signFrame_ortho (k : ZMod 3) : (signFrame k)ᴴ * signFrame k = 1 := by
  unfold signFrame; split_ifs <;> simp

private theorem signFrame_link (x k : ZMod 3) : QM.Finite.overlapLink signFrame x k ≠ 0 := by
  unfold QM.Finite.overlapLink signFrame
  split_ifs <;> simp

example (e h : ℝ) : ∃ m : ℤ, gridHallConductance e h signFrame 1 2 = e ^ 2 / h * m ∧
    QM.Finite.latticeChernNumber signFrame 1 2 = m :=
  gridHallConductance_quantized e h signFrame 1 2 (signFrame_link 1) (signFrame_link 2)

example (e h : ℝ) : gridHallConductance e h signFrame 1 2 = 0 := by
  rw [gridHallConductance_eq_of_projector_eq e h signFrame (fun _ => 1) signFrame_ortho
    (fun _ => by simp) (fun k => by rw [← signFrame_ortho k]; unfold signFrame; split_ifs <;> simp)]
  simp [gridHallConductance, latticeBerryFlux, QM.Finite.chernPlaquette, QM.Finite.overlapLink]
