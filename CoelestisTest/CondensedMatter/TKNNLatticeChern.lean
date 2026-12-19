import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# Tests for CD-54 (finite-grid TKNN)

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
