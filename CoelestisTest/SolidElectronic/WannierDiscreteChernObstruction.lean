import Coelestis.SolidElectronic.WannierDiscreteChernObstruction

set_option autoImplicit false

open Coelestis.SolidElectronic Matrix QM.Finite

/-! Tests for BS-23. The obstruction theorem itself needs a frame with nonzero
lattice Chern number, which is not constructed here (partial coverage); the
vanishing theorem is applied to a non-constant real rank-one frame. -/

/-- Rank-one frame with real amplitude `r k` at each grid point. -/
private noncomputable def realFrame {K : Type*} (r : K → ℝ) (k : K) :
    Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.diagonal fun _ => (r k : ℂ)

private lemma overlapLink_realFrame {K : Type*} [AddCommGroup K] (r : K → ℝ) (e k : K) :
    overlapLink (realFrame r) e k = ((r k * r (k + e) : ℝ) : ℂ) := by
  simp [overlapLink, realFrame, Complex.star_def]

/-- Known answer: for the ramp frame `r k = k` on `ℤ` and steps `x = 1, y = 0`,
the log curl at `k = 1` is `log 2 + log 4 - (log 2 + log 1) = log 4`. -/
example : latticeLinkLogCurl (realFrame fun k : ℤ => (k : ℝ)) 1 0 1 = Complex.log 4 := by
  simp only [latticeLinkLogCurl, overlapLink_realFrame]
  norm_num

/-- Known answer: the constant unit frame has trivial curl. -/
example : latticeLinkLogCurl (realFrame fun _ : ZMod 2 => (1 : ℝ)) 1 1 0 = 0 := by
  simp only [latticeLinkLogCurl, overlapLink_realFrame]
  norm_num

/-- Witness: the non-constant positive frame `r k = k.val + 1` on the 2-site
torus has nonzero links with zero phase, so its lattice Chern number vanishes. -/
example :
    latticeChernNumber (realFrame fun k : ZMod 2 => (k.val : ℝ) + 1) 1 1 = 0 := by
  have hpos : ∀ k : ZMod 2, 0 < (k.val : ℝ) + 1 := fun k => by positivity
  have hne : ∀ k : ZMod 2,
      overlapLink (realFrame fun k : ZMod 2 => (k.val : ℝ) + 1) 1 k ≠ 0 := by
    intro k
    rw [overlapLink_realFrame]
    exact_mod_cast (mul_pos (hpos k) (hpos (k + 1))).ne'
  have hphase : ∀ k : ZMod 2,
      |(Complex.log (overlapLink (realFrame fun k : ZMod 2 => (k.val : ℝ) + 1) 1 k)).im|
        < Real.pi / 4 := by
    intro k
    rw [overlapLink_realFrame, Complex.log_im,
      Complex.arg_ofReal_of_nonneg (mul_pos (hpos k) (hpos (k + 1))).le, abs_zero]
    positivity
  exact lattice_chern_zero_of_small_link_phases _ 1 1 hne hne hphase hphase

-- The constant rank-one frame has trivial links for arbitrary grid steps.
example {K : Type*} [AddCommGroup K] [Fintype K] (x y : K) :
    latticeChernNumber (fun _ : K => (1 : Matrix (Fin 1) (Fin 1) ℂ)) x y = 0 := by
  apply lattice_chern_zero_of_small_link_phases <;>
    intro k <;>
    simp [overlapLink] <;> positivity
