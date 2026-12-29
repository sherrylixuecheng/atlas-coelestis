import Coelestis.Electromagnetism.BiotSavartStokes
import CoelestisTest.Electromagnetism.BiotSavartNewtonPotential

/-! # EL-17 · Tests for Stokes' theorem on a parametrized square

Known answer (Stokes): the field `V(x) = (0, x₀, 0)` has `curl V = (0, 0, 1)`; for the flat unit
square `Σ(s,t) = s e₀ + t e₁` the flux of `curl V` is `1`, so the circulation of `V` around the
unit square is its area, `1`.

Witness and known answer (Ampère): the non-zero steady current `J` of
`TestBiotSavartNewtonPotential` (supported in the closed ball of radius 2) and the square
`Σ(s,t) = 10 e₀ + s e₁ + t e₂` far from it satisfy every hypothesis of
`magnetostatic_ampere_circulation_of_current_square`; since the surface misses the current, the
circulation of the Biot–Savart field around this loop is `0`. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.TestBiotSavartStokes

open Coelestis.Electromagnetism Coelestis.Shared Space Matrix
open scoped InnerProductSpace

/-! ### Stokes: circulation of `(0, x₀, 0)` around the unit square -/

/-- `V(x) = (0, x₀, 0)`. -/
noncomputable def shear (x : Space 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, x 0, 0]

theorem shear_contDiff : ContDiff ℝ 1 shear := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const
  · show ContDiff ℝ 1 fun x : Space 3 => x 0
    exact Space.eval_contDiff 0
  · exact contDiff_const

theorem curl_shear : (∇ ⨯ shear) = fun _ => WithLp.toLp 2 ![0, 0, 1] := by
  funext x
  ext i
  fin_cases i <;> simp [curl, shear, Space.deriv_const, Space.deriv_component]

/-- The flat unit square `Σ(s,t) = s e₀ + t e₁`. -/
noncomputable def flatSquare (s t : ℝ) : Space 3 := s • basis 0 + t • basis 1

theorem flatSquare_contDiff : ContDiff ℝ 2 fun p : ℝ × ℝ => flatSquare p.1 p.2 :=
  (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

theorem flatSquare_ds (s t : ℝ) : fderiv ℝ (fun u => flatSquare u t) s 1 = basis 0 := by
  have h : HasDerivAt (fun u => flatSquare u t) ((1 : ℝ) • basis 0) s :=
    ((hasDerivAt_id s).smul_const (basis 0)).add_const _
  rw [one_smul] at h
  exact h.deriv

theorem flatSquare_dt (s t : ℝ) : fderiv ℝ (flatSquare s) t 1 = basis 1 := by
  have h : HasDerivAt (flatSquare s) ((1 : ℝ) • basis 1) t :=
    ((hasDerivAt_id t).smul_const (basis 1)).const_add _
  rw [one_smul] at h
  exact h.deriv

/-- Known answer: the circulation of `(0, x₀, 0)` around the unit square is its area, `1`. -/
example : curveIntegral (fun x => innerSL ℝ (Space.mk (shear x).ofLp))
    (squareBoundaryLoop flatSquare flatSquare_contDiff.continuous) = 1 := by
  rw [stokes_parametrizedSquare shear_contDiff flatSquare_contDiff, curl_shear]
  simp only [magnetostaticFlux, flatSquare_ds, flatSquare_dt]
  simp [cross_apply, basis_apply]
  left
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-! ### Ampère: a loop that does not link the current -/

open TestBiotSavartNewtonPotential

/-- The square `Σ(s,t) = 10 e₀ + s e₁ + t e₂`. -/
noncomputable def farSquare (s t : ℝ) : Space 3 := (10 : ℝ) • basis 0 + s • basis 1 + t • basis 2

theorem farSquare_contDiff : ContDiff ℝ 2 fun p : ℝ × ℝ => farSquare p.1 p.2 :=
  (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)

theorem farSquare_notMem (s t : ℝ) : farSquare s t ∉ Metric.closedBall (0 : Space 3) 2 := by
  intro h
  have hnorm : ‖farSquare s t‖ ≤ 2 := by simpa using h
  have hcs := abs_real_inner_le_norm (farSquare s t) (basis 0)
  rw [Space.inner_basis, (basis (d := 3)).orthonormal.1 0, mul_one] at hcs
  have h0 : farSquare s t 0 = 10 := by
    simp [farSquare, basis_apply]
  rw [h0] at hcs
  norm_num at hcs
  linarith

/-- Witness: all hypotheses hold for the non-zero current `J`, and the circulation is `0`. -/
example (μ₀ : ℝ) :
    curveIntegral (fun x => innerSL ℝ (Space.mk
        (biotSavartField μ₀ (Metric.closedBall 0 2) current x).ofLp))
      (squareBoundaryLoop farSquare farSquare_contDiff.continuous) = 0 := by
  have hLoop : ∀ t : unitInterval,
      squareBoundaryLoop farSquare farSquare_contDiff.continuous t ∉ Metric.closedBall 0 2 := by
    intro t
    obtain ⟨s, u, hsu⟩ := squareBoundaryLoop_mem_range farSquare farSquare_contDiff.continuous t
    rw [hsu]
    exact farSquare_notMem s u
  rw [magnetostatic_ampere_circulation_of_current_square μ₀ (isCompact_closedBall 0 2)
    current_contDiff current_support current_div farSquare_contDiff hLoop]
  have hJ (s t : ℝ) : current (farSquare s t) = 0 := current_support _ (farSquare_notMem s t)
  simp [magnetostaticFlux, hJ]

end Coelestis.Electromagnetism.TestBiotSavartStokes
