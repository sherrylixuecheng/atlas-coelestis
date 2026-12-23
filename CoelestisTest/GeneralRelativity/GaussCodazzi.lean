import Coelestis.GeneralRelativity.GaussCodazzi

/-!
# Tests for GR-23 · Gauss–Codazzi equations and the ADM constraints

* **Minkowski space.** `h = 1` (constant) on all of `ℝ^{n+1}` satisfies the hypotheses; its
  slices have `K = 0`, so the theorem gives `G_{00} = 0`.
* **Spatially flat FLRW.** For `n = 3` and `h(t, y) = a(t)² δ_{ij}` with `a` smooth on the open
  set `a(t) ≠ 0`: a direct computation from the definitions gives the known answers
  `K_{ij} = −a ȧ δ_{ij}`, `K = −3ȧ/a`, `K_{ij}K^{ij} = 3ȧ²/a²` and `³R = 0`. With the
  doubly contracted Gauss equation this is `G_{00} = 3(ȧ/a)²`, and with the Hamiltonian
  constraint the Friedmann equation `(ȧ/a)² = (8π/3) ρ`. These data satisfy every hypothesis of
  the theorems with `K ≠ 0` whenever `ȧ ≠ 0` (non-vacuity witness).
-/

open Lightlike Matrix
open scoped ContDiff

noncomputable section

namespace Coelestis.GeneralRelativity.Test

open Coelestis.GeneralRelativity

/-! ## Minkowski space -/

private lemma flat_family (n : ℕ) :
    IsSpatialMetricFamily (fun _ : Fin (n + 1) → ℝ => (1 : Matrix (Fin n) (Fin n) ℝ)) Set.univ where
  isOpen := isOpen_univ
  symm _ _ := Matrix.transpose_one
  isUnit_det _ _ := by simp
  smooth _ _ := contDiffOn_const

private lemma flat_extrinsicCurvature {n : ℕ} (i j : Fin n) (x : Fin (n + 1) → ℝ) :
    extrinsicCurvature (fun _ : Fin (n + 1) → ℝ => (1 : Matrix (Fin n) (Fin n) ℝ)) i j x = 0 := by
  simp [extrinsicCurvature, pd_const]

/-- In Minkowski space the normal–normal Einstein component vanishes, via GR-23.4. -/
example {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    einsteinTensor (gaussianNormalMetric fun _ : Fin (n + 1) → ℝ => (1 : Matrix (Fin n) (Fin n) ℝ))
      0 0 (Fin.cons t y) = 0 := by
  have hG := einsteinTensor_normal_normal (flat_family n) (t := t) (y := y) (Set.mem_univ _)
  have hR : scalarCurvature (sliceMetric (fun _ : Fin (n + 1) → ℝ =>
      (1 : Matrix (Fin n) (Fin n) ℝ)) t) y = 0 :=
    scalarCurvature_eq_zero_of_riemann_eq_zero fun ρ σ μ ν => riemann_const 1 ρ σ μ ν y
  simp only [hR, traceK, normSqK, flat_extrinsicCurvature, mul_zero, Finset.sum_const_zero] at hG
  linarith

/-! ## Spatially flat FLRW -/

example : einsteinTensor (gaussianNormalMetric (flrw Real.exp)) 0 0 (Fin.cons 0 0) = 3 := by
  rw [flrw_einstein_00 Real.contDiff_exp (by simp)]
  simp

example (T : Matrix (Fin 4) (Fin 4) ℝ)
    (hEinstein : ∀ μ ν, einsteinTensor (gaussianNormalMetric (flrw Real.exp)) μ ν (Fin.cons 0 0) =
      8 * Real.pi * T μ ν) : 1 = 8 * Real.pi / 3 * T 0 0 := by
  simpa using flrw_friedmann Real.contDiff_exp (t := 0) (by simp) 0 T hEinstein

/-- Non-vacuity: for `a(t) = eᵗ` (de Sitter in flat slicing) the extrinsic curvature is nonzero. -/
example : extrinsicCurvature (flrw Real.exp) 0 0 (Fin.cons 0 0) ≠ 0 := by
  rw [flrw_extrinsicCurvature Real.contDiff_exp]
  simp

end Coelestis.GeneralRelativity.Test
