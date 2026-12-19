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

lemma flat_family (n : ℕ) :
    IsSpatialMetricFamily (fun _ : Fin (n + 1) → ℝ => (1 : Matrix (Fin n) (Fin n) ℝ)) Set.univ where
  isOpen := isOpen_univ
  symm _ _ := Matrix.transpose_one
  isUnit_det _ _ := by simp
  smooth _ _ := contDiffOn_const

lemma flat_extrinsicCurvature {n : ℕ} (i j : Fin n) (x : Fin (n + 1) → ℝ) :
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

/-- The FLRW spatial metric `a(t)² δ_{ij}` in three dimensions. -/
def flrw (a : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (a (x 0) ^ 2) • 1

/-- Where `a ≠ 0`. -/
def flrwSet (a : ℝ → ℝ) : Set (Fin 4 → ℝ) := {x | a (x 0) ≠ 0}

lemma flrw_inv (a : ℝ → ℝ) {x : Fin 4 → ℝ} (hx : a (x 0) ≠ 0) :
    (flrw a x)⁻¹ = (a (x 0) ^ 2)⁻¹ • 1 := by
  refine Matrix.inv_eq_left_inv ?_
  rw [flrw, smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ (pow_ne_zero 2 hx), one_smul]

lemma flrw_family {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    IsSpatialMetricFamily (flrw a) (flrwSet a) where
  isOpen := isOpen_ne_fun (ha.continuous.comp (continuous_apply 0)) continuous_const
  symm x _ := by simp [flrw, Matrix.transpose_smul]
  isUnit_det x hx := by
    simp only [flrw, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (pow_ne_zero 2 hx)).isUnit
  smooth i j := by
    simp only [flrw, Matrix.smul_apply, smul_eq_mul]
    have hp : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ => x 0) := contDiff_pi.mp contDiff_id 0
    exact (((ha.comp hp).pow 2).mul contDiff_const).contDiffOn

lemma pd_zero_a_sq {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (c : ℝ) (x : Fin 4 → ℝ) :
    pd 0 (fun z : Fin 4 → ℝ => a (z 0) ^ 2 * c) x = 2 * a (x 0) * deriv a (x 0) * c := by
  have hA : HasFDerivAt (fun z : Fin 4 → ℝ => a (z 0))
      (deriv a (x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    ((ha.differentiable (by simp)) (x 0)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_apply 0 x)
  have hF := (hA.pow 2).mul_const c
  simp only [pd, hF.fderiv]
  simp
  ring

/-- Known answer: `K_{ij} = −a ȧ δ_{ij}`. -/
lemma flrw_extrinsicCurvature {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (i j : Fin 3)
    (x : Fin 4 → ℝ) :
    extrinsicCurvature (flrw a) i j x = -(a (x 0) * deriv a (x 0)) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp only [extrinsicCurvature, flrw, Matrix.smul_apply, smul_eq_mul]
  rw [pd_zero_a_sq ha]
  ring

/-- Known answer: `K = −3 ȧ / a`. -/
lemma flrw_traceK {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {x : Fin 4 → ℝ} (hx : a (x 0) ≠ 0) :
    traceK (flrw a) x = -3 * (deriv a (x 0) / a (x 0)) := by
  simp only [traceK, flrw_inv a hx, flrw_extrinsicCurvature ha, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.one_apply]
  field_simp

/-- Known answer: `K_{ij}K^{ij} = 3 ȧ² / a²`. -/
lemma flrw_normSqK {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {x : Fin 4 → ℝ} (hx : a (x 0) ≠ 0) :
    normSqK (flrw a) x = 3 * (deriv a (x 0) / a (x 0)) ^ 2 := by
  simp only [normSqK, flrw_inv a hx, flrw_extrinsicCurvature ha, Matrix.smul_apply, smul_eq_mul]
  simp [Matrix.one_apply]
  field_simp

/-- Known answer: the slices are flat, `³R = 0`. -/
lemma flrw_slice_scalar (a : ℝ → ℝ) (t : ℝ) (y : Fin 3 → ℝ) :
    scalarCurvature (sliceMetric (flrw a) t) y = 0 := by
  have hc : sliceMetric (flrw a) t = fun _ => (a t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext z
    simp [sliceMetric, flrw]
  rw [hc]
  exact scalarCurvature_eq_zero_of_riemann_eq_zero fun ρ σ μ ν => riemann_const _ ρ σ μ ν y

/-- With GR-23.4: `G_{00} = 3 (ȧ/a)²` for spatially flat FLRW. -/
theorem flrw_einstein_00 {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {t : ℝ} (ht : a t ≠ 0)
    (y : Fin 3 → ℝ) :
    einsteinTensor (gaussianNormalMetric (flrw a)) 0 0 (Fin.cons t y) =
      3 * (deriv a t / a t) ^ 2 := by
  have hx : (Fin.cons t y : Fin 4 → ℝ) ∈ flrwSet a := by simpa [flrwSet] using ht
  have hG := einsteinTensor_normal_normal (flrw_family ha) hx
  rw [flrw_slice_scalar, flrw_traceK ha (by simpa using ht), flrw_normSqK ha (by simpa using ht)]
    at hG
  simp only [Fin.cons_zero] at hG
  linarith

/-- With GR-23.6: the Friedmann equation `(ȧ/a)² = (8π/3) ρ`. -/
theorem flrw_friedmann {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {t : ℝ} (ht : a t ≠ 0)
    (y : Fin 3 → ℝ) (T : Matrix (Fin 4) (Fin 4) ℝ)
    (hEinstein : ∀ μ ν, einsteinTensor (gaussianNormalMetric (flrw a)) μ ν (Fin.cons t y) =
      8 * Real.pi * T μ ν) :
    (deriv a t / a t) ^ 2 = 8 * Real.pi / 3 * T 0 0 := by
  have hx : (Fin.cons t y : Fin 4 → ℝ) ∈ flrwSet a := by simpa [flrwSet] using ht
  have hH := hamiltonian_constraint (flrw_family ha) hx T hEinstein
  rw [flrw_slice_scalar, flrw_traceK ha (by simpa using ht), flrw_normSqK ha (by simpa using ht)]
    at hH
  simp only [Fin.cons_zero] at hH
  linarith

/-- Non-vacuity: for `a(t) = eᵗ` (de Sitter in flat slicing) the extrinsic curvature is nonzero. -/
example : extrinsicCurvature (flrw Real.exp) 0 0 (Fin.cons 0 0) ≠ 0 := by
  rw [flrw_extrinsicCurvature Real.contDiff_exp]
  simp

end Coelestis.GeneralRelativity.Test
