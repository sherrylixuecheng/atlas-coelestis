import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Coelestis.QuantumFieldTheory.GoldstoneHessian

/-!
# Rigid-motion zero modes of the molecular Hessian (3N − 6 and 3N − 5)

A potential energy surface `V` of `N` atoms in three dimensions is invariant under rigid
translations and proper rotations. At a stationary configuration `x₀` its Hessian annihilates the
three translation vectors `(c)_a` and the three infinitesimal rotations `(ω × x₀_a)_a`. The map
`(c, ω) ↦ (c + ω × x₀_a)_a` is linear and injective when the configuration is not collinear, so
the Hessian has rank at most `3N − 6`. When at least two atoms are at different positions its
kernel is at most one-dimensional, which gives rank at most `3N − 5`; this covers collinear
configurations.

Setting and assumptions (each an explicit hypothesis):
* configurations are `x : Fin N → Fin 3 → ℝ` (atom `a` at `x a`);
* `hDiff`: `V` is differentiable everywhere, and `hHess`: its derivative `fderiv ℝ V` is
  differentiable at `x₀`. This is weaker than `C²`, which implies both; the Hessian is
  `fderiv ℝ (fderiv ℝ V) x₀`, and no symmetry of it is used;
* `hStationary`: `fderiv ℝ V x₀ = 0`;
* `hTrans`: `V (fun a => x a + c) = V x` for every translation `c` and every `x`;
* `hRot`: `V (fun a => R *ᵥ x a) = V x` for every `R ∈ SO(3)` (Mathlib's
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ`) and every `x`. Invariance under the full group is
  assumed; the proof only uses the three one-parameter families of rotations about the coordinate
  axes;
* non-collinearity: some three atoms `a, b, d` have `(x₀ b - x₀ a) × (x₀ d - x₀ a) ≠ 0`;
* for the `3N − 5` bound: some two atoms have `x₀ a ≠ x₀ b`.

Rank means `Module.finrank` of the range of the Hessian viewed as a linear map from
configurations to linear functionals. Natural-number subtraction is used in `3 * N - 6`; the
non-collinear hypothesis forces `N ≥ 3`, and the proof gives `rank + 6 ≤ 3N`.

Proof sketch.
* Translations: `V (x + t • c) = V x`, so `fderiv V` is constant along the line `x₀ + t • c`;
  differentiating at `t = 0` gives `Hess (c)_a = 0`.
* Rotations: the Rodrigues families `R(t) = 1 + sin t • K + (1 - cos t) • K²` for the three
  axis generators `K` lie in `SO(3)`, start at `1` and have velocity `K`. QF-123's
  `goldstone_hessian_zero_mode` then gives `Hess (K x₀_a)_a = 0`, and `ω × v` is the combination
  `ω₀ K_x v + ω₁ K_y v + ω₂ K_z v`.
* Independence: `c + ω × x₀_a = 0` for all `a` gives `ω × (x₀_b - x₀_a) = 0`. Two such vectors
  with nonzero cross product `w` give `ω × w = 0` (Jacobi) and `ω · w = 0` (triple product), and
  Lagrange's identity `|ω × w|² = |ω|²|w|² - (ω · w)²` forces `ω = 0`. For two distinct atoms
  the same identity shows that `(c, ω) ↦ ω · d` is injective on the kernel, so the kernel has
  dimension at most one.
* Counting: the range of `rigidMode x₀` lies in the kernel of the Hessian; rank–nullity on
  `3N` coordinates.

Not covered: equality of the rank with `3N − 6` (a nondegenerate minimum), mass weighting and the
Eckart frame (VR-02), the Wilson GF correspondence of nonzero modes (VR-17), the classification
of the stationary point, and anything beyond the Hessian at a single point.

Related: QF-123 (`goldstone_hessian_zero_mode`), the generic symmetry zero-mode lemma used for the
rotations; MD-03 (equivariance).

Catalogue id: VR-24 (extension of VR-01). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Matrix

/-- The rigid-motion displacement `(c, ω) ↦ (c + ω × x_a)_a` at the configuration `x`: a
translation by `c` plus the infinitesimal rotation with angular velocity `ω`. -/
def rigidMode {N : ℕ} (x : Fin N → Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] (Fin N → Fin 3 → ℝ) where
  toFun p a := p.1 + p.2 ⨯₃ x a
  map_add' p q := by
    funext a
    simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, Pi.add_apply]
    abel
  map_smul' r p := by
    funext a
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply, smul_add]

private theorem rigidMode_apply {N : ℕ} (x : Fin N → Fin 3 → ℝ) (c ω : Fin 3 → ℝ)
    (a : Fin N) : rigidMode x (c, ω) a = c + ω ⨯₃ x a := rfl

/-! ### Rotation generators and Rodrigues families -/

/-- Generator of rotations about the first axis: `K_x v = e_x × v`. -/
private def genX : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]

/-- Generator of rotations about the second axis: `K_y v = e_y × v`. -/
private def genY : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]

/-- Generator of rotations about the third axis: `K_z v = e_z × v`. -/
private def genZ : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- The Rodrigues family `1 + sin t • K + (1 - cos t) • K²`. -/
private noncomputable def axisRotation (K : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin t • K + (1 - Real.cos t) • (K * K)

private theorem axisRotation_zero (K : Matrix (Fin 3) (Fin 3) ℝ) : axisRotation K 0 = 1 := by
  simp [axisRotation]

private theorem hasDerivAt_axisRotation_mulVec (K : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → ℝ) : HasDerivAt (fun t => axisRotation K t *ᵥ v) (K *ᵥ v) 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) v).add ((Real.hasDerivAt_sin 0).smul_const (K *ᵥ v))).add
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).smul_const ((K * K) *ᵥ v))
  convert h using 1
  · funext t
    simp only [axisRotation, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.sub_apply]
  · simp

private theorem axisRotation_genX_mem (t : ℝ) :
    axisRotation genX t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h := Real.sin_sq_add_cos_sq t
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, genX, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      nlinarith [h]
  · simp [axisRotation, genX, Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;> nlinarith [h]

private theorem axisRotation_genY_mem (t : ℝ) :
    axisRotation genY t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h := Real.sin_sq_add_cos_sq t
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, genY, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      nlinarith [h]
  · simp [axisRotation, genY, Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;> nlinarith [h]

private theorem axisRotation_genZ_mem (t : ℝ) :
    axisRotation genZ t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h := Real.sin_sq_add_cos_sq t
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, genZ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      nlinarith [h]
  · simp [axisRotation, genZ, Matrix.det_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;> nlinarith [h]

/-- `rigidMode x (c, ω)` as a translation plus a combination of the three axis rotations. -/
private theorem rigidMode_decomp {N : ℕ} (x : Fin N → Fin 3 → ℝ) (c ω : Fin 3 → ℝ) :
    rigidMode x (c, ω) = (fun _ => c) + ω 0 • (fun a => genX *ᵥ x a) +
      ω 1 • (fun a => genY *ᵥ x a) + ω 2 • (fun a => genZ *ᵥ x a) := by
  ext a i
  fin_cases i <;>
    simp [rigidMode_apply, genX, genY, genZ, cross_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;> ring

/-! ### Zero modes of the Hessian -/

/-- Translations: the Hessian annihilates the uniform displacement `(c)_a`. -/
private theorem hessian_translation_eq_zero {N : ℕ} (V : (Fin N → Fin 3 → ℝ) → ℝ)
    (x₀ : Fin N → Fin 3 → ℝ)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) x₀)
    (hStationary : fderiv ℝ V x₀ = 0)
    (hTrans : ∀ (c : Fin 3 → ℝ) (x : Fin N → Fin 3 → ℝ), V (fun a => x a + c) = V x)
    (c : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ V) x₀ (fun _ => c) = 0 := by
  have hConst (t : ℝ) : fderiv ℝ V (x₀ + t • fun _ : Fin N => c) = 0 := by
    have hFun : (fun x => V (x + t • fun _ : Fin N => c)) = V := by
      funext x
      have hEq : (x + t • fun _ : Fin N => c) = fun a => x a + t • c := by
        funext a
        simp
      rw [hEq]
      exact hTrans (t • c) x
    rw [← fderiv_comp_add_right (f := V) (x := x₀), hFun, hStationary]
  have hLine : HasDerivAt (fun t : ℝ => x₀ + t • fun _ : Fin N => c) (fun _ => c) 0 := by
    simpa using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (fun _ : Fin N => c)).const_add x₀
  have hAlong : HasDerivAt (fun t : ℝ => fderiv ℝ V (x₀ + t • fun _ : Fin N => c))
      (fderiv ℝ (fderiv ℝ V) x₀ (fun _ => c)) 0 :=
    hHess.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hConstFun : (fun t : ℝ => fderiv ℝ V (x₀ + t • fun _ : Fin N => c)) = fun _ => 0 :=
    funext hConst
  rw [hConstFun] at hAlong
  exact hAlong.unique (hasDerivAt_const 0 0)

/-- The same rotation `M` applied to every atom, as a continuous linear map. -/
private noncomputable def atomwise {N : ℕ} (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Fin N → Fin 3 → ℝ) →L[ℝ] (Fin N → Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi fun a => (Matrix.toLin' M).comp (LinearMap.proj a))

private theorem atomwise_apply {N : ℕ} (M : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin N → Fin 3 → ℝ) : atomwise M x = fun a => M *ᵥ x a := by
  funext a
  simp [atomwise]

/-- Rotations: along a one-parameter family `R(t) ∈ SO(3)` with `R 0 = 1` and velocity `K`, the
Hessian annihilates `(K x₀_a)_a`. This is QF-123 applied to `S t = atomwise (R t)`. -/
private theorem hessian_rotation_eq_zero {N : ℕ} (V : (Fin N → Fin 3 → ℝ) → ℝ)
    (x₀ : Fin N → Fin 3 → ℝ)
    (hDiff : Differentiable ℝ V)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) x₀)
    (hStationary : fderiv ℝ V x₀ = 0)
    (hRot : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Fin N → Fin 3 → ℝ,
      V (fun a => R *ᵥ x a) = V x)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ)
    (hMem : ∀ t, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR0 : R 0 = 1)
    (hDeriv : ∀ v : Fin 3 → ℝ, HasDerivAt (fun t => R t *ᵥ v) (K *ᵥ v) 0) :
    fderiv ℝ (fderiv ℝ V) x₀ (fun a => K *ᵥ x₀ a) = 0 := by
  by_cases hZero : (fun a => K *ᵥ x₀ a) = 0
  · rw [hZero, map_zero]
  have hSurj (t : ℝ) : Function.Surjective (atomwise (N := N) (R t)) := by
    intro y
    refine ⟨fun a => (R t)ᵀ *ᵥ y a, ?_⟩
    have hOrth : R t * (R t)ᵀ = 1 :=
      (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp (hMem t)).1
    rw [atomwise_apply]
    funext a
    simp only [Matrix.mulVec_mulVec, hOrth, Matrix.one_mulVec]
  have hInv (t : ℝ) (x : Fin N → Fin 3 → ℝ) : V (atomwise (R t) x) = V x := by
    rw [atomwise_apply]
    exact hRot (R t) (hMem t) x
  have hBase : atomwise (R 0) x₀ = x₀ := by
    rw [atomwise_apply, hR0]
    funext a
    exact Matrix.one_mulVec _
  have hOrbitFun : (fun t => atomwise (R t) x₀) = fun t a => R t *ᵥ x₀ a :=
    funext fun t => atomwise_apply (R t) x₀
  have hOrbit : HasDerivAt (fun t => atomwise (R t) x₀) (fun a => K *ᵥ x₀ a) 0 := by
    rw [hOrbitFun]
    exact hasDerivAt_pi.mpr fun a => hDeriv (x₀ a)
  exact (Coelestis.QuantumFieldTheory.goldstone_hessian_zero_mode V (fun t => atomwise (R t)) x₀
    (fun a => K *ᵥ x₀ a) hDiff hHess hStationary hSurj hInv hBase hOrbit hZero).2

theorem hessian_rigidMode_eq_zero {N : ℕ} (V : (Fin N → Fin 3 → ℝ) → ℝ)
    (x₀ : Fin N → Fin 3 → ℝ)
    (hDiff : Differentiable ℝ V)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) x₀)
    (hStationary : fderiv ℝ V x₀ = 0)
    (hTrans : ∀ (c : Fin 3 → ℝ) (x : Fin N → Fin 3 → ℝ), V (fun a => x a + c) = V x)
    (hRot : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Fin N → Fin 3 → ℝ,
      V (fun a => R *ᵥ x a) = V x)
    (c ω : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ V) x₀ (rigidMode x₀ (c, ω)) = 0 := by
  have hT := hessian_translation_eq_zero V x₀ hHess hStationary hTrans c
  have hX := hessian_rotation_eq_zero V x₀ hDiff hHess hStationary hRot (axisRotation genX) genX
    axisRotation_genX_mem (axisRotation_zero genX) (hasDerivAt_axisRotation_mulVec genX)
  have hY := hessian_rotation_eq_zero V x₀ hDiff hHess hStationary hRot (axisRotation genY) genY
    axisRotation_genY_mem (axisRotation_zero genY) (hasDerivAt_axisRotation_mulVec genY)
  have hZ := hessian_rotation_eq_zero V x₀ hDiff hHess hStationary hRot (axisRotation genZ) genZ
    axisRotation_genZ_mem (axisRotation_zero genZ) (hasDerivAt_axisRotation_mulVec genZ)
  rw [rigidMode_decomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, hT, hX, hY, hZ]
  simp

/-! ### Independence of the rigid modes -/

/-- Lagrange's identity: `ω × d = 0` and `ω · d = 0` with `d ≠ 0` force `ω = 0`. -/
private theorem eq_zero_of_cross_eq_zero_of_dot_eq_zero (ω d : Fin 3 → ℝ) (hd : d ≠ 0)
    (hCross : ω ⨯₃ d = 0) (hDot : ω ⬝ᵥ d = 0) : ω = 0 := by
  have h := cross_dot_cross ω d ω d
  rw [hCross, hDot, zero_dotProduct, zero_mul, sub_zero] at h
  have hdd : d ⬝ᵥ d ≠ 0 := fun h' => hd (dotProduct_self_eq_zero.mp h')
  have hωω : ω ⬝ᵥ ω = 0 := by
    rcases mul_eq_zero.mp h.symm with h1 | h1
    · exact h1
    · exact absurd h1 hdd
  exact dotProduct_self_eq_zero.mp hωω

/-- An `ω` with `ω × u = 0` and `ω × v = 0` for `u × v ≠ 0` vanishes. -/
private theorem eq_zero_of_cross_eq_zero_of_cross_ne (ω u v : Fin 3 → ℝ)
    (hu : ω ⨯₃ u = 0) (hv : ω ⨯₃ v = 0) (huv : u ⨯₃ v ≠ 0) : ω = 0 := by
  have hJ := jacobi_cross ω u v
  rw [← cross_anticomm ω v, hv, neg_zero, hu] at hJ
  simp only [map_zero, LinearMap.zero_apply, add_zero] at hJ
  have hDot : ω ⬝ᵥ u ⨯₃ v = 0 := by
    rw [triple_product_permutation, ← cross_anticomm ω v, hv, neg_zero, dotProduct_zero]
  exact eq_zero_of_cross_eq_zero_of_dot_eq_zero ω (u ⨯₃ v) huv hJ hDot

/-- A kernel vector of `rigidMode x` has `ω × (x b - x a) = 0` for every pair of atoms. -/
private theorem cross_sub_eq_zero_of_rigidMode_eq_zero {N : ℕ} (x : Fin N → Fin 3 → ℝ)
    (c ω : Fin 3 → ℝ) (h : rigidMode x (c, ω) = 0) (a b : Fin N) :
    ω ⨯₃ (x b - x a) = 0 := by
  have ha := congrFun h a
  have hb := congrFun h b
  rw [rigidMode_apply, Pi.zero_apply] at ha hb
  rw [map_sub, ← neg_eq_of_add_eq_zero_right ha, ← neg_eq_of_add_eq_zero_right hb, sub_self]

theorem rigidMode_injective_of_not_collinear {N : ℕ} (x : Fin N → Fin 3 → ℝ)
    (hNonCollinear : ∃ a b d : Fin N, (x b - x a) ⨯₃ (x d - x a) ≠ 0) :
    Function.Injective (rigidMode x) := by
  obtain ⟨a, b, d, hNC⟩ := hNonCollinear
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, ω⟩ h
  have hω : ω = 0 := eq_zero_of_cross_eq_zero_of_cross_ne ω (x b - x a) (x d - x a)
    (cross_sub_eq_zero_of_rigidMode_eq_zero x c ω h a b)
    (cross_sub_eq_zero_of_rigidMode_eq_zero x c ω h a d) hNC
  have ha := congrFun h a
  rw [rigidMode_apply, Pi.zero_apply, hω, map_zero, LinearMap.zero_apply, add_zero] at ha
  rw [ha, hω]
  rfl

/-! ### Counting -/

private theorem finrank_configuration (N : ℕ) :
    Module.finrank ℝ (Fin N → Fin 3 → ℝ) = 3 * N := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

private theorem finrank_range_hessian_add_le {N : ℕ} (V : (Fin N → Fin 3 → ℝ) → ℝ)
    (x₀ : Fin N → Fin 3 → ℝ)
    (hDiff : Differentiable ℝ V)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) x₀)
    (hStationary : fderiv ℝ V x₀ = 0)
    (hTrans : ∀ (c : Fin 3 → ℝ) (x : Fin N → Fin 3 → ℝ), V (fun a => x a + c) = V x)
    (hRot : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Fin N → Fin 3 → ℝ,
      V (fun a => R *ᵥ x a) = V x) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fderiv ℝ V) x₀).toLinearMap) +
      Module.finrank ℝ (LinearMap.range (rigidMode x₀)) ≤ 3 * N := by
  have hLe : LinearMap.range (rigidMode x₀) ≤
      LinearMap.ker (fderiv ℝ (fderiv ℝ V) x₀).toLinearMap := by
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.mem_ker]
    exact hessian_rigidMode_eq_zero V x₀ hDiff hHess hStationary hTrans hRot p.1 p.2
  have hMono := Submodule.finrank_mono hLe
  have hRN := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (fderiv ℝ V) x₀).toLinearMap
  rw [finrank_configuration] at hRN
  omega

theorem finrank_range_hessian_le_of_not_collinear {N : ℕ} (V : (Fin N → Fin 3 → ℝ) → ℝ)
    (x₀ : Fin N → Fin 3 → ℝ)
    (hDiff : Differentiable ℝ V)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) x₀)
    (hStationary : fderiv ℝ V x₀ = 0)
    (hTrans : ∀ (c : Fin 3 → ℝ) (x : Fin N → Fin 3 → ℝ), V (fun a => x a + c) = V x)
    (hRot : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Fin N → Fin 3 → ℝ,
      V (fun a => R *ᵥ x a) = V x)
    (hNonCollinear : ∃ a b d : Fin N, (x₀ b - x₀ a) ⨯₃ (x₀ d - x₀ a) ≠ 0) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fderiv ℝ V) x₀).toLinearMap) ≤ 3 * N - 6 := by
  have hSum := finrank_range_hessian_add_le V x₀ hDiff hHess hStationary hTrans hRot
  have hInj := rigidMode_injective_of_not_collinear x₀ hNonCollinear
  have hSix : Module.finrank ℝ (LinearMap.range (rigidMode x₀)) = 6 := by
    rw [LinearMap.finrank_range_of_inj hInj]
    simp [Module.finrank_prod, Module.finrank_fin_fun]
  omega

theorem finrank_range_hessian_le_of_ne {N : ℕ} (V : (Fin N → Fin 3 → ℝ) → ℝ)
    (x₀ : Fin N → Fin 3 → ℝ)
    (hDiff : Differentiable ℝ V)
    (hHess : DifferentiableAt ℝ (fderiv ℝ V) x₀)
    (hStationary : fderiv ℝ V x₀ = 0)
    (hTrans : ∀ (c : Fin 3 → ℝ) (x : Fin N → Fin 3 → ℝ), V (fun a => x a + c) = V x)
    (hRot : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x : Fin N → Fin 3 → ℝ,
      V (fun a => R *ᵥ x a) = V x)
    (hDistinct : ∃ a b : Fin N, x₀ a ≠ x₀ b) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fderiv ℝ V) x₀).toLinearMap) ≤ 3 * N - 5 := by
  obtain ⟨a, b, hab⟩ := hDistinct
  have hd : x₀ b - x₀ a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hSum := finrank_range_hessian_add_le V x₀ hDiff hHess hStationary hTrans hRot
  -- The functional `(c, ω) ↦ ω · (x₀ b - x₀ a)` is injective on the kernel of `rigidMode x₀`.
  let f : (Fin 3 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => p.2 ⬝ᵥ (x₀ b - x₀ a)
      map_add' := fun p q => by simp [add_dotProduct]; ring
      map_smul' := fun r p => by simp [smul_dotProduct]; ring }
  have hInj : Function.Injective (f.comp (LinearMap.ker (rigidMode x₀)).subtype) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨c, ω⟩, hp⟩ hf
    have hKer : rigidMode x₀ (c, ω) = 0 := LinearMap.mem_ker.mp hp
    have hDot : ω ⬝ᵥ (x₀ b - x₀ a) = 0 := hf
    have hω : ω = 0 := eq_zero_of_cross_eq_zero_of_dot_eq_zero ω (x₀ b - x₀ a) hd
      (cross_sub_eq_zero_of_rigidMode_eq_zero x₀ c ω hKer a b) hDot
    have ha := congrFun hKer a
    rw [rigidMode_apply, Pi.zero_apply, hω, map_zero, LinearMap.zero_apply, add_zero] at ha
    subst ha
    subst hω
    rfl
  have hKerLe : Module.finrank ℝ (LinearMap.ker (rigidMode x₀)) ≤ 1 := by
    have := LinearMap.finrank_le_finrank_of_injective hInj
    rwa [Module.finrank_self] at this
  have hRN := LinearMap.finrank_range_add_finrank_ker (rigidMode x₀)
  have hSix : Module.finrank ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) = 6 := by
    simp [Module.finrank_prod, Module.finrank_fin_fun]
  omega

end Coelestis.VibrationRotation
