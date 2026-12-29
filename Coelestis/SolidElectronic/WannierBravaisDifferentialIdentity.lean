import Coelestis.SolidElectronic.WannierL2BlochSpectralData
import Coelestis.SolidElectronic.WannierPhysicalBlochFourier
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# BS-15 · Bravais-coordinate differential expression

The reciprocal basis is (2π A^{-T}) for a direct basis (A).
Pullback of the Cartesian covariant Laplacian gives the same differential
expression along the inverse images of the Cartesian coordinate vectors.
On a Fourier plane wave these derivatives give the Bravais kinetic symbol.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eqs. (1)–(3),
doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory

-- Match the normalized measure in Mathlib's torus Fourier basis.
noncomputable local instance bravaisDifferentialMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance bravaisDifferentialProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Complex Matrix MeasureTheory UnitAddTorus
open scoped InnerProduct
open scoped Classical

/-- (B) is the reciprocal basis of (A) with (2π) angular normalization. -/
def WannierBravaisDualPair {d : ℕ}
    (A B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : Prop :=
  ∀ q x : Fin d → ℝ, (∑ j, (B q) j * (A x) j) =
    (2 * Real.pi) * ∑ j, q j * x j

/-- The polynomial differential expression of ((-i\nabla+k)^2\)
using the specified Cartesian directions or their pullbacks. -/
noncomputable def wannierBravaisKineticDifferential {d : ℕ}
    (e : Fin d → (Fin d → ℝ)) (k : Fin d → ℂ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ j, (-fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e j) -
    (2 * I * k j) * fderiv ℝ f x (e j) + (k j)^2 * f x)

/-- The normalized Fourier plane wave, written as a function of physical
lattice coordinates in the direct unit cell. -/
noncomputable def wannierBravaisPlaneWave {d : ℕ} (n : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (∑ j, (2 * (Real.pi : ℂ)) * (n j : ℂ) * I * (x j : ℂ))

/-- Every invertible direct basis has the corresponding reciprocal basis,
with no orthogonality premise. -/
theorem wannier_bravais_exists_dual_basis {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ), WannierBravaisDualPair A B := by
  let N := A.symm.toLinearEquiv.toLinearMap.toMatrix'
  let M : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (2 * Real.pi) • N.transpose.mulVecLin
  have hM (q x : Fin d → ℝ) : (M q) ⬝ᵥ (A x) = (2 * Real.pi) * (q ⬝ᵥ x) := by
    change (((2 * Real.pi) • (N.transpose *ᵥ q)) ⬝ᵥ A x) = _
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (N.transpose *ᵥ q),
      dotProduct_transpose_mulVec]
    rw [show N *ᵥ A x = x from by
      change A.symm.toLinearEquiv.toLinearMap.toMatrix' *ᵥ A x = x
      rw [LinearMap.toMatrix'_mulVec]
      exact A.symm_apply_apply x]
  have hInj : Function.Injective M := by
    intro q r h
    let v := q - r
    have h0 : M v = 0 := by rw [show v = q - r from rfl, map_sub, h, sub_self]
    have he := hM v v
    rw [h0, zero_dotProduct] at he
    have hsum : (∑ j, (v j)^2) = 0 := by
      have hz := (mul_eq_zero.mp he.symm).resolve_left Real.two_pi_pos.ne'
      simpa only [dotProduct, pow_two] using hz
    have hv : v = 0 := by
      funext j
      have hsq : (v j)^2 ≤ 0 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
      change v j = 0
      have habs : |v j| ≤ (0 : ℝ) := (sq_le_sq₀ (abs_nonneg _) le_rfl).mp
        (by simpa only [sq_abs, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hsq)
      exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    exact sub_eq_zero.mp hv
  let B := (LinearEquiv.ofInjectiveEndo M hInj).toContinuousLinearEquiv
  exact ⟨B, hM⟩

/-- Reciprocal momentum paired with a pulled-back Cartesian direction gives
the corresponding coordinate of (Bn). -/
theorem wannier_bravais_dual_direction {d : ℕ}
    (A B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (hAB : WannierBravaisDualPair A B)
    (n : Fin d → ℤ) (j : Fin d) :
    wannierBravaisReciprocal B n j = (2 * Real.pi) *
      ∑ i, (n i : ℝ) * A.symm (Pi.single j 1) i := by
  have he := hAB (fun i => (n i : ℝ)) (A.symm (Pi.single j 1))
  rw [A.apply_symm_apply, Finset.sum_eq_single j] at he
  · simpa [wannierBravaisReciprocal] using he
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

/-- Physical Bloch momentum (B(k/2π)) paired with the physical
position (Ax) gives the normalized angular phase (k\cdot x). -/
theorem wannier_bravais_angular_position_pairing {d : ℕ}
    (A B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (hAB : WannierBravaisDualPair A B)
    (k x : Fin d → ℝ) :
    (∑ j, B (fun i => k i / (2 * Real.pi)) j * A x j) = ∑ j, k j * x j := by
  rw [hAB, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [Real.two_pi_pos.ne'] <;> ring

/-- The Fourier plane wave is the unit-torus monomial on normalized
position coordinates. -/
theorem wannier_bravais_plane_wave_eq_torus {d : ℕ} (n : Fin d → ℤ) (x : Fin d → ℝ) :
    wannierBravaisPlaneWave n x =
      UnitAddTorus.mFourier n (fun j => (x j : UnitAddCircle)) := by
  rw [wannier_bloch_positive_character]
  unfold wannierBravaisPlaneWave
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast <;> ring

/-- The Cartesian covariant Laplacian pulls back to the inverse-basis
directions, at every real position and complex Bloch momentum. -/
theorem wannier_bravais_kinetic_pullback {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℂ)
    (f : (Fin d → ℝ) → ℂ) (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k (f ∘ A) x =
      wannierBravaisKineticDifferential (fun j => Pi.single j 1) k f (A x) := by
  have hFirst (j : Fin d) (x : Fin d → ℝ) :
      fderiv ℝ (f ∘ A) x (A.symm (Pi.single j 1)) = fderiv ℝ f (A x) (Pi.single j 1) := by
    have hfA := (hf.differentiable (by norm_num) (A x)).hasFDerivAt
    have he := (hfA.comp x (A.toContinuousLinearMap.hasFDerivAt)).fderiv
    change fderiv ℝ (f ∘ A) x = _ at he
    rw [he, ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ f (A x)) (A.apply_symm_apply _)
  have hSecond (j : Fin d) :
      fderiv ℝ (fun y => fderiv ℝ (f ∘ A) y (A.symm (Pi.single j 1))) x
        (A.symm (Pi.single j 1)) =
      fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) (A x) (Pi.single j 1) := by
    let g (y : Fin d → ℝ) := fderiv ℝ f y (Pi.single j 1)
    have hg : ContDiff ℝ 1 g :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    rw [show (fun y => fderiv ℝ (f ∘ A) y (A.symm (Pi.single j 1))) = g ∘ A from
      funext (hFirst j)]
    have he := (((hg.differentiable one_ne_zero (A x)).hasFDerivAt).comp x
      A.toContinuousLinearMap.hasFDerivAt).fderiv
    change fderiv ℝ (g ∘ A) x = _ at he
    rw [he, ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ g (A x)) (A.apply_symm_apply _)
  unfold wannierBravaisKineticDifferential
  apply Finset.sum_congr rfl
  intro j _
  rw [hFirst, hSecond] <;> rfl

/-- A scalar potential pulls back by composition with the direct basis,
while the kinetic term pulls back by the differential identity. -/
theorem wannier_bravais_schrodinger_pullback {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℂ)
    (V f : (Fin d → ℝ) → ℂ) (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k (f ∘ A) x +
      (V ∘ A) x * (f ∘ A) x =
    wannierBravaisKineticDifferential (fun j => Pi.single j 1) k f (A x) +
      V (A x) * f (A x) := by
  rw [wannier_bravais_kinetic_pullback A k f hf] <;> rfl

/-- The normalized smooth plane waves are exact eigenfunctions of the
pulled-back free differential expression, with the prescribed Fourier
symbol for arbitrary complex Bloch momentum. -/
theorem wannier_bravais_kinetic_plane_wave {d : ℕ}
    (A B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (hAB : WannierBravaisDualPair A B)
    (k : Fin d → ℂ) (n : Fin d → ℤ) (x : Fin d → ℝ) :
    wannierBravaisKineticDifferential (fun j => A.symm (Pi.single j 1)) k
      (wannierBravaisPlaneWave n) x =
      wannierBravaisSymbol B k n * wannierBravaisPlaneWave n x := by
  let L : (Fin d → ℝ) →L[ℝ] ℂ :=
    ∑ i, ((2 * (Real.pi : ℂ)) * (n i : ℂ) * I) •
      (Complex.ofRealCLM ∘L ContinuousLinearMap.proj i)
  have hL (y : Fin d → ℝ) : L y = ∑ i, (2 * (Real.pi : ℂ)) * (n i : ℂ) * I * (y i : ℂ) := by
    simp [L, ContinuousLinearMap.sum_apply, smul_eq_mul]
  let e (j : Fin d) := A.symm (Pi.single j 1)
  let R (j : Fin d) : ℂ := wannierBravaisReciprocal B n j
  have hSlope (j : Fin d) : L (e j) = I * R j := by
    have hDual := congrArg Complex.ofReal (wannier_bravais_dual_direction A B hAB n j)
    push_cast at hDual
    change L (e j) = I * (wannierBravaisReciprocal B n j : ℂ)
    rw [hL, hDual, Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [e]
    ring
  have hWave (y : Fin d → ℝ) : wannierBravaisPlaneWave n y = Complex.exp (L y) := by
    rw [hL]
    rfl
  have hDeriv (y : Fin d → ℝ) : HasFDerivAt (wannierBravaisPlaneWave n)
      (wannierBravaisPlaneWave n y • L) y := by
    rw [show wannierBravaisPlaneWave n = (fun q => Complex.exp (L q)) from funext hWave]
    exact (L.hasFDerivAt (x := y)).cexp
  have hFirst (j : Fin d) (y : Fin d → ℝ) :
      fderiv ℝ (wannierBravaisPlaneWave n) y (e j) =
        (I * R j) * wannierBravaisPlaneWave n y := by
    rw [(hDeriv y).fderiv, ContinuousLinearMap.smul_apply, hSlope, smul_eq_mul, mul_comm]
  have hSecond (j : Fin d) :
      fderiv ℝ (fun y => fderiv ℝ (wannierBravaisPlaneWave n) y (e j)) x (e j) =
        (I * R j) * ((I * R j) * wannierBravaisPlaneWave n x) := by
    rw [funext (hFirst j)]
    have he := ((hDeriv x).const_smul (I * R j)).fderiv
    change fderiv ℝ (fun y => (I * R j) * wannierBravaisPlaneWave n y) x = _ at he
    rw [he, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hSlope, smul_eq_mul,
      smul_eq_mul]
    ring
  change wannierBravaisKineticDifferential e k (wannierBravaisPlaneWave n) x = _
  unfold wannierBravaisKineticDifferential wannierBravaisSymbol
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [hSecond, hFirst]
  have hi : -I * I = 1 := by simp [← pow_two, Complex.I_sq]
  change _ = (R j + k j)^2 * wannierBravaisPlaneWave n x
  calc
    _ = ((-I * I) * ((R j)^2 + 2 * k j * R j) + (k j)^2) * wannierBravaisPlaneWave n x := by ring
    _ = _ := by rw [hi]; ring


/-- The realized (L²) Hamiltonian on one smooth Fourier mode agrees
with the differential kinetic energy and multiplication by the given
(L²) potential. This identifies the action on the Fourier polynomial
core by linearity. -/
theorem wannier_bravais_l2_graph_plane_wave {d : ℕ} (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (V : WannierL2BlochCell d)
    (z : Fin d → ℂ) (n : Fin d → ℤ) :
    let C := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
    let hC : 0 ≤ C := by positivity
    let u : WannierL2BlochDomain d := lp.single 2 n (wannierKineticWeight n : ℂ)
    (wannierL2BlochInclusion hd u =ᵐ[volume] fun t => mFourier n t) ∧
    (wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V z u =ᵐ[volume]
        fun t => (wannierBravaisSymbol B z n + V t) * mFourier n t) := by
  intro C hC u
  let b := mFourierBasis (d := Fin d)
  let J := wannierL2BlochInclusion hd
  let H := wannierL2BlochHamiltonian hd (wannierBravaisReciprocal B) C hC
    (wannier_bravais_reciprocal_upper B) V z
  let W := wannierL2PotentialMul V (wannierL2BlochSection hd u)
  have hw : 0 < wannierKineticWeight n := by unfold wannierKineticWeight; positivity
  have hJ : J u = b n := by
    apply b.repr.injective
    apply lp.ext
    funext j
    change wannierL2TorusFourier d (wannierL2BlochInclusion hd u) j = b.repr (b n) j
    rw [wannier_l2_bloch_inclusion_repr, b.repr_self]
    by_cases hj : j = n
    · subst j
      simp [u, lp.coeFn_single, Complex.ofReal_inv,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw.ne')]
    · simp [u, lp.coeFn_single, Pi.single_eq_of_ne hj]
  have hK : H u - W = wannierBravaisSymbol B z n • b n := by
    apply b.repr.injective
    apply lp.ext
    funext j
    have h := wannier_l2_bloch_kinetic_repr hd (wannierBravaisReciprocal B) C hC
      (wannier_bravais_reciprocal_upper B) V z u j
    change b.repr (H u - W) j =
      wannierBravaisSymbol B z j * b.repr (J u) j at h
    rw [hJ, b.repr_self] at h
    rw [h, map_smul, b.repr_self]
    by_cases hj : j = n
    · subst j
      simp [smul_eq_mul, lp.coeFn_smul, lp.coeFn_single]
    · simp [smul_eq_mul, lp.coeFn_smul, lp.coeFn_single, Pi.single_eq_of_ne hj]
  have hB : b n =ᵐ[volume] fun t => mFourier n t := by
    change mFourierBasis (d := Fin d) n =ᵐ[volume] _
    rw [coe_mFourierBasis]
    exact coeFn_mFourierLp 2 n
  refine ⟨hJ.symm ▸ hB, ?_⟩
  change H u =ᵐ[volume] _
  rw [sub_eq_iff_eq_add.mp hK]
  filter_upwards [Lp.coeFn_add (wannierBravaisSymbol B z n • b n) W,
    Lp.coeFn_smul (wannierBravaisSymbol B z n) (b n), hB,
    wannier_l2_bloch_potential_ae hd V u] with t h₁ h₂ h₃ h₄
  change W t = V t * J u t at h₄
  rw [hJ, h₃] at h₄
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, smul_eq_mul, add_mul]

end Coelestis.SolidElectronic
