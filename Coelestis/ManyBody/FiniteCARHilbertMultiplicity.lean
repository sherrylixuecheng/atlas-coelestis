import Coelestis.ManyBody.FiniteCARMajoranaUniversal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# MB-02 · Multiplicity decomposition for finite-mode CAR on Hilbert space

For any complex Hilbert space carrying a finite family of Majorana generators,
assume the generators are bounded and self-adjoint, square to the identity,
and anticommute at distinct labels. There is a closed multiplicity space and
a unitary to the finite Hilbert sum of its copies indexed by occupation bits.
The generators act by the canonical Jordan–Wigner matrices on these indices.

The representation of the full matrix algebra sends the diagonal matrix
units to orthogonal projections summing to the identity. Off-diagonal matrix
units identify their ranges isometrically with a single projection range.

Catalogue id MB-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic

/-- A finite-mode CAR family acts by Jordan–Wigner matrices with Hilbert multiplicity. -/
theorem finite_car_hilbert_multiplicity {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : MajoranaIndex n → (H →L[ℂ] H)) (hStar : ∀ a, star (c a) = c a)
    (hSquare : ∀ a, c a * c a = 1)
    (hAnti : ∀ a b, a ≠ b → c a * c b = -(c b * c a)) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧
      ∃ U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : FockIndex n => K),
        ∀ a x i, U (c a x) i = ∑ j, majorana a i j • U x j := by
  classical
  obtain ⟨φ, hφ, _⟩ := finite_car_existsUnique_starAlgHom c hStar hSquare hAnti
  let p : FockIndex n := fun _ => 0
  let E : FockIndex n → FockIndex n → Matrix (FockIndex n) (FockIndex n) ℂ :=
    fun i j => Matrix.single i j 1
  let T : FockIndex n → FockIndex n → (H →L[ℂ] H) := fun i j => φ (E i j)
  have hProd (i j k : FockIndex n) : T i j * T j k = T i k := by
    simp [T, E, ← map_mul]
  have hProdZero (i j k l : FockIndex n) (h : j ≠ k) : T i j * T k l = 0 := by
    change φ (E i j) * φ (E k l) = 0
    rw [← map_mul]
    have hZero : E i j * E k l = 0 := by
      ext u v
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hjt : j = t
      · subst t
        simp [E, Matrix.single, h, Ne.symm h]
      · simp [E, Matrix.single, hjt]
    rw [hZero, map_zero]
  have hStarT (i j : FockIndex n) : star (T i j) = T j i := by
    change star (φ (E i j)) = φ (E j i)
    rw [← map_star]
    congr 1
    change (E i j).conjTranspose = E j i
    ext a b
    simp [E, Matrix.single, and_comm]
  have hSum : ∑ i, T i i = 1 := by
    simp [T, E, ← map_sum, Matrix.sum_single_one]
  have hOut (x : H) : ∑ i, T i i x = x := by
    have h := DFunLike.congr_fun hSum x
    simpa using h
  let K : Submodule ℂ H := (T p p - 1).ker
  have hK (x : H) : x ∈ K ↔ T p p x = x := by
    change T p p x - x = 0 ↔ T p p x = x
    exact sub_eq_zero
  have hComponent (x : H) (i : FockIndex n) : T p i x ∈ K := by
    rw [hK, ← mul_apply_eq_comp, hProd]
  let toCoordinates : H →ₗ[ℂ] (FockIndex n → K) :=
    { toFun := fun x i => ⟨T p i x, hComponent x i⟩
      map_add' := fun x y => funext fun i => Subtype.ext (map_add (T p i) x y)
      map_smul' := fun z x => funext fun i => Subtype.ext (map_smul (T p i) z x) }
  let fromCoordinates : (FockIndex n → K) → H := fun y => ∑ i, T i p (y i)
  have hLeft : Function.LeftInverse fromCoordinates toCoordinates := by
    intro x
    change ∑ i, T i p (T p i x) = x
    simp_rw [← mul_apply_eq_comp, hProd]
    exact hOut x
  have hRight : Function.RightInverse fromCoordinates toCoordinates := by
    intro y
    funext i
    apply Subtype.ext
    change T p i (∑ j, T j p (y j)) = (y i : H)
    rw [map_sum, Finset.sum_eq_single i]
    · rw [← mul_apply_eq_comp, hProd]
      exact (hK (y i)).1 (y i).property
    · intro j _ hji
      rw [← mul_apply_eq_comp, hProdZero _ _ _ _ hji.symm]
      rfl
    · simp
  let coordinateEquiv : H ≃ₗ[ℂ] (FockIndex n → K) :=
    { toLinearMap := toCoordinates, invFun := fromCoordinates,
      left_inv := hLeft, right_inv := hRight }
  let Ulinear : H ≃ₗ[ℂ] PiLp 2 (fun _ : FockIndex n => K) :=
    coordinateEquiv.trans (WithLp.linearEquiv 2 ℂ _).symm
  have hNorm (x : H) : ‖Ulinear x‖ = ‖x‖ := by
    have hInner :
        inner ℂ (Ulinear x) (Ulinear x) = inner ℂ x x := by
      rw [PiLp.inner_apply]
      change (∑ i, inner ℂ (T p i x) (T p i x)) = inner ℂ x x
      calc
        _ = ∑ i, inner ℂ x (T i i x) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, hStarT,
            ← mul_apply_eq_comp, hProd]
        _ = _ := by rw [← inner_sum, hOut]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (Ulinear x), norm_eq_sqrt_re_inner (𝕜 := ℂ) x, hInner]
  let U : H ≃ₗᵢ[ℂ] PiLp 2 (fun _ : FockIndex n => K) :=
    { toLinearEquiv := Ulinear, norm_map' := hNorm }
  have hRow (i : FockIndex n) (M : Matrix (FockIndex n) (FockIndex n) ℂ) :
      E p i * M = ∑ j, M i j • E p j := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    by_cases hu : u = p
    · subst u
      change (Matrix.single p i (1 : ℂ) * M) p v = _
      rw [Matrix.single_mul_apply_same, one_mul, Finset.sum_eq_single v]
      · simp [E]
      · intro j _ hj
        simp [E, Matrix.single, hj]
      · simp
    · simp [Matrix.mul_apply, E, Matrix.single, Ne.symm hu]
  refine ⟨K, ContinuousLinearMap.isClosed_ker _, U, ?_⟩
  intro a x i
  apply Subtype.ext
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  change T p i (c a x) = ∑ j, majorana a i j • T p j x
  rw [← hφ, ← mul_apply_eq_comp]
  change (φ (E p i) * φ (majorana a)) x = _
  rw [← map_mul, hRow, map_sum]
  simp [T]

end Coelestis.ManyBody
