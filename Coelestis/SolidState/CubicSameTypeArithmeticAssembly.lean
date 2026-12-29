import Coelestis.SolidState.LatticeArithmeticFrameTransportAssembly
import Coelestis.SolidState.CubicCenteringClassificationAssembly
import Coelestis.SolidState.TetragonalCubicExampleRealizationAssembly

/-!
# Cubic same-type arithmetic equivalence (SS-11)

A similarity carrying a lattice onto a second lattice conjugates their full
linear isometry groups. In cubic conventional coordinates, the same centring
type gives identical doubled grids. The two orthonormal frames and their
positive scalar lengths therefore give a lattice similarity and hence an
actual arithmetic equivalence.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Triple" => (ℝ × ℝ × ℝ)
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

private lemma similarity_action_maps (L K : Submodule ℤ E3) (e : E3 ≃ₗ[ℝ] E3)
    (s : ℝ) (hScale : ∀ x y, ⟪e x, e y⟫ = s * ⟪x, y⟫)
    (hImage : e '' (L : Set E3) = (K : Set E3)) (f : LatticeIsometry L) :
    conjugatedLatticeAction e (f.val : E3 → E3) ∈ actualLatticeActions K := by
  let g := e.toLinearMap.comp (f.val.toLinearMap.comp e.symm.toLinearMap)
  have hg (x : E3) : g (e x) = e (f.val x) := by simp [g]
  have hIsom (x y : E3) : ⟪g x, g y⟫ = ⟪x, y⟫ := by
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    rw [hg, hg, hScale, hScale, f.val.inner_map_map]
  have hPres (x : E3) (hx : x ∈ K) : g x ∈ K := by
    change x ∈ (K : Set E3) at hx
    change g x ∈ (K : Set E3)
    rw [← hImage] at hx ⊢
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨f.val u, f.property.1 _ hu, (hg u).symm⟩
  have hOnto (y : E3) (hy : y ∈ K) : ∃ x ∈ K, g x = y := by
    change y ∈ (K : Set E3) at hy
    rw [← hImage] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨u, hu, he⟩ := f.property.2 v hv
    refine ⟨e u, ?_, by rw [hg, he]⟩
    change e u ∈ (K : Set E3)
    rw [← hImage]
    exact ⟨u, hu, rfl⟩
  exact ⟨⟨g.isometryOfInner hIsom, hPres, hOnto⟩, rfl⟩

/-- A real linear similarity of actual lattices yields arithmetic equivalence, including
conjugation of their full isometry groups. -/
theorem actual_lattice_arithmetic_equiv_similarity (L K : Submodule ℤ E3)
    (e : E3 ≃ₗ[ℝ] E3) (s : ℝ) (hs : 0 < s)
    (hScale : ∀ x y, ⟪e x, e y⟫ = s * ⟪x, y⟫)
    (hImage : e '' (L : Set E3) = (K : Set E3)) :
    ActualLatticeArithmeticEquiv L K := by
  refine ⟨e, hImage, ?_⟩
  have hInvScale (x y : E3) : ⟪e.symm x, e.symm y⟫ = s⁻¹ * ⟪x, y⟫ := by
    have h := hScale (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hInvImage : e.symm '' (K : Set E3) = (L : Set E3) := by
    rw [← hImage, Set.image_image]
    simp
  ext g
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact similarity_action_maps L K e s hScale hImage f
  · rintro ⟨f, rfl⟩
    have h := similarity_action_maps K L e.symm s⁻¹ hInvScale hInvImage f
    refine ⟨conjugatedLatticeAction e.symm (f.val : E3 → E3), h, ?_⟩
    funext x
    simp [conjugatedLatticeAction]

private lemma cartesian_eq_ofLp :
    (cartesian).equivFun = WithLp.linearEquiv 2 ℝ V3 := by
  rw [OrthonormalBasis.coe_toBasis_repr]
  apply LinearEquiv.ext
  intro x
  funext i
  rfl

private noncomputable def cubicPlacement (P : M3) (a : ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (ha : 0 < a) : V3 ≃ₗ[ℝ] E3 :=
  (LinearEquiv.smulOfNeZero ℝ V3 (a / 2) (by positivity)).trans
    (({ Pᵀ.mulVecLin with
        invFun := fun v => P *ᵥ v
        left_inv := fun v => by
          change P *ᵥ (Pᵀ *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP,
            Matrix.one_mulVec]
        right_inv := fun v => by
          change Pᵀ *ᵥ (P *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP,
            Matrix.one_mulVec] } : V3 ≃ₗ[ℝ] V3).trans (cartesian).equivFun.symm)

private lemma cubicPlacement_ofLp (P : M3) (a : ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (ha : 0 < a) (v : V3) :
    (cubicPlacement P a hP ha v).ofLp = Pᵀ *ᵥ ((a / 2) • v) := by
  change ((cartesian).equivFun.symm (Pᵀ *ᵥ ((a / 2) • v))).ofLp = _
  rw [cartesian_eq_ofLp]
  rfl

private lemma cubicPlacement_gram (P : M3) (a : ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (ha : 0 < a) (v w : V3) :
    ⟪cubicPlacement P a hP ha v, cubicPlacement P a hP ha w⟫ =
      (a / 2) ^ 2 * (w ⬝ᵥ v) := by
  have hDot (x y : E3) : ⟪x, y⟫ = y.ofLp ⬝ᵥ x.ofLp := by
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
  rw [hDot, cubicPlacement_ofLp, cubicPlacement_ofLp, ← Matrix.dotProduct_transpose_mulVec,
    Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP, Matrix.one_mulVec]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm v w]
  ring

private lemma cubicPlacement_image (L : Submodule ℤ E3) (S : Set OrthoParity)
    (P : M3) (a : ℝ) (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (ha : 0 < a)
    (h : ∀ x y z : ℝ, cubicFramePoint P ((a / 2) * x) ((a / 2) * y) ((a / 2) * z) ∈ L ↔
      (x, y, z) ∈ cubicDoubledGrid S) :
    cubicPlacement P a hP ha '' (cubicIndexedPoint '' cubicDoubledGrid S) = (L : Set E3) := by
  let F := cubicPlacement P a hP ha
  have hPlace (p : Triple) : F (cubicIndexedPoint p) =
      cubicFramePoint P ((a / 2) * p.1) ((a / 2) * p.2.1) ((a / 2) * p.2.2) := by
    change (cartesian).equivFun.symm (Pᵀ *ᵥ ((a / 2) • cubicIndexedPoint p)) =
      (cartesian).equivFun.symm (Pᵀ *ᵥ ![(a / 2) * p.1, (a / 2) * p.2.1, (a / 2) * p.2.2])
    have he : (a / 2) • cubicIndexedPoint p =
        ![(a / 2) * p.1, (a / 2) * p.2.1, (a / 2) * p.2.2] := by
      funext i
      fin_cases i <;> rfl
    rw [he]
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change F (cubicIndexedPoint p) ∈ L
    rw [hPlace]
    exact (h p.1 p.2.1 p.2.2).mpr hp
  · intro hx
    obtain ⟨v, rfl⟩ := F.surjective x
    let p : Triple := (v 0, v 1, v 2)
    have hv : cubicIndexedPoint p = v := by
      funext i
      fin_cases i <;> rfl
    refine ⟨cubicIndexedPoint p, ⟨p, ?_, rfl⟩, by rw [hv]⟩
    rw [← hv, hPlace] at hx
    exact (h p.1 p.2.1 p.2.2).mp hx

/-- A cubic conventional cell supplies a conformal coordinate frame whose exact
normalized lattice is its doubled centring grid. -/
theorem cubic_conventional_conformal_frame (L : Submodule ℤ E3) (S : Set OrthoParity)
    (h : CubicConventionalCentering L S) :
    ∃ (F : V3 ≃ₗ[ℝ] E3) (s : ℝ), 0 < s ∧
      F '' (cubicIndexedPoint '' cubicDoubledGrid S) = (L : Set E3) ∧
      ∀ x y : V3, ⟪F x, F y⟫ = s * (y ⬝ᵥ x) := by
  obtain ⟨_, P, a, hP, ha, hGrid⟩ := h
  exact ⟨cubicPlacement P a hP ha, (a / 2) ^ 2, by positivity,
    cubicPlacement_image L S P a hP ha hGrid, cubicPlacement_gram P a hP ha⟩

/-- Any two actual lattices with the same P, I, or F cubic conventional centring
are arithmetically equivalent, allowing different orientations and positive cell scales. -/
theorem cubic_same_centering_arithmetic_equiv (L K : Submodule ℤ E3) (S : Set OrthoParity)
    (hL : CubicConventionalCentering L S) (hK : CubicConventionalCentering K S) :
    ActualLatticeArithmeticEquiv L K := by
  obtain ⟨_, P, a, hP, ha, hGridL⟩ := hL
  obtain ⟨_, Q, b, hQ, hb, hGridK⟩ := hK
  let F := cubicPlacement P a hP ha
  let G := cubicPlacement Q b hQ hb
  let e := F.symm.trans G
  let R := cubicIndexedPoint '' cubicDoubledGrid S
  have hF : F '' R = (L : Set E3) := cubicPlacement_image L S P a hP ha hGridL
  have hG : G '' R = (K : Set E3) := cubicPlacement_image K S Q b hQ hb hGridK
  have hImage : e '' (L : Set E3) = (K : Set E3) := by
    rw [← hF, ← hG, Set.image_image]
    congr 1
    funext v
    simp [e]
  apply actual_lattice_arithmetic_equiv_similarity L K e ((b / 2) ^ 2 / (a / 2) ^ 2)
    (by positivity) ?_ hImage
  intro x y
  obtain ⟨v, rfl⟩ := F.surjective x
  obtain ⟨w, rfl⟩ := F.surjective y
  change ⟪G (F.symm (F v)), G (F.symm (F w))⟫ =
    (b / 2) ^ 2 / (a / 2) ^ 2 * ⟪F v, F w⟫
  rw [F.symm_apply_apply, F.symm_apply_apply]
  rw [show ⟪G v, G w⟫ = (b / 2) ^ 2 * (w ⬝ᵥ v) from cubicPlacement_gram Q b hQ hb v w,
    show ⟪F v, F w⟫ = (a / 2) ^ 2 * (w ⬝ᵥ v) from cubicPlacement_gram P a hP ha v w]
  field_simp [ha.ne']

end Coelestis.SolidState
