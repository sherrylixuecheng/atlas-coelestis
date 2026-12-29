import Coelestis.SolidState.OrthorhombicArithmeticCenteringAssembly
import Coelestis.SolidState.CrystallographicPointGroups

/-!
# Axial arithmetic distinction of primitive and centred cells (SS-11)

The complete monoclinic group singles out the axial reflection by its trace.
The complete tetragonal group singles out the axial half-turn as the common
square of its order-four elements. Hence any real linear lattice map
intertwining the entire groups preserves the pure axial projection, even
when the two conventional cells have different basal metrics.

Every pure axial component of a primitive-grid point belongs to that grid.
For a base-centred monoclinic or body-centred tetragonal grid, the nonzero
offset projects to an axial half-period outside the grid. This distinguishes
the primitive and centred arithmetic types in normalized conventional
coordinates independently of the basal coordinate presentation.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "V3" => (Fin 3 → ℝ)
local notation "Parity" => (Fin 3 → Fin 2)

/-- Pure axial projection in normalized monoclinic or tetragonal coordinates. -/
def axialGridProjection (x : V3) : V3 :=
  Pi.single 2 (x 2)

/-- The primitive offset set, or one mixed half-period with nonzero axial and basal
components. This includes all monoclinic C presentations and tetragonal I. -/
def AxialCenteringOffsets (S : Set Parity) : Prop :=
  S = {0} ∨ ∃ u : Parity, S = {0, u} ∧ u 2 = 1 ∧ u ≠ (Pi.single 2 (1 : Fin 2) : Parity)

private def axialReflection : Z3 := !![1,0,0; 0,1,0; 0,0,-1]
private def basalQuarterTurn : Z3 := !![0,-1,0; 1,0,0; 0,0,1]

private lemma nonhex_table_mem (k : Fin 32) (hk : cpgIsHex k = false) (Q : M3) :
    Q ∈ cpgRealSet k ↔ ∃ R ∈ cpgElems k, cpgCast R = Q := by
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  simp [cpgEmbed, hk, cpgBasis]

private lemma matrix_conj_injective (A : M3) (hA : IsUnit A.det) :
    Function.Injective (fun R : M3 => A * R * A⁻¹) := by
  intro R S h
  have hUndo (U : M3) : A⁻¹ * (A * U * A⁻¹) * A = U := by
    calc
      _ = (A⁻¹ * A) * U * (A⁻¹ * A) := by noncomm_ring
      _ = U := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul, Matrix.mul_one]
  exact (hUndo R).symm.trans ((congrArg (fun U => A⁻¹ * U * A) h).trans (hUndo S))

private lemma matrix_conj_trace (A R : M3) (hA : IsUnit A.det) :
    Matrix.trace (A * R * A⁻¹) = Matrix.trace R := by
  rw [Matrix.trace_mul_comm (A * R), ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

private lemma matrix_conj_square (A R : M3) (hA : IsUnit A.det) :
    (A * R * A⁻¹) * (A * R * A⁻¹) = A * (R * R) * A⁻¹ := by
  calc
    _ = A * R * (A⁻¹ * A) * R * A⁻¹ := by noncomm_ring
    _ = _ := by rw [Matrix.nonsing_inv_mul A hA, Matrix.mul_one, Matrix.mul_assoc A R R]

private lemma monoclinic_reflection_conj (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet 4 = cpgRealSet 4) :
    A * cpgCast axialReflection * A⁻¹ = cpgCast axialReflection := by
  let R := cpgCast axialReflection
  have hk : cpgIsHex 4 = false := by decide +kernel
  have hR : R ∈ cpgRealSet 4 :=
    (nonhex_table_mem _ hk _).mpr ⟨axialReflection, by decide +kernel, rfl⟩
  have hQ : A * R * A⁻¹ ∈ cpgRealSet 4 := by
    rw [← hConj]
    exact ⟨R, hR, rfl⟩
  obtain ⟨W, hW, hCast⟩ := (nonhex_table_mem _ hk _).mp hQ
  have hTrace : Matrix.trace (cpgCast W) = 1 := by
    rw [hCast, matrix_conj_trace _ _ hA]
    norm_num [R, cpgCast, axialReflection, Matrix.trace, Fin.sum_univ_three]
  have hInt : Matrix.trace W = 1 := by
    have he : ((Matrix.trace W : ℤ) : ℝ) = Matrix.trace (cpgCast W) := by
      simp [Matrix.trace, cpgCast]
    rw [← he] at hTrace
    exact_mod_cast hTrace
  have hUnique : (cpgElems 4).all (fun U =>
      decide (Matrix.trace U = 1 → U = axialReflection)) = true := by decide +kernel
  have hWR := (of_decide_eq_true (List.all_eq_true.mp hUnique W hW)) hInt
  simpa [hWR] using hCast.symm

private lemma tetragonal_reflection_conj (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet 14 = cpgRealSet 14) :
    A * cpgCast axialReflection * A⁻¹ = cpgCast axialReflection := by
  let R := cpgCast basalQuarterTurn
  have hk : cpgIsHex 14 = false := by decide +kernel
  have hR : R ∈ cpgRealSet 14 :=
    (nonhex_table_mem _ hk _).mpr ⟨basalQuarterTurn, by decide +kernel, rfl⟩
  have hQ : A * R * A⁻¹ ∈ cpgRealSet 14 := by
    rw [← hConj]
    exact ⟨R, hR, rfl⟩
  obtain ⟨W, hW, hCast⟩ := (nonhex_table_mem _ hk _).mp hQ
  have hRSquared : R * R = -(cpgCast axialReflection) := by
    change cpgCast basalQuarterTurn * cpgCast basalQuarterTurn = -(cpgCast axialReflection)
    rw [← map_mul, ← map_neg]
    congr 1
    decide +kernel
  have hNotOne : W * W ≠ 1 := by
    intro hWSquared
    have hEq : (A * R * A⁻¹) * (A * R * A⁻¹) = 1 := by rw [← hCast, ← map_mul, hWSquared, map_one]
    rw [matrix_conj_square _ _ hA] at hEq
    have hOne : A * (1 : M3) * A⁻¹ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv A hA]
    have hE := matrix_conj_injective A hA (hEq.trans hOne.symm)
    rw [hRSquared] at hE
    have h₀ := congrArg (fun U : M3 => U 0 0) hE
    norm_num [axialReflection, cpgCast, Matrix.one_apply] at h₀
  have hSquares : (cpgElems 14).all (fun U =>
      decide (U * U ≠ 1 → U * U = -axialReflection)) = true := by decide +kernel
  have hWSquared := (of_decide_eq_true (List.all_eq_true.mp hSquares W hW)) hNotOne
  have hEq : (A * R * A⁻¹) * (A * R * A⁻¹) = -(cpgCast axialReflection) := by
    rw [← hCast, ← map_mul, hWSquared, map_neg]
  rw [matrix_conj_square _ _ hA, hRSquared, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hEq
  exact hEq

private lemma axialProjection_eq (x : V3) :
    axialGridProjection x = (1 / 2 : ℝ) • (x - cpgCast axialReflection *ᵥ x) := by
  funext i
  fin_cases i <;>
    norm_num [axialGridProjection, Pi.single_apply, axialReflection, cpgCast,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- A conjugacy of the full monoclinic or tetragonal point groups intertwines their
distinguished pure axial projections. -/
theorem axial_grid_projection_conj (k : Fin 32) (hk : k = 4 ∨ k = 14)
    (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet k = cpgRealSet k)
    (x : V3) :
    axialGridProjection (A *ᵥ x) = A *ᵥ axialGridProjection x := by
  let R := cpgCast axialReflection
  have hFixed : A * R * A⁻¹ = R := by
    rcases hk with rfl | rfl
    · exact monoclinic_reflection_conj A hA hConj
    · exact tetragonal_reflection_conj A hA hConj
  have hComm : A * R = R * A := by
    calc
      A * R = (A * R * A⁻¹) * A := by
        rw [Matrix.mul_assoc (A * R), Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
      _ = R * A := by rw [hFixed]
  rw [axialProjection_eq, axialProjection_eq]
  change (1 / 2 : ℝ) • (A *ᵥ x - R *ᵥ (A *ᵥ x)) =
    A *ᵥ ((1 / 2 : ℝ) • (x - R *ᵥ x))
  rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hComm]

private lemma half_residue_unique (n : ℤ) (u v : Fin 2)
    (h : orthoHalf u = (n : ℝ) + orthoHalf v) : u = v := by
  have hHalf (r : Fin 2) : orthoHalf r = (r.val : ℝ) / 2 := by
    fin_cases r <;> norm_num [orthoHalf]
  rw [hHalf, hHalf] at h
  have he : (u.val : ℝ) = 2 * (n : ℝ) + (v.val : ℝ) := by linarith
  have he' : (u.val : ℤ) = 2 * n + (v.val : ℤ) := by exact_mod_cast he
  have hu := u.isLt
  have hv := v.isLt
  exact Fin.ext (by omega)

private lemma axial_split_iff (S : Set Parity) (hS : AxialCenteringOffsets S) :
    (∀ x ∈ orthoNormalizedGrid S, axialGridProjection x ∈ orthoNormalizedGrid S) ↔ S = {0} := by
  rcases hS with rfl | ⟨u, rfl, hAx, hBasal⟩
  · refine ⟨fun _ => rfl, fun _ x hx => ?_⟩
    obtain ⟨n, p, hp, he⟩ := hx
    obtain rfl : p = 0 := Set.mem_singleton_iff.mp hp
    refine ⟨Pi.single 2 (n 2), 0, by simp, fun i => ?_⟩
    by_cases hi : i = 2
    · subst i
      simpa [axialGridProjection] using he 2
    · simp [axialGridProjection, Pi.single_eq_of_ne hi, orthoHalf]
  · have hNe : ({0, u} : Set Parity) ≠ {0} := by
      intro he
      have hu : u ∈ ({0, u} : Set Parity) := by simp
      rw [he, Set.mem_singleton_iff] at hu
      rw [hu] at hAx
      exact (by decide : (0 : Fin 2) ≠ 1) hAx
    constructor
    · intro h
      exfalso
      let x : V3 := fun i => orthoHalf (u i)
      have hx : x ∈ orthoNormalizedGrid ({0, u} : Set Parity) :=
        ⟨0, u, by simp, fun i => by simp [x]⟩
      obtain ⟨n, v, hv, he⟩ := h x hx
      have hResidue : (Pi.single 2 (1 : Fin 2) : Parity) = v := by
        funext i
        apply half_residue_unique (n i)
        by_cases hi : i = 2
        · subst i
          simpa [axialGridProjection, x, hAx] using he 2
        · simpa [axialGridProjection, Pi.single_eq_of_ne hi, orthoHalf] using he i
      rw [← hResidue, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with hz | hu
      · have hh := congrFun hz 2
        simp at hh
      · exact hBasal hu.symm
    · exact fun h => False.elim (hNe h)

/-- Under arithmetic conjugacy of the full monoclinic or tetragonal point groups,
a normalized conventional cell is primitive precisely when its image is primitive.
This also covers the different oblique-plane presentations of base centring. -/
theorem axial_arithmetic_centering_primitive_iff (k : Fin 32) (hk : k = 4 ∨ k = 14)
    (S T : Set Parity) (hS : AxialCenteringOffsets S) (hT : AxialCenteringOffsets T)
    (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet k = cpgRealSet k)
    (hGrid : (fun x : V3 => A *ᵥ x) '' orthoNormalizedGrid S = orthoNormalizedGrid T) :
    S = {0} ↔ T = {0} := by
  rw [← axial_split_iff S hS, ← axial_split_iff T hT]
  have hProj := axial_grid_projection_conj k hk A hA hConj
  constructor
  · intro h y hy
    rw [← hGrid] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨axialGridProjection x, h x hx, (hProj x).symm⟩
  · intro h x hx
    have hx' : A *ᵥ x ∈ orthoNormalizedGrid T := by rw [← hGrid]; exact ⟨x, hx, rfl⟩
    have hh := h _ hx'
    rw [hProj, ← hGrid] at hh
    obtain ⟨w, hw, he⟩ := hh
    have he' : w = axialGridProjection x := by
      have := congrArg (fun y => A⁻¹ *ᵥ y) he
      simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec] using this
    exact he' ▸ hw

end Coelestis.SolidState
