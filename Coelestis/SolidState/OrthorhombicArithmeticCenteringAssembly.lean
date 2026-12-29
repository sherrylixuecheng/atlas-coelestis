import Coelestis.SolidState.OrthorhombicCentering

/-!
# Arithmetic invariance of orthorhombic centring (SS-11)

The full diagonal sign group singles out the three axial lines. A real linear
map of normalized integer lattices intertwining the full groups must therefore
permute the lines, and the primitive axial translations fix the absolute scale
on each line. The resulting signed permutation induces a permutation of the
half-grid centring offsets. This uses the lattice and its linear holohedry,
the two structures carried by an integral conjugacy in primitive bases.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.SolidState

local notation "V" => (Fin 3 → ℝ)
local notation "Parity" => (Fin 3 → Fin 2)

/-- Convert the three tuple coordinates of an orthorhombic residue to an indexed residue. -/
def orthoIndexedResidue (u : OrthoParity) : Parity :=
  ![u.1, u.2.1, u.2.2]

/-- Half-grid with the given centring offsets in units of the three pure axial periods. -/
def orthoNormalizedGrid (S : Set Parity) : Set V :=
  {x | ∃ (n : Fin 3 → ℤ) (u : Parity), u ∈ S ∧ ∀ i, x i = n i + orthoHalf (u i)}

/-- Independent sign changes of the three Cartesian coordinates. -/
def orthoSign (s : Fin 3 → Bool) (x : V) : V :=
  fun i => if s i then -x i else x i

/-- Arithmetic equivalence in normalized conventional coordinates preserves both the lattice
and the full diagonal sign group by conjugation. -/
def OrthoArithmeticEquiv (S T : Set Parity) : Prop :=
  ∃ e : V ≃ₗ[ℝ] V, e '' orthoNormalizedGrid S = orthoNormalizedGrid T ∧
    (fun f : V → V => e ∘ f ∘ e.symm) '' Set.range orthoSign = Set.range orthoSign

/-- Admissible centring contains the origin and has no pure axial half-shift. -/
def OrthoAxisPrimitive (S : Set Parity) : Prop :=
  0 ∈ S ∧ ∀ i : Fin 3, Pi.single i (1 : Fin 2) ∉ S

/-- The four orthorhombic centring representatives P, I, F and C in that order. -/
def orthoStandardCenters (k : Fin 4) : Set Parity :=
  orthoIndexedResidue '' (![orthoP, orthoI, orthoF, orthoC] k)

private def axis (i : Fin 3) (t : ℝ) : V := Pi.single i t

private lemma axis_same (i : Fin 3) (t : ℝ) : axis i t i = t := by simp [axis]

private lemma axis_other {i j : Fin 3} (h : j ≠ i) (t : ℝ) : axis i t j = 0 :=
  by simp [axis, Pi.single_eq_of_ne h]

private lemma orthoHalf_val (u : Fin 2) : orthoHalf u = (↑u.val : ℝ) / 2 := by
  fin_cases u <;> norm_num [orthoHalf]

private lemma half_unique (n m : ℤ) (u v : Fin 2)
    (h : (n : ℝ) + orthoHalf u = (m : ℝ) + orthoHalf v) : u = v := by
  apply Fin.ext
  simp only [orthoHalf_val] at h
  have he : 2 * (n : ℝ) + (↑u.val : ℝ) = 2 * (m : ℝ) + (↑v.val : ℝ) := by linarith
  have he' : 2 * n + (u.val : ℤ) = 2 * m + (v.val : ℤ) := by exact_mod_cast he
  have hu := u.isLt
  have hv := v.isLt
  omega

private lemma axis_grid_iff {S : Set Parity} (hS : OrthoAxisPrimitive S) (i : Fin 3) (t : ℝ) :
    axis i t ∈ orthoNormalizedGrid S ↔ ∃ n : ℤ, t = n := by
  constructor
  · rintro ⟨n, u, hu, he⟩
    have hNone (j : Fin 3) (hji : j ≠ i) : u j = 0 := by
      apply half_unique (n j) 0
      simpa [axis_other hji, orthoHalf] using (he j).symm
    have hi : u i = 0 := by
      by_contra hNZ
      have hOne : u i = 1 := by
        have hi := (u i).isLt
        have hNe : (u i).val ≠ 0 := fun hv => hNZ (Fin.ext hv)
        apply Fin.ext
        omega
      have hu' : u = Pi.single i 1 := by
        funext j
        by_cases hj : j = i
        · subst j
          simpa using hOne
        · simpa [Pi.single_eq_of_ne hj] using hNone j hj
      exact hS.2 i (hu' ▸ hu)
    refine ⟨n i, ?_⟩
    simpa [axis_same, hi, orthoHalf] using he i
  · rintro ⟨n, rfl⟩
    refine ⟨Pi.single i n, 0, hS.1, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp [axis, orthoHalf]
    · simp [axis_other hj, Pi.single_eq_of_ne hj, orthoHalf]

private lemma axis_smul (i : Fin 3) (t a : ℝ) :
    t • axis i a = axis i (t * a) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [axis_same]
  · simp [axis_other h]

private lemma sign_on_axis (s : Fin 3 → Bool) (i : Fin 3) :
    orthoSign s (axis i 1) = (if s i then (-1 : ℝ) else 1) • axis i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [orthoSign, axis_same]
  · simp [orthoSign, axis_other h]

private lemma axis_image (e : V ≃ₗ[ℝ] V)
    (hConj : (fun f : V → V => e ∘ f ∘ e.symm) '' Set.range orthoSign =
      Set.range orthoSign) (i : Fin 3) :
    ∃ j, e (axis i 1) j ≠ 0 ∧ e (axis i 1) = axis j (e (axis i 1) j) := by
  classical
  let y := e (axis i 1)
  have hy0 : y ≠ 0 := by
    intro h
    have h₀ := e.injective (h.trans e.map_zero.symm)
    have hi := congrFun h₀ i
    norm_num [axis_same] at hi
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy0 (funext h)
  let t : Fin 3 → Bool := fun k => decide (k = j)
  have ht : orthoSign t ∈ (fun f : V → V => e ∘ f ∘ e.symm) '' Set.range orthoSign := by
    rw [hConj]
    exact ⟨t, rfl⟩
  rcases ht with ⟨_, ⟨s, rfl⟩, he⟩
  have hFlip : orthoSign t y = (if s i then (-1 : ℝ) else 1) • y := by
    have h := congrFun he (e (axis i 1))
    simpa only [Function.comp_apply, e.symm_apply_apply, sign_on_axis, map_smul, y] using h.symm
  have hs : s i = true := by
    cases hi : s i
    · have h := congrFun hFlip j
      simp [orthoSign, t, hi] at h
      exact False.elim (hj (by linarith))
    · rfl
  refine ⟨j, hj, funext fun k => ?_⟩
  by_cases hkj : k = j
  · subst k
    exact (axis_same j (y j)).symm
  · rw [axis_other hkj]
    have h := congrFun hFlip k
    simp [orthoSign, t, hs, hkj] at h
    linarith

private lemma half_affine (n : ℤ) (u : Fin 2) {a : ℝ} (ha : a = 1 ∨ a = -1) :
    ∃ m : ℤ, a * ((n : ℝ) + orthoHalf u) = (m : ℝ) + orthoHalf u := by
  rcases ha with rfl | rfl
  · exact ⟨n, one_mul _⟩
  · refine ⟨-n - (u.val : ℤ), ?_⟩
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, orthoHalf_val]
    ring

/-- A lattice map intertwining the full sign groups induces a permutation of the centring
parities. In particular no axis presentation of C is identified with P, I or F. -/
theorem orthorhombic_arithmetic_centering_perm (S T : Set Parity)
    (hS : OrthoAxisPrimitive S) (hT : OrthoAxisPrimitive T)
    (h : OrthoArithmeticEquiv S T) :
    ∃ σ : Equiv.Perm (Fin 3), (fun u : Parity => u ∘ σ.symm) '' S = T := by
  classical
  obtain ⟨e, hGrid, hConj⟩ := h
  choose p hp₀ hp using axis_image e hConj
  let a : Fin 3 → ℝ := fun i => e (axis i 1) (p i)
  have hm (i : Fin 3) (x : ℝ) : e (axis i x) = axis (p i) (x * a i) := by
    calc
      e (axis i x) = e (x • axis i 1) := by rw [axis_smul, mul_one]
      _ = axis (p i) (x * a i) := by rw [map_smul, hp i, axis_smul]
  have hpInj : Function.Injective p := by
    intro i j he
    have hEq : e (axis i (a j)) = e (axis j (a i)) := by
      simp only [hm, he, mul_comm (a j) (a i)]
    by_contra hij
    have hz := congrFun (e.injective hEq) i
    rw [axis_same, axis_other hij] at hz
    exact hp₀ j hz
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective p ⟨hpInj, Finite.injective_iff_surjective.mp hpInj⟩
  have hInt (i : Fin 3) : a i = 1 ∨ a i = -1 := by
    have h1 : axis i 1 ∈ orthoNormalizedGrid S :=
      (axis_grid_iff hS i 1).mpr ⟨1, by norm_num⟩
    have hMapped : axis (p i) (a i) ∈ orthoNormalizedGrid T := by
      rw [← hGrid, ← hp i]
      exact ⟨axis i 1, h1, rfl⟩
    obtain ⟨n, hn⟩ := (axis_grid_iff hT _ _).mp hMapped
    have hInv : axis i (a i)⁻¹ ∈ orthoNormalizedGrid S := by
      have hTarget : axis (p i) 1 ∈ orthoNormalizedGrid T :=
        (axis_grid_iff hT _ _).mpr ⟨1, by norm_num⟩
      rw [← hGrid] at hTarget
      obtain ⟨x, hx, he⟩ := hTarget
      have hPre : e (axis i (a i)⁻¹) = axis (p i) 1 := by
        rw [hm, inv_mul_cancel₀ (hp₀ i)]
      exact (e.injective (he.trans hPre.symm)) ▸ hx
    obtain ⟨m, hm'⟩ := (axis_grid_iff hS _ _).mp hInv
    have he : (n : ℝ) * (m : ℝ) = 1 := by
      rw [← hn, ← hm', mul_inv_cancel₀ (hp₀ i)]
    have he' : n * m = 1 := by exact_mod_cast he
    have hAbs := Int.isUnit_eq_one_or (isUnit_iff_exists_inv.mpr ⟨m, he'⟩)
    rcases hAbs with hOne | hNeg
    · exact Or.inl (by rw [hn, hOne]; norm_num)
    · exact Or.inr (by rw [hn, hNeg]; norm_num)
  have hCoord (x : V) (i : Fin 3) : e x (p i) = x i * a i := by
    have he : (∑ k, axis k (x k)) = x := by
      ext l
      simp [axis, Finset.sum_apply, Pi.single_apply]
    calc
      _ = e (∑ k, axis k (x k)) (p i) := congrArg (fun y => e y (p i)) he.symm
      _ = ∑ k, axis (p k) (x k * a k) (p i) := by rw [map_sum, Finset.sum_apply]; simp only [hm]
      _ = _ := by
        rw [Finset.sum_eq_single i (fun j _ hji => axis_other (fun h => hji (hpInj h.symm)) _)
          (by simp), axis_same]
  have hParity (x : V) (n m : Fin 3 → ℤ) (u v : Parity)
      (hx : ∀ i, x i = n i + orthoHalf (u i))
      (hy : ∀ j, e x j = m j + orthoHalf (v j)) :
      u ∘ σ.symm = v := by
    funext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    change u (σ.symm (σ i)) = v (p i)
    rw [σ.symm_apply_apply]
    obtain ⟨r, hr⟩ := half_affine (n i) (u i) (hInt i)
    apply half_unique r (m (p i))
    rw [← hr, ← hy, hCoord, hx, mul_comm]
  refine ⟨σ, ?_⟩
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    let x : V := fun i => orthoHalf (u i)
    have hx (i : Fin 3) : x i = ((0 : Fin 3 → ℤ) i : ℝ) + orthoHalf (u i) := by simp [x]
    have hEx : e x ∈ orthoNormalizedGrid T := by
      rw [← hGrid]
      exact ⟨x, ⟨0, u, hu, hx⟩, rfl⟩
    obtain ⟨m, v, hv, hy⟩ := hEx
    change u ∘ σ.symm ∈ T
    rw [hParity x 0 m u v hx hy]
    exact hv
  · intro hv
    let y : V := fun j => orthoHalf (v j)
    have hy (j : Fin 3) : y j = ((0 : Fin 3 → ℤ) j : ℝ) + orthoHalf (v j) := by simp [y]
    have hyG : y ∈ orthoNormalizedGrid T := ⟨0, v, hv, hy⟩
    rw [← hGrid] at hyG
    obtain ⟨x, ⟨n, u, hu, hx⟩, he⟩ := hyG
    exact ⟨u, hu, hParity x n 0 u v hx (he.symm ▸ hy)⟩

private def permuteAxes (σ : Equiv.Perm (Fin 3)) : V ≃ₗ[ℝ] V where
  toFun x := x ∘ σ.symm
  invFun x := x ∘ σ
  left_inv x := funext fun i => congrArg x (σ.symm_apply_apply i)
  right_inv x := funext fun i => congrArg x (σ.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Permuting the conventional axes gives an arithmetic equivalence of the normalized
lattices. This includes all three axis presentations of base centring. -/
theorem orthorhombic_arithmetic_centering_of_perm (S T : Set Parity)
    (σ : Equiv.Perm (Fin 3)) (h : (fun u : Parity => u ∘ σ.symm) '' S = T) :
    OrthoArithmeticEquiv S T := by
  let e := permuteAxes σ
  have he (x : V) : e x = x ∘ σ.symm := rfl
  have hInv (x : V) : e.symm x = x ∘ σ := rfl
  refine ⟨e, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, ⟨n, u, hu, hx⟩, rfl⟩
      refine ⟨n ∘ σ.symm, u ∘ σ.symm, ?_, fun j => hx (σ.symm j)⟩
      rw [← h]
      exact ⟨u, hu, rfl⟩
    · rintro ⟨m, v, hv, hy⟩
      rw [← h] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      refine ⟨e.symm y, ⟨m ∘ σ, u, hu, fun i => ?_⟩, e.apply_symm_apply y⟩
      simpa [hInv, Function.comp_apply] using hy (σ i)
  · ext g
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨s ∘ σ.symm, funext fun x => funext fun i => ?_⟩
      simp [he, hInv, orthoSign, Function.comp_apply]
    · rintro ⟨t, rfl⟩
      refine ⟨orthoSign (t ∘ σ), ⟨t ∘ σ, rfl⟩, funext fun x => funext fun i => ?_⟩
      simp [he, hInv, orthoSign, Function.comp_apply]

private def orthoOffsetFinsets (k : Fin 4) : Finset Parity :=
  ![{0}, {0, ![1,1,1]}, {0, ![1,1,0], ![1,0,1], ![0,1,1]}, {0, ![1,1,0]}] k

private lemma orthoStandardCenters_eq (k : Fin 4) :
    orthoStandardCenters k = ↑(orthoOffsetFinsets k) := by
  have h0 : (![0, 0, 0] : Parity) = 0 := by
    funext i
    fin_cases i <;> rfl
  fin_cases k <;> simp [orthoStandardCenters, orthoOffsetFinsets, orthoP, orthoI, orthoF, orthoC,
    Set.image_insert_eq, Set.image_singleton, orthoIndexedResidue, h0]

/-- Each standard centring has zero offset and primitive pure axial periods. -/
theorem ortho_standard_centers_axis_primitive (k : Fin 4) :
    OrthoAxisPrimitive (orthoStandardCenters k) := by
  rw [orthoStandardCenters_eq]
  exact (by
    decide +kernel : ∀ j : Fin 4, (0 : Parity) ∈ orthoOffsetFinsets j ∧
      ∀ i : Fin 3, Pi.single i (1 : Fin 2) ∉ orthoOffsetFinsets j) k

/-- The standard half-grid offsets are closed under addition of residues. -/
theorem ortho_standard_center_add (k : Fin 4) (u v : Parity)
    (hu : u ∈ orthoStandardCenters k) (hv : v ∈ orthoStandardCenters k) :
    u + v ∈ orthoStandardCenters k := by
  rw [orthoStandardCenters_eq] at hu hv ⊢
  exact (by
    decide +kernel : ∀ (j : Fin 4) (x y : Parity), x ∈ orthoOffsetFinsets j →
      y ∈ orthoOffsetFinsets j → x + y ∈ orthoOffsetFinsets j) k u v hu hv

/-- The four standard orthorhombic centring patterns give distinct arithmetic classes of
lattice with full diagonal sign group, with C treated up to axis permutation. -/
theorem orthorhombic_standard_centerings_arithmetic_iff (i j : Fin 4) :
    OrthoArithmeticEquiv (orthoStandardCenters i) (orthoStandardCenters j) ↔ i = j := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := orthorhombic_arithmetic_centering_perm _ _
      (ortho_standard_centers_axis_primitive i) (ortho_standard_centers_axis_primitive j) h
    rw [orthoStandardCenters_eq, orthoStandardCenters_eq, ← Finset.coe_image, Finset.coe_inj] at hσ
    exact (by
      decide +kernel : ∀ (τ : Equiv.Perm (Fin 3)) (k l : Fin 4),
        Finset.image (fun u : Parity => u ∘ τ.symm) (orthoOffsetFinsets k) =
          orthoOffsetFinsets l → k = l) σ i j hσ
  · rintro rfl
    apply orthorhombic_arithmetic_centering_of_perm _ _ (Equiv.refl _)
    change (fun u : Parity => u) '' orthoStandardCenters i = orthoStandardCenters i
    exact Set.image_id _

end Coelestis.SolidState
