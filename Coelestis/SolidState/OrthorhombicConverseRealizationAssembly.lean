import Coelestis.SolidState.OrthorhombicArithmeticCenteringAssembly
import Coelestis.SolidState.SellingHolohedry

/-!
# Exact orthorhombic realizations of the four centring types (SS-11)

For axial periods 1, 3 and 9, the normalized half-grid is a discrete full-rank
integer module. The lengths of short lattice vectors force each isometry to
preserve the first axis and the first two axes as a plane. Orthogonality then
gives exactly the eight independent sign changes. The construction obtains
a primitive integer basis, so each of P, I, F and C is realized by a lattice
in the same rank-three basis setting as the conventional-cell exhaustion.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped BigOperators RealInnerProductSpace

namespace Coelestis.SolidState

local notation "V" => (Fin 3 → ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Parity" => (Fin 3 → Fin 2)
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

def orthoSeparatedPeriods : V := ![1, 3, 9]

/-- A normalized coordinate triple placed in the rectangular cell of axial periods
one, three, and nine. -/
noncomputable def orthoSeparatedPlacement (x : V) : E3 :=
  WithLp.toLp 2 (fun i => orthoSeparatedPeriods i * x i)

private lemma half_add (u v : Fin 2) :
    ∃ k : ℤ, orthoHalf u + orthoHalf v = k + orthoHalf (u + v) := by
  fin_cases u <;> fin_cases v
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨1, by norm_num [orthoHalf, show (1 : Fin 2) + 1 = 0 by decide]⟩

private lemma half_neg (u : Fin 2) : ∃ k : ℤ, -orthoHalf u = k + orthoHalf u := by
  fin_cases u
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨-1, by norm_num [orthoHalf]⟩

private lemma two_half (u : Fin 2) : ∃ k : ℤ, 2 * orthoHalf u = k := by
  fin_cases u
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨1, by norm_num [orthoHalf]⟩

private def gridModule (k : Fin 4) : Submodule ℤ V := AddSubgroup.toIntSubmodule
  { carrier := orthoNormalizedGrid (orthoStandardCenters k)
    zero_mem' := ⟨0, 0, (ortho_standard_centers_axis_primitive k).1, fun i => by simp [orthoHalf]⟩
    add_mem' := by
      rintro x y ⟨m, u, hu, hx⟩ ⟨n, v, hv, hy⟩
      choose d hd using fun i => half_add (u i) (v i)
      refine ⟨m + n + d, u + v, ortho_standard_center_add k u v hu hv, fun i => ?_⟩
      simp only [Pi.add_apply, Int.cast_add]
      rw [hx, hy]
      linarith [hd i]
    neg_mem' := by
      rintro x ⟨n, u, hu, hx⟩
      choose d hd using fun i => half_neg (u i)
      refine ⟨-n + d, u, hu, fun i => ?_⟩
      simp only [Pi.neg_apply, Pi.add_apply, Int.cast_add, Int.cast_neg]
      rw [hx]
      linarith [hd i] }

private lemma integer_in_grid (k : Fin 4) (n : Fin 3 → ℤ) :
    (fun i => (n i : ℝ)) ∈ gridModule k :=
  ⟨n, 0, (ortho_standard_centers_axis_primitive k).1, fun i => by simp [orthoHalf]⟩

private lemma grid_doubled_is_integer (k : Fin 4) (x : V) (hx : x ∈ gridModule k) :
    ∃ n : Fin 3 → ℤ, ∀ i, 2 * x i = n i := by
  obtain ⟨n, u, _, he⟩ := hx
  choose m hm using fun i => two_half (u i)
  refine ⟨2 • n + m, fun i => ?_⟩
  simp only [Pi.add_apply, two_smul, Int.cast_add]
  rw [he]
  linarith [hm i]

private lemma grid_discrete (k : Fin 4) : DiscreteTopology (gridModule k) := by
  let d : Module.Basis (Fin 3) ℝ V := Pi.basisFun ℝ (Fin 3)
  let F := Submodule.span ℤ (Set.range d)
  have hF (x : gridModule k) : (2 : ℝ) • (x : V) ∈ F := by
    obtain ⟨n, hn⟩ := grid_doubled_is_integer k x x.property
    apply (d.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    exact ⟨n i, by simpa [d, algebraMap_int_eq] using (hn i).symm⟩
  let f : gridModule k → F := fun x => ⟨(2 : ℝ) • (x : V), hF x⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · have hc : Continuous (fun x : gridModule k => (x : V)) := continuous_subtypeVal
    have hn : Continuous (fun _ : gridModule k => (2 : ℝ)) := continuous_const
    exact Continuous.subtype_mk (hn.smul hc) _
  · intro x y h
    apply Subtype.ext
    apply smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0)
    exact congrArg Subtype.val h

private lemma grid_full (k : Fin 4) [DiscreteTopology (gridModule k)] :
    IsZLattice ℝ (gridModule k) := by
  constructor
  apply eq_top_iff.mpr
  rw [← (Pi.basisFun ℝ (Fin 3)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply Submodule.subset_span
  have h := integer_in_grid k (Pi.single i (1 : ℤ))
  have he : Pi.basisFun ℝ (Fin 3) i = fun j => ((Pi.single i (1 : ℤ) : Fin 3 → ℤ) j : ℝ) := by
    funext j
    by_cases hj : j = i <;> simp [Pi.basisFun_apply, hj]
  rw [he]
  exact h

private lemma periods_nonzero (i : Fin 3) : orthoSeparatedPeriods i ≠ 0 := by
  fin_cases i <;> norm_num [orthoSeparatedPeriods]

private noncomputable def placementEquiv : V ≃ₗ[ℝ] E3 :=
  (show V ≃ₗ[ℝ] V from
    { toFun := fun x i => orthoSeparatedPeriods i * x i
      invFun := fun x i => (orthoSeparatedPeriods i)⁻¹ * x i
      left_inv := fun x => funext fun i => by
        change (orthoSeparatedPeriods i)⁻¹ * (orthoSeparatedPeriods i * x i) = x i
        rw [← mul_assoc, inv_mul_cancel₀ (periods_nonzero i), one_mul]
      right_inv := fun x => funext fun i => by
        change orthoSeparatedPeriods i * ((orthoSeparatedPeriods i)⁻¹ * x i) = x i
        rw [← mul_assoc, mul_inv_cancel₀ (periods_nonzero i), one_mul]
      map_add' := fun x y => funext fun i => by simp [mul_add]
      map_smul' := fun a x => funext fun i => by simp [mul_left_comm] }).trans
      (WithLp.linearEquiv 2 ℝ V).symm

private lemma separated_lattice_basis (k : Fin 4) :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      (Submodule.span ℤ (Set.range b) : Set E3) =
        orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k) := by
  let N := gridModule k
  let : DiscreteTopology N := grid_discrete k
  let : IsZLattice ℝ N := grid_full k
  let d := IsZLattice.basis N
  let b := d.ofZLatticeBasis ℝ N
  refine ⟨b.map placementEquiv, ?_⟩
  rw [Module.Basis.coe_map, Set.range_comp]
  change (Submodule.span ℤ
      ((placementEquiv.toLinearMap.restrictScalars ℤ) '' Set.range b) : Set E3) = _
  rw [← Submodule.map_span, d.ofZLatticeBasis_span ℝ]
  rfl

private lemma placement_apply (x : V) (i : Fin 3) :
    orthoSeparatedPlacement x i = orthoSeparatedPeriods i * x i := rfl

private noncomputable def separatedAxis (i : Fin 3) : E3 := orthoSeparatedPlacement (Pi.single i 1)

private lemma separatedAxis_eq (i : Fin 3) :
    separatedAxis i = orthoSeparatedPeriods i • cartesian i := by
  ext j
  simp only [separatedAxis, placement_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Pi.single_apply]
  split
  · subst j
    simp
  · simp

private lemma axis_grid (k : Fin 4) (i : Fin 3) :
    separatedAxis i ∈ orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k) := by
  refine ⟨Pi.single i 1, ?_, rfl⟩
  exact ⟨Pi.single i 1, 0, (ortho_standard_centers_axis_primitive k).1, fun j => by
    by_cases hij : j = i <;> simp [hij, orthoHalf]⟩

private lemma lower_coordinate_sq (k : Fin 4) {y : E3}
    (hy : y ∈ orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k))
    (i : Fin 3) (hne : y i ≠ 0) :
    (orthoSeparatedPeriods i / 2) ^ 2 ≤ (y i) ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [placement_apply] at hne ⊢
  obtain ⟨n, hn⟩ := grid_doubled_is_integer k x hx
  have hNZ : n i ≠ 0 := by
    intro h
    have hi := hn i
    rw [h, Int.cast_zero] at hi
    exact hne (by rw [show x i = 0 by linarith, mul_zero])
  have hd : (1 : ℝ) ≤ (n i : ℝ) ∨ (n i : ℝ) ≤ -1 := by
    rcases (show 1 ≤ n i ∨ n i ≤ -1 by omega) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have hxSq : (1 / 2 : ℝ) ^ 2 ≤ (x i) ^ 2 := by
    rcases hd with hp | hm
    · exact (sq_le_sq₀ (by norm_num) (by linarith [hn i])).mpr (by linarith [hn i])
    · rw [← neg_sq (x i)]
      exact (sq_le_sq₀ (by norm_num) (by linarith [hn i])).mpr (by linarith [hn i])
  rw [div_pow, mul_pow]
  convert mul_le_mul_of_nonneg_left hxSq (sq_nonneg (orthoSeparatedPeriods i)) using 1; ring

private lemma coordinate_le_norm (y : E3) (i : Fin 3) : (y i) ^ 2 ≤ ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h (j : Fin 3) : 0 ≤ (y j) ^ 2 := sq_nonneg _
  fin_cases i
  · change (y 0) ^ 2 ≤ _
    linarith [h 1, h 2]
  · change (y 1) ^ 2 ≤ _
    linarith [h 0, h 2]
  · change (y 2) ^ 2 ≤ _
    linarith [h 0, h 1]

private lemma orthorhombic_axes_fixed
    (k : Fin 4) (f : E3 →ₗᵢ[ℝ] E3)
    (hPreserves : ∀ x ∈ orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k),
      f x ∈ orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k)) :
    ∀ i j : Fin 3, j ≠ i → f (separatedAxis i) j = 0 := by
  let v : Fin 3 → E3 := fun i => f (separatedAxis i)
  have hMem (i : Fin 3) := hPreserves _ (axis_grid k i)
  have hNorm (i : Fin 3) : ‖v i‖ ^ 2 = (orthoSeparatedPeriods i) ^ 2 := by
    simp [v, separatedAxis_eq, norm_smul, Real.norm_eq_abs, sq_abs]
  have hCross (i j : Fin 3) (hij : i ≠ j) :
      v i 0 * v j 0 + v i 1 * v j 1 + v i 2 * v j 2 = 0 := by
    have hZero : ⟪separatedAxis i, separatedAxis j⟫ = 0 := by
      have hBasis : ⟪cartesian i, cartesian j⟫ = 0 :=
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.inner_eq_zero hij
      rw [separatedAxis_eq, separatedAxis_eq, real_inner_smul_left, real_inner_smul_right,
        hBasis, mul_zero, mul_zero]
    have h : ⟪v i, v j⟫ = 0 := (f.inner_map_map _ _).trans hZero
    simpa [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply', mul_comm, add_assoc] using h
  have hShort (i j : Fin 3) (hSmall : (orthoSeparatedPeriods i) ^ 2 <
      (orthoSeparatedPeriods j / 2) ^ 2) : v i j = 0 := by
    by_contra hNZ
    have h := (lower_coordinate_sq k (hMem i) j hNZ).trans (coordinate_le_norm (v i) j)
    rw [hNorm] at h
    exact (not_le_of_gt hSmall) h
  have h01 : v 0 1 = 0 := hShort 0 1 (by norm_num [orthoSeparatedPeriods])
  have h02 : v 0 2 = 0 := hShort 0 2 (by norm_num [orthoSeparatedPeriods])
  have h12 : v 1 2 = 0 := hShort 1 2 (by norm_num [orthoSeparatedPeriods])
  have h00 : v 0 0 ≠ 0 := by
    have h := hNorm 0
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h01, h02] at h
    norm_num [orthoSeparatedPeriods] at h
    intro hz
    rw [hz] at h
    norm_num at h
  have h10 : v 1 0 = 0 := by
    have h := hCross 0 1 (by decide)
    simpa [h01, h02, h00] using h
  have h20 : v 2 0 = 0 := by
    have h := hCross 0 2 (by decide)
    simpa [h01, h02, h00] using h
  have h11 : v 1 1 ≠ 0 := by
    have h := hNorm 1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h10, h12] at h
    norm_num [orthoSeparatedPeriods] at h
    intro hz
    rw [hz] at h
    norm_num at h
  have h21 : v 2 1 = 0 := by
    have h := hCross 1 2 (by decide)
    simpa [h10, h12, h11] using h
  intro i j hij
  change v i j = 0
  fin_cases i <;> fin_cases j <;> simp_all

private noncomputable def separatedSign (s : Fin 3 → Bool) : E3 →ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (orthoSign s x.ofLp)
  map_add' x y := by
    ext i
    cases hs : s i <;> simp [orthoSign, hs, add_comm]
  map_smul' a x := by
    ext i
    cases hs : s i <;> simp [orthoSign, hs]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change (orthoSign s x.ofLp i) ^ 2 = (x i) ^ 2
    cases hs : s i <;> simp [orthoSign, hs]

private lemma separatedSign_apply (s : Fin 3 → Bool) (x : E3) (i : Fin 3) :
    separatedSign s x i = if s i then -x i else x i := rfl

private lemma sign_grid (s : Fin 3 → Bool) (k : Fin 4) (y : E3)
    (hy : y ∈ orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k)) :
    separatedSign s y ∈ orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k) := by
  obtain ⟨x, ⟨n, u, hu, hx⟩, rfl⟩ := hy
  refine ⟨orthoSign s x, ?_, ?_⟩
  · choose d hd using fun i => half_neg (u i)
    refine ⟨fun i => if s i then -n i + d i else n i, u, hu, fun i => ?_⟩
    cases hs : s i <;> simp [orthoSign, hs, hx, hd, add_assoc, add_comm, add_left_comm]
  · ext i
    cases hs : s i <;> simp [separatedSign_apply, orthoSign, hs, placement_apply]

/-- Each of P, I, F and C occurs with exactly eight actual lattice isometries, in the
integral span of a real basis of Euclidean three-space. -/
theorem orthorhombic_standard_centerings_realized (k : Fin 4) :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      (Submodule.span ℤ (Set.range b) : Set E3) =
        orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8 ∧
      Set.range (fun f : LatticeIsometry (Submodule.span ℤ (Set.range b)) =>
        fun x : E3 => (f.val x).ofLp) =
        Set.range (fun s : Fin 3 → Bool => fun x : E3 => orthoSign s x.ofLp) := by
  classical
  obtain ⟨b, hb⟩ := separated_lattice_basis k
  refine ⟨b, hb, ?_⟩
  let L := Submodule.span ℤ (Set.range b)
  let G := orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters k)
  have hL : (L : Set E3) = G := hb
  have hMemL (x : E3) : x ∈ L ↔ x ∈ G :=
    Set.ext_iff.mp hL x
  have hCoord (i j : Fin 3) : cartesian i j = (Pi.single i (1 : ℝ) : V) j := by
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
  let g : (Fin 3 → Bool) → LatticeIsometry L := fun s =>
    ⟨separatedSign s, by
      intro x hx
      exact (hMemL _).mpr (sign_grid s k x ((hMemL _).mp hx)), by
      intro y hy
      refine ⟨separatedSign s y, ?_, ?_⟩
      · exact (hMemL _).mpr (sign_grid s k y ((hMemL _).mp hy))
      · ext i
        cases hs : s i <;> simp [separatedSign_apply, hs]⟩
  have hInj : Function.Injective g := by
    intro s t h
    funext i
    have he := congrArg (fun f : LatticeIsometry L => f.val (cartesian i) i) h
    change separatedSign s (cartesian i) i = separatedSign t (cartesian i) i at he
    have hOne : cartesian i i = 1 := by simp
    rw [separatedSign_apply, separatedSign_apply, hOne] at he
    cases hs : s i <;> cases ht : t i <;> norm_num [hs, ht] at he <;> rfl
  have hSurj : Function.Surjective g := by
    intro f
    have hf (x : E3) (hx : x ∈ G) : f.val x ∈ G := by
      exact (hMemL _).mp (f.property.1 x ((hMemL _).mpr hx))
    have hAxes := orthorhombic_axes_fixed k f.val hf
    have hDiag (i : Fin 3) : (f.val (cartesian i)) i = 1 ∨ (f.val (cartesian i)) i = -1 := by
      have hZeros (j : Fin 3) (hji : j ≠ i) : f.val (cartesian i) j = 0 := by
        have h := hAxes i j hji
        rw [separatedAxis_eq, map_smul, PiLp.smul_apply, smul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (periods_nonzero i)
      have hSq := congrArg (fun r : ℝ => r ^ 2) (f.val.norm_map (cartesian i))
      have hB : ‖cartesian i‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i
      rw [hB, EuclideanSpace.real_norm_sq_eq] at hSq
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [hZeros j hji, zero_pow (by decide)])
        (by simp)] at hSq
      exact sq_eq_one_iff.mp (by simpa using hSq)
    let s : Fin 3 → Bool := fun i => decide (f.val (cartesian i) i = -1)
    refine ⟨s, Subtype.ext ?_⟩
    apply LinearIsometry.toLinearMap_injective
    apply Module.Basis.ext cartesian
    intro i
    ext j
    change separatedSign s (cartesian i) j = f.val (cartesian i) j
    by_cases hji : j = i
    · subst j
      rw [separatedSign_apply, hCoord, Pi.single_eq_same]
      change (if decide (f.val (cartesian i) i = -1) then (-1 : ℝ) else 1) =
        f.val (cartesian i) i
      rcases hDiag i with h | h <;> rw [h] <;> norm_num
    · have h := hAxes i j hji
      rw [separatedAxis_eq, map_smul, PiLp.smul_apply, smul_eq_mul] at h
      rw [separatedSign_apply, hCoord, Pi.single_eq_of_ne hji,
        (mul_eq_zero.mp h).resolve_left (periods_nonzero i)]
      simp
  constructor
  · rw [← Nat.card_congr (Equiv.ofBijective g ⟨hInj, hSurj⟩), Nat.card_eq_fintype_card,
      Fintype.card_fun]
    decide
  · ext q
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨s, rfl⟩ := hSurj f
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨g s, rfl⟩

end Coelestis.SolidState
