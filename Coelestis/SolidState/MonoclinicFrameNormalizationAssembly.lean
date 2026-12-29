import Coelestis.SolidState.MonoclinicCentering

/-!
# Oblique-plane normalization for a monoclinic lattice (SS-11)

The axial reflection of a full real-spanning three-dimensional lattice gives
both doubled pure components of each lattice point. The pure basal subgroup
is discrete and spans the whole real plane. Mathlib's `IsZLattice.basis`
therefore supplies a two-generator integral basis without a reduction
argument. Along the axis the pure subgroup is cyclic. In these coordinates,
the existing monoclinic half-grid theorem exhausts the primitive and the
three equivalent orientations of the base-centred cell.

Catalogue bibliography: `bravais1850systemes` and `hahn2006international`.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "V2" => (Fin 2 → ℝ)

/-- Place a conventional coordinate triple in a frame with an oblique basal pair and an
axial period `c` perpendicular to its plane. -/
noncomputable def monoclinicFramePoint (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let v := p.1 • e 0 + p.2.1 • e 1
  (v 0, v 1, c * p.2.2)

private def basalInclusion : V2 →ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun p := (p 0, p 1, 0)
  map_add' p q := Prod.ext rfl (Prod.ext rfl (zero_add 0).symm)
  map_smul' a p := Prod.ext rfl (Prod.ext rfl (mul_zero a).symm)

private def basalProjection : (ℝ × ℝ × ℝ) →ₗ[ℝ] V2 where
  toFun p := ![p.1, p.2.1]
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' a p := by funext i; fin_cases i <;> rfl

private lemma basal_left_inverse : Function.LeftInverse basalProjection basalInclusion := by
  intro p
  funext i
  fin_cases i <;> rfl

private lemma monoclinic_double_components (N : Submodule ℤ (ℝ × ℝ × ℝ))
    (hReflect : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, y, -z) ∈ N)
    (x y z : ℝ) (hp : (x, y, z) ∈ N) : (2*x, 2*y, 0) ∈ N ∧ (0, 0, 2*z) ∈ N := by
  have hr := hReflect x y z hp
  constructor
  · simpa only [Prod.mk_add_mk, add_neg_cancel, ← two_mul] using N.add_mem hp hr
  · have he : (x, y, z) - (x, y, -z) = (0, 0, 2*z) :=
      Prod.ext (sub_self x) (Prod.ext (sub_self y) (by change z - -z = 2*z; ring))
    exact he ▸ N.sub_mem hp hr

/-- Axial reflection in a full lattice forces the pure oblique plane to have an integral
basis of two vectors. The same two vectors form a basis of the real plane. -/
theorem monoclinic_pure_basal_basis (N : Submodule ℤ (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    [IsZLattice ℝ N] (hReflect : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, y, -z) ∈ N) :
    ∃ e : Module.Basis (Fin 2) ℝ V2, ∀ x y : ℝ,
      monoclinicFramePoint e 1 (x, y, 0) ∈ N ↔ ∃ i j : ℤ, x = i ∧ y = j := by
  let M := N.comap (basalInclusion.restrictScalars ℤ)
  haveI : DiscreteTopology M := DiscreteTopology.preimage_of_continuous_injective
    (N : Set (ℝ × ℝ × ℝ)) basalInclusion.continuous_of_finiteDimensional basal_left_inverse.injective
  have hNSpan : Submodule.span ℝ (N : Set (ℝ × ℝ × ℝ)) = ⊤ := IsZLattice.span_top
  have hSpan : Submodule.span ℝ (basalProjection '' (N : Set (ℝ × ℝ × ℝ))) = ⊤ := by
    rw [← Submodule.map_span, hNSpan, Submodule.map_top,
      LinearMap.range_eq_top.mpr basal_left_inverse.surjective]
  have hProj : basalProjection '' (N : Set (ℝ × ℝ × ℝ)) ⊆ Submodule.span ℝ (M : Set V2) := by
    rintro _ ⟨⟨x, y, z⟩, hp, rfl⟩
    have hTwo : (2 : ℝ) • basalProjection (x, y, z) ∈ M := by
      change basalInclusion ((2 : ℝ) • basalProjection (x, y, z)) ∈ N
      exact (monoclinic_double_components N hReflect x y z hp).1
    change basalProjection (x, y, z) ∈ Submodule.span ℝ (M : Set V2)
    have h := (Submodule.span ℝ (M : Set V2)).smul_mem (1/2 : ℝ) (Submodule.subset_span hTwo)
    simpa only [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] using h
  haveI : IsZLattice ℝ M := ⟨eq_top_iff.mpr (hSpan ▸ Submodule.span_le.mpr hProj)⟩
  let d := IsZLattice.basis M
  let e := d.ofZLatticeBasis ℝ M
  refine ⟨e, fun x y => ?_⟩
  have he : monoclinicFramePoint e 1 (x, y, 0) = basalInclusion (x • e 0 + y • e 1) := by
    simp [monoclinicFramePoint, basalInclusion]
  rw [he]
  change x • e 0 + y • e 1 ∈ M ↔ _
  rw [← d.ofZLatticeBasis_span ℝ]
  change x • e 0 + y • e 1 ∈ Submodule.span ℤ (Set.range e) ↔ _
  have h0 : e.repr (x • e 0 + y • e 1) 0 = x := by simp [Module.Basis.repr_self]
  have h1 : e.repr (x • e 0 + y • e 1) 1 = y := by simp [Module.Basis.repr_self]
  rw [e.mem_span_iff_repr_mem ℤ]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h 0
    obtain ⟨j, hj⟩ := h 1
    exact ⟨i, j, h0.symm.trans hi.symm, h1.symm.trans hj.symm⟩
  · rintro ⟨i, j, hi, hj⟩ k
    fin_cases k
    · exact ⟨i, hi.symm.trans h0.symm⟩
    · exact ⟨j, hj.symm.trans h1.symm⟩

private lemma monoclinic_pure_axial_period (N : Submodule ℤ (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    [IsZLattice ℝ N] (hReflect : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, y, -z) ∈ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, (0, 0, z) ∈ N ↔ ∃ k : ℤ, z = c * k := by
  have hWitness : ∃ p ∈ N, p.2.2 ≠ 0 := by
    by_contra! hZero
    let height := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hSpan : Submodule.span ℝ (N : Set (ℝ × ℝ × ℝ)) ≤ height.ker :=
      Submodule.span_le.mpr fun p hp => hZero p hp
    have hNSpan : Submodule.span ℝ (N : Set (ℝ × ℝ × ℝ)) = ⊤ := IsZLattice.span_top
    rw [hNSpan] at hSpan
    have hBad : ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ height.ker := hSpan Submodule.mem_top
    exact one_ne_zero (show (1 : ℝ) = 0 from hBad)
  obtain ⟨⟨x, y, z⟩, hp, hz⟩ := hWitness
  let axis : ℝ →+ (ℝ × ℝ × ℝ) :=
    { toFun := fun t => (0, 0, t)
      map_zero' := rfl
      map_add' := fun t u => Prod.ext (zero_add 0).symm (Prod.ext (zero_add 0).symm rfl) }
  let H := N.toAddSubgroup.comap axis
  let f : H → N := fun t => ⟨axis t, t.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous (fun t : H => ((0 : ℝ), (0 : ℝ), (t : ℝ)))
    fun_prop
  have hInj : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    exact congrArg (fun q : N => q.val.2.2) he
  have hDiscrete : DiscreteTopology H := DiscreteTopology.of_continuous_injective hf hInj
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp
    (AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hDiscrete)
  have hg0 : g ≠ 0 := by
    intro he
    have hTwo : 2 * z ∈ H := (monoclinic_double_components N hReflect x y z hp).2
    rw [← hg, he] at hTwo
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hTwo
    have hTwoZero : 2 * z = 0 := by simpa only [zsmul_zero] using hk.symm
    exact mul_ne_zero two_ne_zero hz hTwoZero
  have hGen : AddSubgroup.zmultiples |g| = H := by
    rcases le_or_gt 0 g with hPos | hNeg
    · simpa only [abs_of_nonneg hPos] using hg
    · simpa only [abs_of_neg hNeg, AddSubgroup.zmultiples_neg] using hg
  refine ⟨|g|, abs_pos.mpr hg0, fun t => ?_⟩
  change t ∈ H ↔ ∃ k : ℤ, t = |g| * k
  rw [← hGen, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul']
  exact exists_congr fun k => eq_comm

private lemma monoclinic_half_integer (t : ℝ) (n : ℤ) (ht : 2 * t = n) :
    ∃ (m : ℤ) (i : Fin 2), t = (m : ℝ) + orthoHalf i := by
  have hParity : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hParity with hEven | hOdd
  · refine ⟨n / 2, 0, ?_⟩
    have hn : n = 2 * (n / 2) := by omega
    have hn' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by exact_mod_cast hn
    norm_num [orthoHalf]
    linarith
  · refine ⟨n / 2, 1, ?_⟩
    have hn : n = 2 * (n / 2) + 1 := by omega
    have hn' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hn
    norm_num [orthoHalf]
    linarith

private lemma monoclinic_half_carry (i j : Fin 2) :
    ∃ k : ℤ, orthoHalf i + orthoHalf j - orthoHalf (i + j) = k := by
  fin_cases i <;> fin_cases j
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨0, by norm_num [orthoHalf]⟩
  · exact ⟨1, by norm_num [orthoHalf, show (1 : Fin 2) + 1 = 0 by decide]⟩

private lemma monoclinic_normal_half_grid (W : AddSubgroup (ℝ × ℝ × ℝ))
    (hBasal : ∀ x y : ℝ, (x, y, 0) ∈ W ↔ ∃ i j : ℤ, x = i ∧ y = j)
    (hAxial : ∀ z : ℝ, (0, 0, z) ∈ W ↔ ∃ k : ℤ, z = k)
    (hReflect : ∀ x y z : ℝ, (x, y, z) ∈ W → (x, y, -z) ∈ W) :
    (orthoCenters W = orthoP ∨ orthoCenters W = {0, (1, 0, 1)} ∨
      orthoCenters W = {0, (0, 1, 1)} ∨ orthoCenters W = {0, (1, 1, 1)}) ∧
      ∀ x y z : ℝ, (x, y, z) ∈ W ↔ ∃ (i j k : ℤ) (r : OrthoParity),
        r ∈ orthoCenters W ∧ x = i + orthoHalf r.1 ∧
        y = j + orthoHalf r.2.1 ∧ z = k + orthoHalf r.2.2 := by
  have hPeriod (i j k : ℤ) : ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ W := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      W.add_mem ((hBasal _ _).mpr ⟨i, j, rfl, rfl⟩) ((hAxial _).mpr ⟨k, rfl⟩)
  have hNoHalf : ¬ ∃ k : ℤ, (1 / 2 : ℝ) = k := by
    rintro ⟨k, hk⟩
    have he : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    have he' : (1 : ℤ) = 2 * k := by exact_mod_cast he
    omega
  have hAdd (r : OrthoParity) (hr : r ∈ orthoCenters W) (s : OrthoParity)
      (hs : s ∈ orthoCenters W) : r + s ∈ orthoCenters W := by
    obtain ⟨i, hi⟩ := monoclinic_half_carry r.1 s.1
    obtain ⟨j, hj⟩ := monoclinic_half_carry r.2.1 s.2.1
    obtain ⟨k, hk⟩ := monoclinic_half_carry r.2.2 s.2.2
    have hPeriod' := hPeriod i j k
    have he : orthoSite r + orthoSite s - orthoSite (r + s) = ((i : ℝ), (j : ℝ), (k : ℝ)) :=
      Prod.ext hi (Prod.ext hj hk)
    rw [← he] at hPeriod'
    change orthoSite (r + s) ∈ W
    simpa only [sub_sub_cancel] using W.sub_mem (W.add_mem hr hs) hPeriod'
  have hPlane (r : OrthoParity) (hr : r ∈ orthoCenters W) (hz : r.2.2 = 0) : r = 0 := by
    rcases r with ⟨i, j, k⟩
    change k = 0 at hz
    subst k
    have hR : (orthoHalf i, orthoHalf j, 0) ∈ W := by
      simpa [orthoCenters, orthoSite, orthoHalf] using hr
    obtain ⟨m, n, hi, hj⟩ := (hBasal _ _).mp hR
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hNoHalf ⟨n, by simpa [orthoHalf] using hj⟩).elim
    · exact (hNoHalf ⟨m, by simpa [orthoHalf] using hi⟩).elim
    · exact (hNoHalf ⟨m, by simpa [orthoHalf] using hi⟩).elim
  have hAxis : (0, 0, 1) ∉ orthoCenters W := by
    intro h
    apply hNoHalf
    apply (hAxial _).mp
    simpa [orthoCenters, orthoSite, orthoHalf] using h
  have hZero : (0 : OrthoParity) ∈ orthoCenters W := by
    change orthoSite 0 ∈ W
    have he : orthoSite (0 : OrthoParity) = 0 := by
      apply Prod.ext
      · change orthoHalf 0 = 0; simp [orthoHalf]
      · apply Prod.ext <;> change orthoHalf 0 = 0 <;> simp [orthoHalf]
    rw [he]
    exact W.zero_mem
  refine ⟨monoclinic_half_grid_centering (orthoCenters W) hZero hAdd hPlane hAxis,
    fun x y z => ⟨?_, ?_⟩⟩
  · intro hp
    have hr := hReflect x y z hp
    have hb : (2 * x, 2 * y, 0) ∈ W := by
      simpa only [Prod.mk_add_mk, add_neg_cancel, ← two_mul] using W.add_mem hp hr
    have ha : (0, 0, 2 * z) ∈ W := by
      have he : (x, y, z) - (x, y, -z) = (0, 0, 2*z) :=
        Prod.ext (sub_self x) (Prod.ext (sub_self y) (by change z - -z = 2*z; ring))
      exact he ▸ W.sub_mem hp hr
    obtain ⟨m, n, hm, hn⟩ := (hBasal _ _).mp hb
    obtain ⟨l, hl⟩ := (hAxial _).mp ha
    obtain ⟨i, r, hx⟩ := monoclinic_half_integer x m hm
    obtain ⟨j, s, hy⟩ := monoclinic_half_integer y n hn
    obtain ⟨k, t, hz⟩ := monoclinic_half_integer z l hl
    refine ⟨i, j, k, (r, s, t), ?_, hx, hy, hz⟩
    change orthoSite (r, s, t) ∈ W
    simpa only [Prod.mk_sub_mk, hx, hy, hz, add_sub_cancel_left, orthoSite] using
      W.sub_mem hp (hPeriod i j k)
  · rintro ⟨i, j, k, r, hr, hx, hy, hz⟩
    rw [hx, hy, hz]
    exact W.add_mem (hPeriod i j k) hr

/-- A full discrete lattice closed under axial reflection admits a conventional oblique-plane
cell, with primitive or one of the three equivalent base-centred half-offset orientations. -/
theorem monoclinic_reflection_conventional_cell (N : Submodule ℤ (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    [IsZLattice ℝ N] (hReflect : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, y, -z) ∈ N) :
    ∃ (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (S : Set OrthoParity), 0 < c ∧
      (S = orthoP ∨ S = {0, (1, 0, 1)} ∨ S = {0, (0, 1, 1)} ∨ S = {0, (1, 1, 1)}) ∧
      ∀ x y z : ℝ, monoclinicFramePoint e c (x, y, z) ∈ N ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = i + orthoHalf u.1 ∧ y = j + orthoHalf u.2.1 ∧ z = k + orthoHalf u.2.2 := by
  obtain ⟨e, hBasal⟩ := monoclinic_pure_basal_basis N hReflect
  obtain ⟨c, hc, hAxis⟩ := monoclinic_pure_axial_period N hReflect
  let scale : (ℝ × ℝ × ℝ) →+ (ℝ × ℝ × ℝ) :=
    { toFun := monoclinicFramePoint e c
      map_zero' := by
        apply Prod.ext
        · simp [monoclinicFramePoint]
        · apply Prod.ext <;> simp [monoclinicFramePoint]
      map_add' := fun p q => by
        apply Prod.ext
        · simp [monoclinicFramePoint, add_smul, add_assoc, add_left_comm, add_comm]
        · apply Prod.ext
          · simp [monoclinicFramePoint, add_smul, add_assoc, add_left_comm, add_comm]
          · simp [monoclinicFramePoint, mul_add] }
  let W := N.toAddSubgroup.comap scale
  have hWBasal (x y : ℝ) : (x, y, 0) ∈ W ↔ ∃ i j : ℤ, x = i ∧ y = j := by
    change monoclinicFramePoint e c (x, y, 0) ∈ N ↔ _
    simpa [monoclinicFramePoint] using hBasal x y
  have hWAxis (z : ℝ) : (0, 0, z) ∈ W ↔ ∃ k : ℤ, z = k := by
    change monoclinicFramePoint e c (0, 0, z) ∈ N ↔ _
    simp only [monoclinicFramePoint, zero_smul, add_zero, Pi.zero_apply]
    rw [hAxis]
    simp only [mul_right_inj' hc.ne']
  have hWReflect (x y z : ℝ) (h : (x, y, z) ∈ W) : (x, y, -z) ∈ W := by
    change monoclinicFramePoint e c (x, y, z) ∈ N at h
    change monoclinicFramePoint e c (x, y, -z) ∈ N
    simpa only [monoclinicFramePoint, mul_neg] using hReflect _ _ _ h
  obtain ⟨hS, hPoints⟩ := monoclinic_normal_half_grid W hWBasal hWAxis hWReflect
  exact ⟨e, c, orthoCenters W, hc, hS, hPoints⟩

end Coelestis.SolidState
