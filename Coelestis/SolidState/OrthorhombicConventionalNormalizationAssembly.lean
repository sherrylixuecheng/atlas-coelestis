import Coelestis.SolidState.OrthorhombicCentering

/-!
# Three reflected axes normalize a discrete orthorhombic lattice (SS-11)

The pure axial subgroups have primitive positive periods because each is a
nonzero discrete subgroup of the real line. In the coordinates divided by
these periods the three coordinate reflections force a half-grid. The
orthorhombic centring theorem gives P, I, F and the three axis presentations
of C. Both the periods and the half-grid are derived here.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

private lemma discrete_axis_period (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (axis : ℝ →+ (ℝ × ℝ × ℝ)) (hContinuous : Continuous axis) (hInj : Function.Injective axis)
    (hNonzero : ∃ x : ℝ, axis x ∈ N ∧ x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, axis x ∈ N ↔ ∃ n : ℤ, x = a * n := by
  let H := N.comap axis
  let f : H → N := fun x => ⟨axis x, x.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact hContinuous.comp continuous_subtypeVal
  have hInject : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact hInj (congrArg (fun q : N => q.val) h)
  have hDisc : DiscreteTopology H := DiscreteTopology.of_continuous_injective hf hInject
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp
    (AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hDisc)
  have hg0 : g ≠ 0 := by
    intro hg0
    obtain ⟨x, hx, hxne⟩ := hNonzero
    have hxH : x ∈ H := hx
    rw [← hg, hg0] at hxH
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hxH
    exact hxne (by simpa only [zsmul_zero] using hk.symm)
  have hGen : AddSubgroup.zmultiples |g| = H := by
    rcases le_or_gt 0 g with hPos | hNeg
    · simpa only [abs_of_nonneg hPos] using hg
    · simpa only [abs_of_neg hNeg, AddSubgroup.zmultiples_neg] using hg
  refine ⟨|g|, abs_pos.mpr hg0, fun x => ?_⟩
  change x ∈ H ↔ ∃ n : ℤ, x = |g| * n
  rw [← hGen, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul']
  exact exists_congr fun n => eq_comm

private lemma orthorhombic_half_integer (t : ℝ) (n : ℤ) (ht : 2 * t = n) :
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

/-- Three independent axial reflections and nontrivial pure axial translations give an
axis-primitive conventional cell and the exact orthorhombic centring quotient. -/
theorem orthorhombic_reflection_conventional_cell (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hAxX : ∃ x : ℝ, (x, 0, 0) ∈ N ∧ x ≠ 0)
    (hAxY : ∃ y : ℝ, (0, y, 0) ∈ N ∧ y ≠ 0)
    (hAxZ : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hReflectX : ∀ x y z : ℝ, (x, y, z) ∈ N → (-x, y, z) ∈ N)
    (hReflectY : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, -y, z) ∈ N)
    (hReflectZ : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, y, -z) ∈ N) :
    ∃ (a b c : ℝ) (S : Set OrthoParity), 0 < a ∧ 0 < b ∧ 0 < c ∧
      (S = orthoP ∨ S = orthoI ∨ S = orthoF ∨ S = orthoC ∨
        orthoCycle '' S = orthoC ∨ orthoCycle '' (orthoCycle '' S) = orthoC) ∧
      ∀ x y z : ℝ, (a * x, b * y, c * z) ∈ N ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = i + orthoHalf u.1 ∧ y = j + orthoHalf u.2.1 ∧ z = k + orthoHalf u.2.2 := by
  let axisX : ℝ →+ (ℝ × ℝ × ℝ) :=
    { toFun := fun x => (x, 0, 0)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext (zero_add 0).symm (zero_add 0).symm) }
  let axisY : ℝ →+ (ℝ × ℝ × ℝ) :=
    { toFun := fun y => (0, y, 0)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext (zero_add 0).symm (Prod.ext rfl (zero_add 0).symm) }
  let axisZ : ℝ →+ (ℝ × ℝ × ℝ) :=
    { toFun := fun z => (0, 0, z)
      map_zero' := rfl
      map_add' := fun _ _ => Prod.ext (zero_add 0).symm (Prod.ext (zero_add 0).symm rfl) }
  have hContX : Continuous axisX := by change Continuous (fun x : ℝ => (x, (0 : ℝ), (0 : ℝ))); fun_prop
  have hContY : Continuous axisY := by change Continuous (fun y : ℝ => ((0 : ℝ), y, (0 : ℝ))); fun_prop
  have hContZ : Continuous axisZ := by change Continuous (fun z : ℝ => ((0 : ℝ), (0 : ℝ), z)); fun_prop
  obtain ⟨a, ha, hPerX⟩ := discrete_axis_period N axisX hContX (fun _ _ h => congrArg Prod.fst h) hAxX
  obtain ⟨b, hb, hPerY⟩ := discrete_axis_period N axisY hContY
    (fun _ _ h => congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h) hAxY
  obtain ⟨c, hc, hPerZ⟩ := discrete_axis_period N axisZ hContZ
    (fun _ _ h => congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h) hAxZ
  let scale : (ℝ × ℝ × ℝ) →+ (ℝ × ℝ × ℝ) :=
    { toFun := fun p => (a * p.1, b * p.2.1, c * p.2.2)
      map_zero' := Prod.ext (mul_zero a) (Prod.ext (mul_zero b) (mul_zero c))
      map_add' := fun p q => Prod.ext (mul_add a p.1 q.1)
        (Prod.ext (mul_add b p.2.1 q.2.1) (mul_add c p.2.2 q.2.2)) }
  let W := N.comap scale
  have hx (t : ℝ) : (t, 0, 0) ∈ W ↔ ∃ i : ℤ, t = i := by
    change (a * t, b * 0, c * 0) ∈ N ↔ _
    rw [mul_zero, mul_zero]
    change axisX (a * t) ∈ N ↔ _
    simp only [hPerX, mul_right_inj' ha.ne']
  have hy (t : ℝ) : (0, t, 0) ∈ W ↔ ∃ j : ℤ, t = j := by
    change (a * 0, b * t, c * 0) ∈ N ↔ _
    rw [mul_zero, mul_zero]
    change axisY (b * t) ∈ N ↔ _
    simp only [hPerY, mul_right_inj' hb.ne']
  have hz (t : ℝ) : (0, 0, t) ∈ W ↔ ∃ k : ℤ, t = k := by
    change (a * 0, b * 0, c * t) ∈ N ↔ _
    rw [mul_zero, mul_zero]
    change axisZ (c * t) ∈ N ↔ _
    simp only [hPerZ, mul_right_inj' hc.ne']
  have hPeriod (i j k : ℤ) : ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ W := by
    simpa only [Prod.mk_add_mk, zero_add, add_zero] using
      W.add_mem (W.add_mem ((hx _).mpr ⟨i, rfl⟩) ((hy _).mpr ⟨j, rfl⟩)) ((hz _).mpr ⟨k, rfl⟩)
  have hHalfNe : ¬ ∃ k : ℤ, (1 / 2 : ℝ) = k := by
    rintro ⟨k, hk⟩
    have he : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    have he' : (1 : ℤ) = 2 * k := by exact_mod_cast he
    omega
  have hS := orthorhombic_lattice_centering W hPeriod
    (fun h => hHalfNe ((hx _).mp h)) (fun h => hHalfNe ((hy _).mp h))
    (fun h => hHalfNe ((hz _).mp h))
  refine ⟨a, b, c, orthoCenters W, ha, hb, hc, hS, fun x y z => ?_⟩
  change (x, y, z) ∈ W ↔ _
  constructor
  · intro hp
    have hrx : (-x, y, z) ∈ W := by
      change (a * -x, b * y, c * z) ∈ N
      rw [mul_neg]
      exact hReflectX _ _ _ hp
    have hry : (x, -y, z) ∈ W := by
      change (a * x, b * -y, c * z) ∈ N
      rw [mul_neg]
      exact hReflectY _ _ _ hp
    have hrz : (x, y, -z) ∈ W := by
      change (a * x, b * y, c * -z) ∈ N
      rw [mul_neg]
      exact hReflectZ _ _ _ hp
    obtain ⟨⟨ix, hix⟩, ⟨iy, hiy⟩, ⟨iz, hiz⟩⟩ :=
      orthorhombic_half_grid W (fun _ => (hx _).mp) (fun _ => (hy _).mp) (fun _ => (hz _).mp)
        _ _ _ hp hrx hry hrz
    obtain ⟨i, u, hu⟩ := orthorhombic_half_integer x ix hix
    obtain ⟨j, v, hv⟩ := orthorhombic_half_integer y iy hiy
    obtain ⟨k, w, hw⟩ := orthorhombic_half_integer z iz hiz
    refine ⟨i, j, k, (u, v, w), ?_, hu, hv, hw⟩
    change orthoSite (u, v, w) ∈ W
    simpa only [Prod.mk_sub_mk, hu, hv, hw, add_sub_cancel_left, orthoSite] using
      W.sub_mem hp (hPeriod i j k)
  · rintro ⟨i, j, k, u, hSite, h1, h2, h3⟩
    rw [h1, h2, h3]
    exact W.add_mem (hPeriod i j k) hSite

end Coelestis.SolidState
