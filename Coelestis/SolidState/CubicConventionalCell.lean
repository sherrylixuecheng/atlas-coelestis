import Coelestis.SolidState.SymmetricCentering

/-!
# Conventional-cell exhaustion in a cubic frame (SS-11)

In orthonormal cubic coordinates, let a nontrivial discrete lattice subgroup be
invariant under the three axis reflections and cyclic permutation of the axes.
The first axial subgroup is nontrivial, since subtracting a reflected vector
doubles its first component. This subgroup of the real line is cyclic.
Cycling identifies the periods of the three axes. Subtracting the reflections
then places the lattice on the half-grid of the resulting conventional cube.
On this grid the centring sets are the primitive, body-centred and face-centred
sets of International Tables for Crystallography, Vol. A, §1.3.2.4.

The cubic coordinate frame is supplied. This result identifies every lattice
point in that frame by its conventional translation and centring coset.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open Topology

private lemma cubic_axis_period (L : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology L]
    (h : ∃ t : ℝ, t ≠ 0 ∧ (t, 0, 0) ∈ L) :
    ∃ a : ℝ, 0 < a ∧ (∀ t : ℝ, (t, 0, 0) ∈ L ↔ ∃ n : ℤ, t = a * n) := by
  let axis : ℝ →+ (ℝ × ℝ × ℝ) :=
    { toFun := fun t => (t, 0, 0)
      map_zero' := rfl
      map_add' := fun t u => Prod.ext rfl (Prod.ext (zero_add 0).symm (zero_add 0).symm) }
  let H := L.comap axis
  let f : H → L := fun t => ⟨axis t, t.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous (fun t : H => ((t : ℝ), (0, 0)))
    fun_prop
  have hInj : Function.Injective f := by
    intro t u htu
    apply Subtype.ext
    exact congrArg (fun q : L => q.val.1) htu
  have hDiscrete : DiscreteTopology H := DiscreteTopology.of_continuous_injective hf hInj
  obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp
    (AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hDiscrete)
  have hgn : g ≠ 0 := by
    intro hg0
    obtain ⟨t, htn, ht⟩ := h
    have htH : t ∈ H := ht
    rw [← hg, hg0] at htH
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp htH
    exact htn (by simpa only [zsmul_zero] using hn.symm)
  refine ⟨|g|, abs_pos.mpr hgn, fun t => ?_⟩
  have hGen : AddSubgroup.zmultiples |g| = H := by
    rcases le_or_gt 0 g with hgPos | hgNeg
    · simpa only [abs_of_nonneg hgPos] using hg
    · simpa only [abs_of_neg hgNeg, AddSubgroup.zmultiples_neg] using hg
  change t ∈ H ↔ ∃ n : ℤ, t = |g| * n
  rw [← hGen, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul']
  exact exists_congr fun n => eq_comm

private lemma cubic_half_integer (t : ℝ) (n : ℤ) (ht : 2 * t = n) :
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

private lemma cubic_centers_in_frame (N : AddSubgroup (ℝ × ℝ × ℝ))
    (hPeriod : ∀ i j k : ℤ, ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ N)
    (hNoX : (1 / 2, 0, 0) ∉ N) (hNoY : (0, 1 / 2, 0) ∉ N)
    (hNoZ : (0, 0, 1 / 2) ∉ N)
    (hCycle : ∀ x y z : ℝ, (x, y, z) ∈ N → (y, z, x) ∈ N) :
    orthoCenters N = orthoP ∨ orthoCenters N = orthoI ∨ orthoCenters N = orthoF := by
  have hClosed (u : OrthoParity) (hu : u ∈ orthoCenters N) :
      orthoCycle u ∈ orthoCenters N := hCycle _ _ _ hu
  have hStable : orthoCycle '' orthoCenters N = orthoCenters N := by
    apply Set.Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact hClosed u hu
    · intro u hu
      exact ⟨orthoCycle (orthoCycle u), hClosed _ (hClosed u hu), rfl⟩
  have hNotC : orthoCenters N ≠ orthoC := by
    intro hC
    have hMem : (1, 1, 0) ∈ orthoCenters N := by simp [hC, orthoC]
    have hBad := hClosed _ hMem
    rw [hC] at hBad
    simp [orthoCycle, orthoC] at hBad
  rcases orthorhombic_lattice_centering N hPeriod hNoX hNoY hNoZ with
    hP | hI | hF | hC | hC | hC
  · exact Or.inl hP
  · exact Or.inr (Or.inl hI)
  · exact Or.inr (Or.inr hF)
  · exact (hNotC hC).elim
  · rw [hStable] at hC
    exact (hNotC hC).elim
  · rw [hStable, hStable] at hC
    exact (hNotC hC).elim

/-- A nontrivial discrete subgroup in a cubic frame has a positive common
conventional period and exactly the points of a primitive, body-centred or
face-centred cubic cell repeated by conventional translations. -/
theorem cubic_conventional_cell (L : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology L]
    (hNontrivial : ∃ x y z : ℝ, (x, y, z) ∈ L ∧ x ≠ 0)
    (hReflectX : ∀ x y z : ℝ, (x, y, z) ∈ L → (-x, y, z) ∈ L)
    (hReflectY : ∀ x y z : ℝ, (x, y, z) ∈ L → (x, -y, z) ∈ L)
    (hReflectZ : ∀ x y z : ℝ, (x, y, z) ∈ L → (x, y, -z) ∈ L)
    (hCycle : ∀ x y z : ℝ, (x, y, z) ∈ L → (y, z, x) ∈ L) :
    ∃ (a : ℝ) (S : Set OrthoParity), 0 < a ∧
      (∀ t : ℝ, (t, 0, 0) ∈ L ↔ ∃ n : ℤ, t = a * n) ∧
      (S = orthoP ∨ S = orthoI ∨ S = orthoF) ∧
      (∀ x y z : ℝ, (x, y, z) ∈ L ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = a * (i + orthoHalf u.1) ∧
          y = a * (j + orthoHalf u.2.1) ∧
          z = a * (k + orthoHalf u.2.2)) := by
  obtain ⟨a, ha, hAxial⟩ := cubic_axis_period L (by
    obtain ⟨x, y, z, hp, hx⟩ := hNontrivial
    refine ⟨2 * x, mul_ne_zero two_ne_zero hx, ?_⟩
    have hDifference : (x, y, z) - (-x, y, z) = (2 * x, 0, 0) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change x - -x = 2 * x
        ring
      · exact sub_self y
      · exact sub_self z
    rw [← hDifference]
    exact L.sub_mem hp (hReflectX _ _ _ hp))
  let scale : (ℝ × ℝ × ℝ) →+ (ℝ × ℝ × ℝ) :=
    { toFun := fun p => (a * p.1, a * p.2.1, a * p.2.2)
      map_zero' := Prod.ext (mul_zero a) (Prod.ext (mul_zero a) (mul_zero a))
      map_add' := fun p q => Prod.ext (mul_add a p.1 q.1)
        (Prod.ext (mul_add a p.2.1 q.2.1) (mul_add a p.2.2 q.2.2)) }
  let N := L.comap scale
  have hAxX (t : ℝ) : (t, 0, 0) ∈ N ↔ ∃ n : ℤ, t = n := by
    change (a * t, a * 0, a * 0) ∈ L ↔ _
    simp only [mul_zero, hAxial, mul_right_inj' ha.ne']
  have hCycleN (x y z : ℝ) (h : (x, y, z) ∈ N) : (y, z, x) ∈ N :=
    hCycle _ _ _ h
  have hAxY (t : ℝ) : (0, t, 0) ∈ N ↔ ∃ n : ℤ, t = n := by
    exact ⟨fun h => (hAxX t).mp (hCycleN _ _ _ h),
      fun h => hCycleN _ _ _ (hCycleN _ _ _ ((hAxX t).mpr h))⟩
  have hAxZ (t : ℝ) : (0, 0, t) ∈ N ↔ ∃ n : ℤ, t = n := by
    exact ⟨fun h => (hAxY t).mp (hCycleN _ _ _ h),
      fun h => hCycleN _ _ _ ((hAxX t).mpr h)⟩
  have hPeriod (i j k : ℤ) : ((i : ℝ), (j : ℝ), (k : ℝ)) ∈ N := by
    have hi := (hAxX (i : ℝ)).mpr ⟨i, rfl⟩
    have hj := (hAxY (j : ℝ)).mpr ⟨j, rfl⟩
    have hk := (hAxZ (k : ℝ)).mpr ⟨k, rfl⟩
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using N.add_mem (N.add_mem hi hj) hk
  have hNoHalf : ¬ ∃ n : ℤ, (1 / 2 : ℝ) = n := by
    rintro ⟨n, hn⟩
    have hn' : (1 : ℝ) = (2 * n : ℤ) := by
      push_cast
      linarith
    have : (1 : ℤ) = 2 * n := by exact_mod_cast hn'
    omega
  have hClass := cubic_centers_in_frame N hPeriod
    (fun h => hNoHalf ((hAxX _).mp h))
    (fun h => hNoHalf ((hAxY _).mp h))
    (fun h => hNoHalf ((hAxZ _).mp h)) hCycleN
  have hNormalized (x y z : ℝ) : (x, y, z) ∈ N ↔
      ∃ (i j k : ℤ) (u : OrthoParity), u ∈ orthoCenters N ∧
        x = i + orthoHalf u.1 ∧ y = j + orthoHalf u.2.1 ∧
        z = k + orthoHalf u.2.2 := by
    constructor
    · intro hp
      have hrx : (-x, y, z) ∈ N := by
        change (a * -x, a * y, a * z) ∈ L
        rw [mul_neg]
        exact hReflectX _ _ _ hp
      have hry : (x, -y, z) ∈ N := by
        change (a * x, a * -y, a * z) ∈ L
        rw [mul_neg]
        exact hReflectY _ _ _ hp
      have hrz : (x, y, -z) ∈ N := by
        change (a * x, a * y, a * -z) ∈ L
        rw [mul_neg]
        exact hReflectZ _ _ _ hp
      obtain ⟨⟨ix, hix⟩, ⟨iy, hiy⟩, ⟨iz, hiz⟩⟩ :=
        orthorhombic_half_grid N (fun _ => (hAxX _).mp)
          (fun _ => (hAxY _).mp) (fun _ => (hAxZ _).mp) _ _ _ hp hrx hry hrz
      obtain ⟨i, u, hu⟩ := cubic_half_integer x ix hix
      obtain ⟨j, v, hv⟩ := cubic_half_integer y iy hiy
      obtain ⟨k, w, hw⟩ := cubic_half_integer z iz hiz
      refine ⟨i, j, k, (u, v, w), ?_, hu, hv, hw⟩
      have hSite := N.sub_mem hp (hPeriod i j k)
      change orthoSite (u, v, w) ∈ N
      simpa only [Prod.mk_sub_mk, hu, hv, hw, add_sub_cancel_left, orthoSite] using hSite
    · rintro ⟨i, j, k, u, hSite, hx, hy, hz⟩
      have hSite' : orthoSite u ∈ N := hSite
      rw [hx, hy, hz]
      exact N.add_mem (hPeriod i j k) hSite'
  refine ⟨a, orthoCenters N, ha, hAxial, hClass, fun x y z => ?_⟩
  have hx : a * (x / a) = x := mul_div_cancel₀ x ha.ne'
  have hy : a * (y / a) = y := mul_div_cancel₀ y ha.ne'
  have hz : a * (z / a) = z := mul_div_cancel₀ z ha.ne'
  have hScaled : (x, y, z) ∈ L ↔ (x / a, y / a, z / a) ∈ N := by
    change (x, y, z) ∈ L ↔ (a * (x / a), a * (y / a), a * (z / a)) ∈ L
    rw [hx, hy, hz]
  rw [hScaled, hNormalized]
  simp only [div_eq_iff ha.ne', mul_comm _ a]

end Coelestis.SolidState
