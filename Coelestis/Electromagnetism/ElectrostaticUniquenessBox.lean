import Coelestis.Electromagnetism.ElectrostaticUniqueness
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Order.Fin.Tuple

/-!
# EL-18 · Green's first identity and electrostatic uniqueness on a box

Theory: uniqueness of the electrostatic boundary-value problem. Two C² potentials with the
same Laplacian in a domain and the same Dirichlet data (or the same normal derivatives) on its
boundary agree (or differ by a constant). The classical proof uses Green's first identity
`∫_Ω (|∇w|² + w Δw) = ∮_{∂Ω} w ∂_n w`, which EL-18.1–EL-18.2 take as the hypothesis `hGreen`.

Setting and assumptions: three-space in coordinates `Fin 3 → ℝ`; the domain is the box with
`a i < b i`. `u, v` are C² on all of three-space, with equal coordinate Laplacians
`Σᵢ ∂ᵢ∂ᵢ` in the open box. Dirichlet: `u = v` on every face. Neumann: `∂ᵢu = ∂ᵢv` on the two
faces normal to `eᵢ`, so the outward normal derivatives agree.

Version: here Green's first identity is proved on the box from Mathlib's divergence theorem
(`integral_divergence_of_hasFDerivAt_off_countable'`) applied to the field `w ∂ᵢw`; the face
terms carry the outward normals `±eᵢ` and the face Lebesgue measure. No `hGreen` or
energy-integrability hypothesis remains.

Proof sketch: the divergence of `w ∇w` is `|∇w|² + w Δw`. The boundary pairing vanishes under
either boundary condition; the source term vanishes because `Δw = 0` on the closed box by
continuity. Then `∫ |∇w|² = 0`, so `∇w = 0` on the open box, `w` is constant there and, by
continuity, on the closed box.

Not covered: general domains (Mathlib has no divergence theorem for smooth boundaries), the
link of `Σᵢ ∂ᵢ∂ᵢ` to the Euclidean-space Laplacian of EL-18.1, unbounded domains, and the image
problems of EL-18.3–EL-18.4.

Catalogue id: EL-18 (proposed EL-18.5–EL-18.7). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace Coelestis.Electromagnetism

/-- Partial derivative along the `i`-th coordinate of `Fin 3 → ℝ`. -/
def boxPartial (w : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ w x (Pi.single i 1)

/-- Coordinate Laplacian `Σᵢ ∂ᵢ∂ᵢ w`. -/
def boxLaplacian (w : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, boxPartial (boxPartial w i) i x

/-- Boundary term of Green's first identity on the box `[a, b]`: for each `i`, the integral of
`w ∂ᵢw` over the face `xᵢ = bᵢ` (outward normal `eᵢ`) minus that over `xᵢ = aᵢ` (outward
normal `-eᵢ`), with Lebesgue measure on the face. -/
def boxBoundaryPairing (a b : Fin 3 → ℝ) (w : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        w (Fin.insertNth (α := fun _ => ℝ) i (b i) y) *
          boxPartial w i (Fin.insertNth (α := fun _ => ℝ) i (b i) y)) -
      ∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        w (Fin.insertNth (α := fun _ => ℝ) i (a i) y) *
          boxPartial w i (Fin.insertNth (α := fun _ => ℝ) i (a i) y))

private theorem boxPartial_contDiff {w : (Fin 3 → ℝ) → ℝ} (hw : ContDiff ℝ 2 w) (i : Fin 3) :
    ContDiff ℝ 1 (boxPartial w i) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  show ContDiff ℝ 1 (fun x => fderiv ℝ w x (Pi.single i 1))
  exact hD.clm_apply contDiff_const

private theorem boxPartial_boxPartial_continuous {w : (Fin 3 → ℝ) → ℝ} (hw : ContDiff ℝ 2 w)
    (i j : Fin 3) : Continuous (boxPartial (boxPartial w i) j) := by
  show Continuous (fun x => fderiv ℝ (boxPartial w i) x (Pi.single j 1))
  exact ((boxPartial_contDiff hw i).continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem boxLaplacian_continuous {w : (Fin 3 → ℝ) → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (boxLaplacian w) := by
  show Continuous (fun x => ∑ i, boxPartial (boxPartial w i) i x)
  exact continuous_finsetSum _ fun i _ => boxPartial_boxPartial_continuous hw i i

private theorem boxPartial_sub {u v : (Fin 3 → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (i : Fin 3) :
    boxPartial (u - v) i = boxPartial u i - boxPartial v i := by
  funext x
  simp only [boxPartial, Pi.sub_apply]
  rw [fderiv_sub (hu x) (hv x), ContinuousLinearMap.sub_apply]

private theorem boxLaplacian_sub {u v : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) : boxLaplacian (u - v) = boxLaplacian u - boxLaplacian v := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hPu (i : Fin 3) : Differentiable ℝ (boxPartial u i) :=
    (boxPartial_contDiff hu i).differentiable (by norm_num)
  have hPv (i : Fin 3) : Differentiable ℝ (boxPartial v i) :=
    (boxPartial_contDiff hv i).differentiable (by norm_num)
  funext x
  simp only [boxLaplacian, Pi.sub_apply, boxPartial_sub hu1 hv1,
    boxPartial_sub (hPu _) (hPv _), Finset.sum_sub_distrib]

/-- Green's first identity on a box, derived from the divergence theorem. -/
theorem box_green_first_identity (a b : Fin 3 → ℝ) (hab : a ≤ b) (w : (Fin 3 → ℝ) → ℝ)
    (hw : ContDiff ℝ 2 w) :
    (∫ x in Icc a b, ∑ i, boxPartial w i x ^ 2) + (∫ x in Icc a b, w x * boxLaplacian w x) =
      boxBoundaryPairing a b w := by
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hP1 (i : Fin 3) : Differentiable ℝ (boxPartial w i) :=
    (boxPartial_contDiff hw i).differentiable (by norm_num)
  have hPcont (i : Fin 3) : Continuous (boxPartial w i) := (boxPartial_contDiff hw i).continuous
  have hIntegrand : ∀ x : Fin 3 → ℝ,
      (∑ i, (w x • fderiv ℝ (boxPartial w i) x + boxPartial w i x • fderiv ℝ w x)
          (Pi.single i 1)) =
        ∑ i, boxPartial w i x ^ 2 + w x * boxLaplacian w x := by
    intro x
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [boxLaplacian, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [boxPartial]
    ring
  have hA : IntegrableOn (fun x => ∑ i, boxPartial w i x ^ 2) (Icc a b) :=
    (continuous_finsetSum _ fun i _ => (hPcont i).pow 2).integrableOn_Icc
  have hB : IntegrableOn (fun x => w x * boxLaplacian w x) (Icc a b) :=
    (hw1.continuous.mul (boxLaplacian_continuous hw)).integrableOn_Icc
  have hDiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => w x * boxPartial w i x)
    (fun i x => w x • fderiv ℝ (boxPartial w i) x + boxPartial w i x • fderiv ℝ w x)
    ∅ countable_empty
    (fun i => (hw1.continuous.mul (hPcont i)).continuousOn)
    (fun x _ i => (hw1 x).hasFDerivAt.mul ((hP1 i) x).hasFDerivAt)
    ((hA.add hB).congr_fun (fun x _ => (hIntegrand x).symm) measurableSet_Icc)
  rw [← integral_add hA hB, ← setIntegral_congr_fun measurableSet_Icc
    (fun x _ => hIntegrand x)]
  exact hDiv

/-- The boundary pairing vanishes when its integrand vanishes on every face. -/
private theorem boxBoundaryPairing_eq_zero (a b : Fin 3 → ℝ) (w : (Fin 3 → ℝ) → ℝ)
    (hFace : ∀ (i : Fin 3) (t : ℝ), (t = a i ∨ t = b i) →
      ∀ y ∈ Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
        w (Fin.insertNth (α := fun _ => ℝ) i t y) *
          boxPartial w i (Fin.insertNth (α := fun _ => ℝ) i t y) = 0) :
    boxBoundaryPairing a b w = 0 := by
  unfold boxBoundaryPairing
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ))
      (fun y hy => hFace i (b i) (Or.inr rfl) y hy),
    setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ))
      (fun y hy => hFace i (a i) (Or.inl rfl) y hy),
    integral_zero, sub_self]

private theorem box_closure (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i) :
    closure (pi univ fun i => Ioo (a i) (b i)) = Icc a b := by
  rw [closure_pi_set, ← pi_univ_Icc]
  congr 1
  funext i
  exact closure_Ioo (hlt i).ne

/-- A C² function, harmonic in the open box, with vanishing Green boundary pairing, is constant
on the closed box. -/
private theorem box_constant_of_zero_pairing (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    (w : (Fin 3 → ℝ) → ℝ) (hw : ContDiff ℝ 2 w)
    (hHarm : EqOn (boxLaplacian w) 0 (pi univ fun i => Ioo (a i) (b i)))
    (hPair : boxBoundaryPairing a b w = 0) :
    ∃ c : ℝ, EqOn w (fun _ => c) (Icc a b) := by
  have hle : a ≤ b := fun i => (hlt i).le
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hPcont (i : Fin 3) : Continuous (boxPartial w i) := (boxPartial_contDiff hw i).continuous
  have hUopen : IsOpen (pi univ fun i => Ioo (a i) (b i)) :=
    isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  have hUconn : IsPreconnected (pi univ fun i => Ioo (a i) (b i)) :=
    (convex_pi fun i _ => convex_Ioo (a i) (b i)).isPreconnected
  have hUsub : (pi univ fun i => Ioo (a i) (b i)) ⊆ Icc a b := fun x hx =>
    ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩
  have hLapIcc : EqOn (boxLaplacian w) 0 (Icc a b) := by
    rw [← box_closure a b hlt]
    exact hHarm.closure (boxLaplacian_continuous hw) continuous_zero
  have hSourceZero : (∫ x in Icc a b, w x * boxLaplacian w x) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℝ)) (fun x hx => ?_),
      integral_zero]
    rw [hLapIcc hx, Pi.zero_apply, mul_zero]
  have hGreen := box_green_first_identity a b hle w hw
  rw [hSourceZero, add_zero, hPair] at hGreen
  have hEnergyCont : Continuous fun x => ∑ i, boxPartial w i x ^ 2 :=
    continuous_finsetSum _ fun i _ => (hPcont i).pow 2
  have hEnergyAE := (integral_eq_zero_iff_of_nonneg
    (fun x => Finset.sum_nonneg fun i _ => sq_nonneg (boxPartial w i x))
    hEnergyCont.integrableOn_Icc).1 hGreen
  have hVanishing := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset hUsub hEnergyAE) hUopen
    hEnergyCont.continuousOn continuousOn_const
  have hFDeriv : EqOn (fderiv ℝ w) 0 (pi univ fun i => Ioo (a i) (b i)) := by
    intro x hx
    have hSq : ∑ i, boxPartial w i x ^ 2 = 0 := hVanishing hx
    have hEach : ∀ i, fderiv ℝ w x (Pi.single i 1) = 0 := fun i =>
      (pow_eq_zero_iff two_ne_zero).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (boxPartial w j x)).1 hSq i
          (Finset.mem_univ i))
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, hEach, mul_zero, Finset.sum_const_zero,
      Pi.zero_apply, ContinuousLinearMap.zero_apply]
  obtain ⟨c, hc⟩ := hUopen.exists_is_const_of_fderiv_eq_zero hUconn hw1.differentiableOn hFDeriv
  refine ⟨c, ?_⟩
  rw [← box_closure a b hlt]
  exact (show EqOn w (fun _ => c) (pi univ fun i => Ioo (a i) (b i)) from
    fun x hx => hc x hx).closure hw1.continuous continuous_const

/-- Dirichlet uniqueness on a box: equal Laplacians inside and equal values on the faces give
equal potentials on the closed box. Green's identity is derived, not assumed. -/
theorem box_dirichlet_unique (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    (u v : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSource : EqOn (boxLaplacian u) (boxLaplacian v) (pi univ fun i => Ioo (a i) (b i)))
    (hData : ∀ x ∈ Icc a b, (∃ i, x i = a i ∨ x i = b i) → u x = v x) :
    EqOn u v (Icc a b) := by
  have hle : a ≤ b := fun i => (hlt i).le
  have hHarm : EqOn (boxLaplacian (u - v)) 0 (pi univ fun i => Ioo (a i) (b i)) := by
    intro x hx
    rw [boxLaplacian_sub hu hv, Pi.sub_apply, hSource hx, sub_self, Pi.zero_apply]
  have hPair : boxBoundaryPairing a b (u - v) = 0 := by
    refine boxBoundaryPairing_eq_zero a b (u - v) fun i t ht y hy => ?_
    have hMem : Fin.insertNth (α := fun _ => ℝ) i t y ∈ Icc a b := by
      refine Fin.insertNth_mem_Icc.2 ⟨?_, hy⟩
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, hle i⟩
      · exact ⟨hle i, le_rfl⟩
    have hFace : ∃ j, Fin.insertNth (α := fun _ => ℝ) i t y j = a j ∨
        Fin.insertNth (α := fun _ => ℝ) i t y j = b j :=
      ⟨i, by simpa using ht⟩
    rw [Pi.sub_apply, hData _ hMem hFace, sub_self, zero_mul]
  obtain ⟨c, hc⟩ := box_constant_of_zero_pairing a b hlt (u - v) (hu.sub hv) hHarm hPair
  have hFaceA : ∃ j, a j = a j ∨ a j = b j := ⟨0, Or.inl rfl⟩
  have hc0 : c = 0 := by
    have hA := hc (left_mem_Icc.2 hle)
    rw [Pi.sub_apply, hData a (left_mem_Icc.2 hle) hFaceA, sub_self] at hA
    exact hA.symm
  intro x hx
  have hx' := hc hx
  rw [hc0, Pi.sub_apply] at hx'
  exact sub_eq_zero.mp hx'

/-- Neumann uniqueness on a box: equal Laplacians inside and equal outward normal derivatives
on the faces give potentials that differ by a constant on the closed box. -/
theorem box_neumann_unique (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    (u v : (Fin 3 → ℝ) → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSource : EqOn (boxLaplacian u) (boxLaplacian v) (pi univ fun i => Ioo (a i) (b i)))
    (hData : ∀ x ∈ Icc a b, ∀ i, (x i = a i ∨ x i = b i) →
      boxPartial u i x = boxPartial v i x) :
    ∃ c : ℝ, EqOn (u - v) (fun _ => c) (Icc a b) := by
  have hle : a ≤ b := fun i => (hlt i).le
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hHarm : EqOn (boxLaplacian (u - v)) 0 (pi univ fun i => Ioo (a i) (b i)) := by
    intro x hx
    rw [boxLaplacian_sub hu hv, Pi.sub_apply, hSource hx, sub_self, Pi.zero_apply]
  refine box_constant_of_zero_pairing a b hlt (u - v) (hu.sub hv) hHarm ?_
  refine boxBoundaryPairing_eq_zero a b (u - v) fun i t ht y hy => ?_
  have hMem : Fin.insertNth (α := fun _ => ℝ) i t y ∈ Icc a b := by
    refine Fin.insertNth_mem_Icc.2 ⟨?_, hy⟩
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, hle i⟩
    · exact ⟨hle i, le_rfl⟩
  have hNormal := hData _ hMem i (by simpa using ht)
  rw [boxPartial_sub hu1 hv1]
  simp only [Pi.sub_apply]
  rw [hNormal, sub_self, mul_zero]

end Coelestis.Electromagnetism
