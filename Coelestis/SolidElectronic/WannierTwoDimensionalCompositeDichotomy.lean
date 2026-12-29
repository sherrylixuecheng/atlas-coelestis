import Coelestis.SolidElectronic.WannierGappedHamiltonian
import Coelestis.SolidElectronic.WannierJointStripLocalization

/-!
# BS-15 · Composite Wannier localization in two dimensions

Extend a two-dimensional band constantly along a third momentum
coordinate. Only the original coordinate face can carry curvature flux.
The continuous equivalence descends by restriction, and the holomorphic
frame on the real slice gives uniform two-dimensional Fourier decay.

For the Chern and localization criterion see Brouder et al.,
https://doi.org/10.1103/physrevlett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Matrix MeasureTheory Metric Set Topology
open scoped BigOperators Classical ComplexConjugate Matrix.Norms.Elementwise

namespace Coelestis.SolidElectronic

/-- A periodic holomorphic composite Bloch frame with a common exponential
bound for all its two-dimensional Wannier coefficients. -/
def WannierTwoDimensionalCompositeLocalization {ι : Type*} [Fintype ι] (r : ℕ)
    (H : ℂ × ℂ → Matrix ι ι ℂ) (s : Set (ℂ × ℂ)) : Prop :=
  ∃ (V : ℂ × ℂ → Matrix ι (Fin r) ℂ) (t : Set (ℂ × ℂ)) (a M : ℝ),
    IsOpen t ∧ t ⊆ s ∧ (∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ t) ∧
    (∀ i j, DifferentiableOn ℂ (fun z => V z i j) t) ∧
    (∀ y, Function.Periodic (fun x => V (x, y)) (2 * Real.pi : ℂ)) ∧
    (∀ x, Function.Periodic (fun y => V (x, y)) (2 * Real.pi : ℂ)) ∧
    (∀ x y : ℝ, (V (x, y))ᴴ * V (x, y) = 1 ∧
      (V (x, y)).mulVecLin.range = (H (x, y)).mulVecLin.range) ∧
    0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin r) (m n : ℤ),
      ‖wannierTwoDimensionalCoeff (fun z w => V (z, w) i j) m n‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)|))

private lemma fderiv_ignores_second_coordinate (g : ℝ → ℂ) (k : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => g p.1) k (0, 1) = 0 := by
  let f (p : ℝ × ℝ) := g p.1
  change fderiv ℝ f k (0, 1) = 0
  by_cases hf : DifferentiableAt ℝ f k
  · let l (t : ℝ) : ℝ × ℝ := (k.1, k.2 + t)
    have hl : HasDerivAt l (0, 1) 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) k.1).prodMk ((hasDerivAt_id' (0 : ℝ)).const_add k.2)
    have hd : HasFDerivAt f (fderiv ℝ f k) (l 0) := by
      simpa only [l, add_zero, Prod.eta] using hf.hasFDerivAt
    have he := (hd.comp_hasDerivAt 0 hl).deriv
    change deriv (fun _ : ℝ => g k.1) 0 = fderiv ℝ f k (0, 1) at he
    simpa only [deriv_const] using he.symm
  · simp only [fderiv_zero_of_not_differentiableAt hf, ContinuousLinearMap.zero_apply]

private lemma flux_zero_of_ignored_coordinate {ι : Type*} [Fintype ι]
    (G : ℝ → Matrix ι ι ℂ) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1),
      wannierProjectorTraceCurvature (fun p : ℝ × ℝ => G p.1) (1, 0) (0, 1) k) = 0 := by
  have hd (k : ℝ × ℝ) :
      wannierProjectorDerivative (fun p : ℝ × ℝ => G p.1) k (0, 1) = 0 := by
    ext i j
    exact fderiv_ignores_second_coordinate (fun x => G x i j) k
  simp only [wannierProjectorTraceCurvature, hd, Matrix.mul_zero, Matrix.zero_mul, sub_self,
    Matrix.trace_zero, Complex.zero_im, integral_zero]

private lemma constant_extension_flux_iff {ι : Type*} [Fintype ι] (P : ℝ × ℝ → Matrix ι ι ℂ) :
    let Q (p : ℝ × (ℝ × ℝ)) := P (p.1, p.2.1)
    ((∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (0, p)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, p.2, 0)) (1, 0) (0, 1) k) = 0 ∧
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature
      (fun p : ℝ × ℝ => Q (p.1, 0, p.2)) (1, 0) (0, 1) k) = 0) ↔
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 := by
  constructor
  · exact fun h => h.2.1
  · exact fun h => ⟨flux_zero_of_ignored_coordinate (fun a => P (0, a)),
      h, flux_zero_of_ignored_coordinate (fun a => P (a, 0))⟩

/-- Zero trace flux characterizes a continuous full orthonormal frame on
the two-torus, at any positive finite rank. -/
theorem wannier_two_dimensional_zero_flux_iff_continuous_frame {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × ℝ → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hX : ∀ y, Function.Periodic (fun x => P (x, y)) 1)
    (hY : ∀ x, Function.Periodic (fun y => P (x, y)) 1) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 ↔
      ∃ v : C(UnitAddCircle × UnitAddCircle, Matrix ι (Fin (r + 1)) ℂ),
        ∀ p : ℝ × ℝ, let V := v (p.1, p.2)
          Vᴴ * V = 1 ∧ P p * V = V := by
  let Q (p : ℝ × (ℝ × ℝ)) := P (p.1, p.2.1)
  have hDrop : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h := wannier_composite_zero_face_flux_iff_continuous_frame (r := r) Q (hSmooth.comp hDrop)
    (fun p => hRank (p.1, p.2.1)) (fun p => hHerm (p.1, p.2.1))
    (fun p => hIdem (p.1, p.2.1)) (fun y _ => hX y) (fun x _ => hY x) (fun _ _ _ => rfl)
  constructor
  · intro hFlux
    obtain ⟨v, hv⟩ := h.mp ((constant_extension_flux_iff P).mpr hFlux)
    let slice (p : UnitAddCircle × UnitAddCircle) : UnitAddCircle × (UnitAddCircle × UnitAddCircle) :=
      (p.1, p.2, ((0 : ℝ) : UnitAddCircle))
    have hSlice : Continuous slice := continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    exact ⟨⟨fun p => v (slice p), v.continuous.comp hSlice⟩, fun p => hv (p.1, p.2, 0)⟩
  · rintro ⟨v, hv⟩
    let drop (p : UnitAddCircle × (UnitAddCircle × UnitAddCircle)) := (p.1, p.2.1)
    have hDrop : Continuous drop := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    exact (constant_extension_flux_iff P).mp (h.mpr
      ⟨⟨fun p => v (drop p), v.continuous.comp hDrop⟩, fun p => hv (p.1, p.2.1)⟩)

private def angularDrop (z : Fin 3 → ℂ) : ℂ × ℂ := (z 0, z 1)

private def angularSlice (p : ℂ × ℂ) : Fin 3 → ℂ := ![p.1, p.2, 0]

private lemma differentiable_angularDrop : Differentiable ℂ angularDrop :=
  (differentiable_apply 0).prodMk (differentiable_apply 1)

private lemma differentiable_angularSlice : Differentiable ℂ angularSlice := by
  intro p
  apply differentiableAt_pi.mpr
  intro j
  fin_cases j
  · exact differentiableAt_fst
  · exact differentiableAt_snd
  · exact differentiableAt_const _

private lemma angularDrop_periodic {E : Type*} (F : ℂ × ℂ → E)
    (hX : ∀ y, Function.Periodic (fun x => F (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => F (x, y)) (2 * Real.pi : ℂ))
    (z : Fin 3 → ℂ) (j : Fin 3) :
    F (angularDrop (Function.update z j (z j + 2 * Real.pi))) = F (angularDrop z) := by
  fin_cases j
  · simpa [angularDrop] using hX (z 1) (z 0)
  · simpa [angularDrop] using hY (z 0) (z 1)
  · simp [angularDrop]

private def localizedThreeFrame {ι : Type*} [Fintype ι] (r : ℕ)
    (H : (Fin 3 → ℂ) → Matrix ι ι ℂ) (s : Set (Fin 3 → ℂ)) : Prop :=
  ∃ (V : (Fin 3 → ℂ) → Matrix ι (Fin r) ℂ) (t : Set (Fin 3 → ℂ)) (a M : ℝ),
    IsOpen t ∧ t ⊆ s ∧ (∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ t) ∧
    (∀ i j, DifferentiableOn ℂ (fun z => V z i j) t) ∧
    (∀ z j, V (Function.update z j (z j + 2 * Real.pi)) = V z) ∧
    (∀ x : Fin 3 → ℝ, (V (fun j => x j))ᴴ * V (fun j => x j) = 1 ∧
      (V (fun j => x j)).mulVecLin.range = (H (fun j => x j)).mulVecLin.range) ∧
    0 < a ∧ 0 ≤ M ∧ ∀ (i : ι) (j : Fin r) (m n l : ℤ),
      ‖wannierThreeDimensionalCoeff (fun x y z => V ![x, y, z] i j) m n l‖ ≤
        M * Real.exp (-a * (|(m : ℝ)| + |(n : ℝ)| + |(l : ℝ)|))

private lemma localization_constant_extension_iff {ι : Type*} [Fintype ι] (r : ℕ)
    (H : ℂ × ℂ → Matrix ι ι ℂ) (s : Set (ℂ × ℂ)) :
    localizedThreeFrame r (H ∘ angularDrop) (angularDrop ⁻¹' s) ↔
      WannierTwoDimensionalCompositeLocalization r H s := by
  constructor
  · rintro ⟨V, t, _, _, ht, htSub, htReal, htHol, htPer, hFrame, _, _, _⟩
    let u (p : ℂ × ℂ) := V (angularSlice p)
    let t₂ := angularSlice ⁻¹' t
    have ht₂ : IsOpen t₂ := ht.preimage differentiable_angularSlice.continuous
    have ht₂Sub : t₂ ⊆ s := fun p hp => by
      have he : angularDrop (angularSlice p) ∈ s := htSub hp
      simpa [angularDrop, angularSlice, Prod.eta] using he
    have hpReal (x y : ℝ) :
        angularSlice ((x : ℂ), (y : ℂ)) = fun j => ((![x, y, 0] : Fin 3 → ℝ) j : ℂ) := by
      funext j
      fin_cases j <;> rfl
    have ht₂Real (x y : ℝ) : ((x : ℂ), (y : ℂ)) ∈ t₂ := by
      change angularSlice ((x : ℂ), (y : ℂ)) ∈ t
      rw [hpReal]
      exact htReal ![x, y, 0]
    have huHol (i : ι) (j : Fin r) : DifferentiableOn ℂ (fun z => u z i j) t₂ :=
      (htHol i j).comp differentiable_angularSlice.differentiableOn (fun _ hp => hp)
    have huX (y : ℂ) : Function.Periodic (fun x => u (x, y)) (2 * Real.pi : ℂ) := by
      intro x
      have h : angularSlice (x + 2 * Real.pi, y) = Function.update
          (angularSlice (x, y)) 0 (angularSlice (x, y) 0 + 2 * Real.pi) := by
        funext j
        fin_cases j <;> simp [angularSlice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact (congrArg V h).trans (htPer _ _)
    have huY (x : ℂ) : Function.Periodic (fun y => u (x, y)) (2 * Real.pi : ℂ) := by
      intro y
      have h : angularSlice (x, y + 2 * Real.pi) = Function.update
          (angularSlice (x, y)) 1 (angularSlice (x, y) 1 + 2 * Real.pi) := by
        funext j
        fin_cases j <;> simp [angularSlice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      exact (congrArg V h).trans (htPer _ _)
    obtain ⟨a, M, ha, hM, hDecay⟩ := wannier_joint_periodic_frame_decay
      (fun p (ij : ι × Fin r) => u p ij.1 ij.2) t₂ ht₂ ht₂Real
      (fun y x => congrArg (fun A : Matrix ι (Fin r) ℂ => fun ij : ι × Fin r => A ij.1 ij.2) (huX y x))
      (fun x y => congrArg (fun A : Matrix ι (Fin r) ℂ => fun ij : ι × Fin r => A ij.1 ij.2) (huY x y))
      (fun ij => huHol ij.1 ij.2)
    refine ⟨u, t₂, a / 2, M, ht₂, ht₂Sub, ht₂Real, huHol, huX, huY, ?_,
      half_pos ha, hM, fun i j => hDecay (i, j)⟩
    intro x y
    change (V (angularSlice (x, y)))ᴴ * V (angularSlice (x, y)) = 1 ∧
      (V (angularSlice (x, y))).mulVecLin.range = (H (x, y)).mulVecLin.range
    rw [hpReal]
    exact hFrame ![x, y, 0]
  · rintro ⟨u, t, _, _, ht, htSub, htReal, htHol, hX, hY, hFrame, _, _, _⟩
    let V := u ∘ angularDrop
    let t₃ := angularDrop ⁻¹' t
    let drop (p : ℂ × (ℂ × ℂ)) : ℂ × ℂ := (p.1, p.2.1)
    have hd : Differentiable ℂ drop :=
      differentiable_fst.prodMk (differentiable_fst.comp differentiable_snd)
    let W (p : ℂ × (ℂ × ℂ)) (ij : ι × Fin r) := u (drop p) ij.1 ij.2
    obtain ⟨a, M, ha, hM, hDecay⟩ := wannier_three_dimensional_joint_frame_decay W (drop ⁻¹' t)
      (ht.preimage hd.continuous) (fun x y _ => htReal x y)
      (fun y _ x => congrArg (fun A : Matrix ι (Fin r) ℂ => fun ij : ι × Fin r => A ij.1 ij.2) (hX y x))
      (fun x _ y => congrArg (fun A : Matrix ι (Fin r) ℂ => fun ij : ι × Fin r => A ij.1 ij.2) (hY x y))
      (fun _ _ _ => rfl) (fun ij => (htHol ij.1 ij.2).comp hd.differentiableOn (fun _ hp => hp))
    refine ⟨V, t₃, a, M, ht.preimage differentiable_angularDrop.continuous,
      fun _ hp => htSub hp, fun x => htReal (x 0) (x 1),
      fun i j => (htHol i j).comp differentiable_angularDrop.differentiableOn (fun _ hp => hp),
      angularDrop_periodic u hX hY, fun x => hFrame (x 0) (x 1), ha, hM, ?_⟩
    intro i j m n l
    simpa only [V, W, drop, angularDrop, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      using hDecay (i, j) m n l

/-- For a compatible periodic holomorphic extension, zero trace flux on
the two-torus characterizes exponential localization of a composite band. -/
theorem wannier_two_dimensional_zero_flux_iff_localization {ι : Type*} [Fintype ι] {r : ℕ}
    (P : ℝ × ℝ → Matrix ι ι ℂ) (hSmooth : ContDiff ℝ 2 P)
    (hRank : ∀ p, (P p).rank = r + 1) (hHerm : ∀ p, (P p).IsHermitian)
    (hIdem : ∀ p, P p * P p = P p)
    (hX : ∀ y, Function.Periodic (fun x => P (x, y)) 1)
    (hY : ∀ x, Function.Periodic (fun y => P (x, y)) 1)
    (H : ℂ × ℂ → Matrix ι ι ℂ) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hHol : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) s)
    (hHX : ∀ y, Function.Periodic (fun x => H (x, y)) (2 * Real.pi : ℂ))
    (hHY : ∀ x, Function.Periodic (fun y => H (x, y)) (2 * Real.pi : ℂ))
    (hCompat : ∀ x y : ℝ,
      P (x / (2 * Real.pi), y / (2 * Real.pi)) = H (x, y)) :
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 ↔
      WannierTwoDimensionalCompositeLocalization (r + 1) H s := by
  let Q (p : ℝ × (ℝ × ℝ)) := P (p.1, p.2.1)
  have hDrop : ContDiff ℝ 2 (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have h := wannier_composite_zero_face_flux_iff_localization (r := r) Q (hSmooth.comp hDrop)
    (fun p => hRank (p.1, p.2.1)) (fun p => hHerm (p.1, p.2.1))
    (fun p => hIdem (p.1, p.2.1)) (fun y _ => hX y) (fun x _ => hY x) (fun _ _ _ => rfl)
    (H ∘ angularDrop) (angularDrop ⁻¹' s) (hs.preimage differentiable_angularDrop.continuous)
    (fun x => hReal (x 0) (x 1))
    (fun i j => (hHol i j).comp differentiable_angularDrop.differentiableOn (fun _ hz => hz))
    (angularDrop_periodic H hHX hHY) (fun x => hCompat (x 0) (x 1))
  exact (constant_extension_flux_iff P).symm.trans
    (h.trans (localization_constant_extension_iff (r + 1) H s))

/-- The two-dimensional finite-orbital Hamiltonian criterion for bands
selected by a common spectral circle. -/
theorem wannier_two_dimensional_gapped_localization_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (H : ℂ × ℂ → Matrix ι ι ℂ) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hHol : ∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) s)
    (hX : ∀ y, Function.Periodic (fun x => H (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => H (x, y)) (2 * Real.pi : ℂ))
    (hHerm : ∀ x y : ℝ, (H (x, y)).IsHermitian)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hGap : ∀ (x y : ℝ) i, ((hHerm x y).eigenvalues i : ℂ) ∉ sphere c R)
    (hOcc : ∀ x y : ℝ, Fintype.card {i // ((hHerm x y).eigenvalues i : ℂ) ∈ ball c R} = r + 1) :
    let Q (z : ℂ × ℂ) := wannierRieszProjector c R (H z)
    let P (p : ℝ × ℝ) := Q (↑(2 * Real.pi * p.1), ↑(2 * Real.pi * p.2))
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 ↔
      WannierTwoDimensionalCompositeLocalization (r + 1) Q s := by
  let Q (z : ℂ × ℂ) := wannierRieszProjector c R (H z)
  let P (p : ℝ × ℝ) := Q (↑(2 * Real.pi * p.1), ↑(2 * Real.pi * p.2))
  have hDrop : AnalyticOnNhd ℂ angularDrop univ := by
    intro z _
    exact ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt z).prod
      ((ContinuousLinearMap.proj (R := ℂ) 1).analyticAt z)
  have h := wannier_gapped_hamiltonian_localization_iff (r := r)
    (H ∘ angularDrop) (angularDrop ⁻¹' s) (hs.preimage differentiable_angularDrop.continuous)
    (fun x => hReal (x 0) (x 1))
    (fun i j z hz => (hHol i j (angularDrop z) hz).comp (hDrop z (mem_univ z)))
    (angularDrop_periodic H hX hY) (fun x => hHerm (x 0) (x 1)) c hR
    (fun x => hGap (x 0) (x 1)) (fun x => hOcc (x 0) (x 1))
  exact (constant_extension_flux_iff P).symm.trans
    (h.trans (localization_constant_extension_iff (r + 1) Q s))

/-- The two-dimensional localization criterion below a fixed Fermi cut,
starting from a common strict lower bound and a fixed occupied rank. -/
theorem wannier_two_dimensional_fermi_cut_localization_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (H : ℂ × ℂ → Matrix ι ι ℂ) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hHol : ∀ i j, AnalyticOnNhd ℂ (fun z => H z i j) s)
    (hX : ∀ y, Function.Periodic (fun x => H (x, y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => H (x, y)) (2 * Real.pi : ℂ))
    (hHerm : ∀ x y : ℝ, (H (x, y)).IsHermitian)
    (L μ : ℝ) (hLμ : L < μ)
    (hAbove : ∀ (x y : ℝ) i, L < (hHerm x y).eigenvalues i)
    (hGap : ∀ (x y : ℝ) i, (hHerm x y).eigenvalues i ≠ μ)
    (hOcc : ∀ x y : ℝ, Fintype.card {i // (hHerm x y).eigenvalues i < μ} = r + 1) :
    let c : ℂ := ((L + μ) / 2 : ℝ)
    let R : ℝ := (μ - L) / 2
    let Q (z : ℂ × ℂ) := wannierRieszProjector c R (H z)
    let P (p : ℝ × ℝ) := Q (↑(2 * Real.pi * p.1), ↑(2 * Real.pi * p.2))
    (∫ k in Icc ((0, 0) : ℝ × ℝ) (1, 1), wannierProjectorTraceCurvature P (1, 0) (0, 1) k) = 0 ↔
      WannierTwoDimensionalCompositeLocalization (r + 1) Q s := by
  let c : ℂ := ((L + μ) / 2 : ℝ)
  let R : ℝ := (μ - L) / 2
  have hR : 0 < R := half_pos (sub_pos.mpr hLμ)
  have hCircle (x y : ℝ) (i : ι) : ((hHerm x y).eigenvalues i : ℂ) ∉ sphere c R :=
    (wannier_fermi_cut_spectral_circle L μ _ (hAbove x y i) (hGap x y i)).1
  have hInside (x y : ℝ) (i : ι) :
      ((hHerm x y).eigenvalues i : ℂ) ∈ ball c R ↔ (hHerm x y).eigenvalues i < μ :=
    (wannier_fermi_cut_spectral_circle L μ _ (hAbove x y i) (hGap x y i)).2
  have hCount (x y : ℝ) :
      Fintype.card {i // ((hHerm x y).eigenvalues i : ℂ) ∈ ball c R} = r + 1 := by
    simpa only [hInside x y] using hOcc x y
  exact wannier_two_dimensional_gapped_localization_iff H s hs hReal hHol hX hY hHerm c hR hCircle hCount

end Coelestis.SolidElectronic
