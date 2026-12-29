import Coelestis.SolidElectronic.WannierPeriodicFiberSpectrum
import Coelestis.SolidElectronic.WannierFiberGraphIdentification
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Basic.Denumerable

/-!
# BS-15 · Contours chosen from a Fermi spectral gap

The circle through two real endpoints selects exactly the open real
interval between them. A common lower bound and a Fermi threshold in
the resolvent set select the occupied half-line by one fixed circle.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/physrevlett.98.046402, for the occupied Bloch projectors and
the localization criterion for isolated occupied bands.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Set Metric Filter MeasureTheory
open scoped Classical InnerProduct Topology

namespace Coelestis.SolidElectronic

/-- The real center of the circle through two real spectral endpoints. -/
noncomputable def wannierGapCircleCenter (a b : ℝ) : ℂ := (((a + b) / 2 : ℝ) : ℂ)

/-- The radius corresponding to two ordered spectral endpoints. -/
noncomputable def wannierGapCircleRadius (a b : ℝ) : ℝ := (b - a) / 2

private lemma gap_circle_dist (a b x : ℝ) :
    dist (x : ℂ) (wannierGapCircleCenter a b) = |x - (a + b) / 2| := by
  rw [dist_eq_norm, wannierGapCircleCenter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The interior of the circle selects the open interval on the real axis;
the circle itself intersects the real axis only at the endpoints. -/
theorem wannier_gap_circle_real_axis (a b x : ℝ) (hab : a < b) :
    ((x : ℂ) ∈ ball (wannierGapCircleCenter a b) (wannierGapCircleRadius a b) ↔ a < x ∧ x < b) ∧
    ((x : ℂ) ∈ sphere (wannierGapCircleCenter a b) (wannierGapCircleRadius a b) ↔ x = a ∨ x = b) := by
  constructor
  · rw [mem_ball, gap_circle_dist, wannierGapCircleRadius, abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · rw [mem_sphere, gap_circle_dist, wannierGapCircleRadius]
    constructor
    · intro h
      by_cases hx : 0 ≤ x - (a + b) / 2
      · right
        rw [abs_of_nonneg hx] at h
        linarith
      · left
        rw [abs_of_neg (lt_of_not_ge hx)] at h
        linarith
    · rintro (rfl | rfl)
      · rw [abs_of_neg (by linarith)]
        ring
      · rw [abs_of_pos (by linarith)]
        ring

/-- A lower spectral bound and a strict Fermi gap select the occupied
eigenvalues using one fixed circle. Fredholm inversion supplies the
graph resolvent at every point of that contour. -/
theorem wannier_fermi_gap_fixed_contour {D E ι K : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : K → D →L[ℂ] E)
    (hJ : Function.Injective J)
    (hSym : ∀ x u v, inner ℂ (H x u) (J v) = inner ℂ (J u) (H x v))
    (w : K → ℂ) (B : K → E →L[ℂ] D)
    (hL : ∀ x, B x ∘L (w x • J - H x) = 1) (hR : ∀ x, (w x • J - H x) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : K → HilbertBasis ι ℂ E) (u : K → ι → D) (eig : K → ι → ℝ)
    (hLift : ∀ x i, J (u x i) = b x i) (hEig : ∀ x i, H x (u x i) = (eig x i : ℂ) • b x i)
    (L F : ℝ) (hLF : L < F) (hLower : ∀ x i, L ≤ eig x i) (hGap : ∀ x i, eig x i ≠ F) :
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    0 < R ∧
      (∀ (x : K) z, z ∈ sphere c R → WannierGraphInvertible (z • J - H x)) ∧
      ∀ x i, eig x i < F ↔ (eig x i : ℂ) ∈ ball c R := by
  let a := L - 1
  have ha : a < F := by dsimp [a]; linarith
  refine ⟨by unfold wannierGapCircleRadius; linarith, ?_, ?_⟩
  · intro x z hz
    apply wannier_graph_invertible_off_complete_eigenvalues J (H x) hJ (hSym x) (w x) z (B x)
      (hL x) (hR x) (hCompact x) (b x) (u x) (eig x) (hLift x) (hEig x)
    intro i he
    rw [he] at hz
    rcases (wannier_gap_circle_real_axis a F (eig x i) ha).2.mp hz with h | h
    · have hLow := hLower x i
      dsimp [a] at h
      linarith
    · exact hGap x i h
  · intro x i
    rw [(wannier_gap_circle_real_axis a F (eig x i) ha).1]
    have hLow := hLower x i
    simp only [show a < eig x i by dsimp [a]; linarith, true_and]

/-- A compact reference graph resolvent makes every bounded interval of
the lifted eigenbasis finite, counting multiplicity. Thus the occupied
half-line below a finite Fermi energy is finite for a lower-bounded fiber. -/
theorem wannier_fermi_occupied_finite {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (w : ℂ) (B : E →L[ℂ] D)
    (hL : B ∘L (w • J - H) = 1) (hCompact : IsCompactOperator (J ∘L B))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hLift : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (L F : ℝ) (hLower : ∀ i, L ≤ eig i) : Set.Finite {i | eig i < F} := by
  let A := {i : ι // eig i < F}
  let G := w • J - H
  let R := J ∘L B
  let d (i : ι) := w - (eig i : ℂ)
  have hG (i : ι) : G (u i) = d i • b i := by
    change w • J (u i) - H (u i) = (w - (eig i : ℂ)) • b i
    rw [hLift, hEig, sub_smul]
  have hLeft (v : D) : B (G v) = v := DFunLike.congr_fun hL v
  have hd (i : ι) : d i ≠ 0 := by
    intro hz
    have he := hLeft (u i)
    rw [hG, hz, zero_smul, map_zero] at he
    exact b.orthonormal.ne_zero i (by rw [← hLift, ← he, map_zero])
  have hAct (i : ι) : R (b i) = (d i)⁻¹ • b i := by
    have he : G ((d i)⁻¹ • u i) = b i := by
      rw [map_smul, hG, smul_smul, inv_mul_cancel₀ (hd i), one_smul]
    change J (B (b i)) = _
    calc
      _ = J (B (G ((d i)⁻¹ • u i))) := congrArg (fun y => J (B y)) he.symm
      _ = _ := by rw [hLeft, map_smul, hLift]
  let M : ℝ := ‖w‖ + |L| + |F| + 1
  let δ : ℝ := M⁻¹
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < δ := inv_pos.mpr hM
  have hBound (i : A) : δ ≤ ‖(d i)⁻¹‖ := by
    rw [norm_inv]
    apply inv_anti₀ (norm_pos_iff.mpr (hd i))
    calc
      _ ≤ ‖w‖ + ‖(eig i : ℂ)‖ := norm_sub_le _ _
      _ ≤ M := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hLo := hLower i
        have hHi := i.property
        have hAbs : |eig i| ≤ |L| + |F| := by
          apply abs_le.mpr
          constructor
          · linarith [neg_abs_le L, abs_nonneg F]
          · linarith [le_abs_self F, abs_nonneg L]
        dsimp [M]
        linarith
  have hSep (i j : A) (hij : i ≠ j) : δ ≤ dist (R (b i)) (R (b j)) := by
    have hij' : (i : ι) ≠ (j : ι) := fun he => hij (Subtype.ext he)
    have he : inner ℂ (b i) (R (b i) - R (b j)) = (d i)⁻¹ := by
      rw [inner_sub_right, hAct i, hAct j, inner_smul_right, inner_smul_right,
        b.orthonormal.inner_eq_zero hij', mul_zero, sub_zero, inner_self_eq_norm_sq_to_K,
        b.orthonormal.norm_eq_one]
      simp
    have hCS := norm_inner_le_norm (𝕜 := ℂ) (b i) (R (b i) - R (b j))
    rw [he, b.orthonormal.norm_eq_one, one_mul] at hCS
    rw [dist_eq_norm]
    exact (hBound i).trans hCS
  obtain ⟨K₀, hK₀, hImage⟩ := hCompact.image_closedBall_subset_compact 1
  obtain ⟨Z, hZ, hCover⟩ := Metric.totallyBounded_iff.mp hK₀.totallyBounded (δ / 3) (by positivity)
  have hChoose (i : A) : ∃ z : Z, dist (R (b i)) (z : E) < δ / 3 := by
    have hi : b i ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall, dist_zero_right, b.orthonormal.norm_eq_one]
    have hMem := hCover (hImage ⟨b i, hi, rfl⟩)
    obtain ⟨z, hz, hDist⟩ := Set.mem_iUnion₂.mp hMem
    exact ⟨⟨z, hz⟩, mem_ball.mp hDist⟩
  choose ctr hCtr using hChoose
  letI : Finite Z := hZ.to_subtype
  letI : Finite A := Finite.of_injective ctr (by
    intro i j he
    by_contra hne
    have hI := hCtr i
    have hJ := hCtr j
    rw [← he] at hJ
    have hDist := dist_triangle (R (b i)) (ctr i : E) (R (b j))
    rw [dist_comm (ctr i : E)] at hDist
    linarith [hSep i j hne])
  exact Set.toFinite _

/-- Graph invertibility is open in the bounded-operator norm. -/
lemma graph_resolvent_locus_open {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    IsOpen {A : D →L[ℂ] E | WannierGraphInvertible A} := by
  refine isOpen_iff_mem_nhds.mpr fun G hG => ?_
  obtain ⟨B, hL, hR⟩ := hG
  have hCont : Continuous (fun A : D →L[ℂ] E => A ∘L B) :=
    continuous_id.clm_comp continuous_const
  have hU : IsUnit (G ∘L B) := by rw [hR]; exact isUnit_one
  have hNear : ∀ᶠ A : D →L[ℂ] E in 𝓝 G, IsUnit (A ∘L B) :=
    hCont.continuousAt (Units.isOpen.mem_nhds hU)
  filter_upwards [hNear] with F hF
  let C := F ∘L B
  let I := Ring.inverse C
  have hC : C ∘L G = F := by
    dsimp only [C]
    rw [ContinuousLinearMap.comp_assoc, hL] <;> rfl
  refine ⟨B ∘L I, ?_, ?_⟩
  · rw [← hC, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc I C]
    have hi : I ∘L C = 1 := Ring.inverse_mul_cancel C hF
    rw [hi, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hL]
  · rw [← ContinuousLinearMap.comp_assoc]
    exact Ring.mul_inverse_cancel C hF

private lemma eigenvalue_not_graph_resolvent {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hLift : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i) (i : ι) :
    ¬WannierGraphInvertible ((eig i : ℂ) • J - H) := by
  rintro ⟨B, hL, _⟩
  have hZero : ((eig i : ℂ) • J - H) (u i) = 0 := by
    change (eig i : ℂ) • J (u i) - H (u i) = 0
    rw [hLift, hEig, sub_self]
  have he := DFunLike.congr_fun hL (u i)
  change B (((eig i : ℂ) • J - H) (u i)) = u i at he
  rw [hZero, map_zero] at he
  exact b.orthonormal.ne_zero i (by rw [← hLift, ← he, map_zero])

/-- For a continuous graph family with compact reference inverses, two
continuous thresholds in gaps at the base momentum can be frozen there.
The circle with these fixed endpoints stays in the nearby graph resolvent
sets and selects precisely the eigenvalues between the moving thresholds. -/
theorem wannier_moving_gap_local_fixed_contour {D E ι K : Type*} [TopologicalSpace K]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : K → D →L[ℂ] E) (hH : Continuous H)
    (hJ : Function.Injective J)
    (hSym : ∀ x u v, inner ℂ (H x u) (J v) = inner ℂ (J u) (H x v))
    (w : K → ℂ) (B : K → E →L[ℂ] D)
    (hL : ∀ x, B x ∘L (w x • J - H x) = 1) (hR : ∀ x, (w x • J - H x) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : K → HilbertBasis ι ℂ E) (u : K → ι → D) (eig : K → ι → ℝ)
    (hLift : ∀ x i, J (u x i) = b x i) (hEig : ∀ x i, H x (u x i) = (eig x i : ℂ) • b x i)
    (α β : K → ℝ) (x₀ : K) (hα : ContinuousAt α x₀) (hβ : ContinuousAt β x₀)
    (hOrder : α x₀ < β x₀) (δ : ℝ) (hδ : 0 < δ)
    (hGap : ∀ i, eig x₀ i ∉ Icc (α x₀ - δ) (α x₀ + δ) ∪ Icc (β x₀ - δ) (β x₀ + δ)) :
    let c := wannierGapCircleCenter (α x₀) (β x₀)
    let R := wannierGapCircleRadius (α x₀) (β x₀)
    0 < R ∧ ∀ᶠ x in 𝓝 x₀,
      (∀ z ∈ sphere c R, WannierGraphInvertible (z • J - H x)) ∧
      ∀ i, (α x < eig x i ∧ eig x i < β x) ↔ (eig x i : ℂ) ∈ ball c R := by
  let U : Set ℝ := Icc (α x₀ - δ) (α x₀ + δ) ∪ Icc (β x₀ - δ) (β x₀ + δ)
  have hUC : IsCompact U := isCompact_Icc.union isCompact_Icc
  let G (p : K × ℝ) := (p.2 : ℂ) • J - H p.1
  let O : Set (K × ℝ) := {p | WannierGraphInvertible (G p)}
  have hO : IsOpen O := graph_resolvent_locus_open.preimage
    (((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const).sub (hH.comp continuous_fst))
  have hAtBase : {x₀} ×ˢ U ⊆ O := by
    rintro ⟨x, e⟩ ⟨hx, he⟩
    have hx' : x = x₀ := mem_singleton_iff.mp hx
    subst x
    change WannierGraphInvertible ((e : ℂ) • J - H x₀)
    apply wannier_graph_invertible_off_complete_eigenvalues J (H x₀) hJ (hSym x₀) (w x₀)
      (e : ℂ) (B x₀) (hL x₀) (hR x₀) (hCompact x₀) (b x₀) (u x₀) (eig x₀) (hLift x₀) (hEig x₀)
    intro i hi
    have he' : e = eig x₀ i := Complex.ofReal_injective hi
    exact hGap i (he' ▸ he)
  obtain ⟨N, W, hN, _, hN₀, hUW, hNW⟩ := generalized_tube_lemma isCompact_singleton hUC hO hAtBase
  have hNear : ∀ᶠ x in 𝓝 x₀, ∀ i, eig x i ∉ U := by
    filter_upwards [hN.mem_nhds (hN₀ (mem_singleton x₀))] with x hx i hi
    have ht := hNW (show (x, eig x i) ∈ N ×ˢ W from ⟨hx, hUW hi⟩)
    exact eigenvalue_not_graph_resolvent J (H x) (b x) (u x) (eig x) (hLift x) (hEig x) i ht
  have hαnear : ∀ᶠ x in 𝓝 x₀, α x ∈ Ioo (α x₀ - δ) (α x₀ + δ) :=
    hα (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have hβnear : ∀ᶠ x in 𝓝 x₀, β x ∈ Ioo (β x₀ - δ) (β x₀ + δ) :=
    hβ (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  refine ⟨by unfold wannierGapCircleRadius; linarith, ?_⟩
  filter_upwards [hNear, hαnear, hβnear] with x hx ha hb
  refine ⟨?_, ?_⟩
  · intro z hz
    apply wannier_graph_invertible_off_complete_eigenvalues J (H x) hJ (hSym x) (w x) z (B x)
      (hL x) (hR x) (hCompact x) (b x) (u x) (eig x) (hLift x) (hEig x)
    intro i hzi
    rw [hzi] at hz
    rcases (wannier_gap_circle_real_axis (α x₀) (β x₀) (eig x i) hOrder).2.mp hz with he | he
    · exact hx i (Or.inl ⟨by linarith, by linarith⟩)
    · exact hx i (Or.inr ⟨by linarith, by linarith⟩)
  · intro i
    rw [(wannier_gap_circle_real_axis (α x₀) (β x₀) (eig x i) hOrder).1]
    have h₁ : α x < eig x i ↔ α x₀ < eig x i := by
      have hNo : ¬(α x₀ - δ ≤ eig x i ∧ eig x i ≤ α x₀ + δ) :=
        fun he => hx i (Or.inl he)
      rcases not_and_or.mp hNo with h | h
      · have h' := lt_of_not_ge h
        exact iff_of_false (by linarith [ha.1]) (by linarith)
      · have h' := lt_of_not_ge h
        exact iff_of_true (by linarith [ha.2]) (by linarith)
    have h₂ : eig x i < β x ↔ eig x i < β x₀ := by
      have hNo : ¬(β x₀ - δ ≤ eig x i ∧ eig x i ≤ β x₀ + δ) :=
        fun he => hx i (Or.inr he)
      rcases not_and_or.mp hNo with h | h
      · have h' := lt_of_not_ge h
        exact iff_of_true (by linarith [hb.1]) (by linarith)
      · have h' := lt_of_not_ge h
        exact iff_of_false (by linarith [hb.2]) (by linarith)
    exact and_congr h₁ h₂

private lemma close_projections_rank_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P Q : E →L[ℂ] E) (hP : P * P = P)
    [FiniteDimensional ℂ Q.toLinearMap.range] (hClose : ‖P - Q‖ < 1) :
    Module.finrank ℂ P.toLinearMap.range ≤ Module.finrank ℂ Q.toLinearMap.range := by
  let A := Q.toLinearMap.rangeRestrict.comp P.toLinearMap.range.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := A)
  apply (injective_iff_map_eq_zero A).mpr
  intro v hv
  have hQv : Q v.val = 0 := congrArg Subtype.val hv
  have hPv : P v.val = v.val := by
    obtain ⟨w, hw⟩ := v.property
    rw [← hw]
    exact DFunLike.congr_fun hP w
  have hOp := (P - Q).le_opNorm v.val
  change ‖P v.val - Q v.val‖ ≤ ‖P - Q‖ * ‖v.val‖ at hOp
  rw [hPv, hQv, sub_zero] at hOp
  apply Subtype.ext
  change v.val = 0
  by_contra hn
  have hp : 0 < ‖v.val‖ := norm_pos_iff.mpr hn
  have he := mul_lt_mul_of_pos_right hClose hp
  linarith

/-- On a connected set of real fibers, the fixed Fermi contour gives a
finite cluster with constant multiplicity. One occupied eigenvalue at
one base fiber gives positive multiplicity everywhere. -/
theorem wannier_fermi_gap_constant_occupied_cluster {D E ι K : Type*}
    [TopologicalSpace K] [PreconnectedSpace K]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : K → D →L[ℂ] E) (hH : Continuous H)
    (hJ : Function.Injective J)
    (hSym : ∀ x u v, inner ℂ (H x u) (J v) = inner ℂ (J u) (H x v))
    (w : K → ℂ) (B : K → E →L[ℂ] D)
    (hL : ∀ x, B x ∘L (w x • J - H x) = 1) (hR : ∀ x, (w x • J - H x) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : K → HilbertBasis ι ℂ E) (u : K → ι → D) (eig : K → ι → ℝ)
    (hLift : ∀ x i, J (u x i) = b x i) (hEig : ∀ x i, H x (u x i) = (eig x i : ℂ) • b x i)
    (L F : ℝ) (hLF : L < F) (hLower : ∀ x i, L ≤ eig x i) (hGap : ∀ x i, eig x i ≠ F)
    (x₀ : K) (hOccupied : ∃ i, eig x₀ i < F) :
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    0 < R ∧ (∀ (x : K) z, z ∈ sphere c R → WannierGraphInvertible (z • J - H x)) ∧
    ∃ (C : K → Finset ι) (r : ℕ), (∀ x i, i ∈ C x ↔ eig x i < F) ∧
      (∀ x i, i ∈ C x ↔ (eig x i : ℂ) ∈ ball c R) ∧ ∀ x, (C x).card = r + 1 := by
  let c := wannierGapCircleCenter (L - 1) F
  let R := wannierGapCircleRadius (L - 1) F
  obtain ⟨hRpos, hRes, hSelect⟩ :=
    wannier_fermi_gap_fixed_contour J H hJ hSym w B hL hR hCompact b u eig hLift hEig L F hLF hLower hGap
  let C (x : K) : Finset ι :=
    (wannier_fermi_occupied_finite J (H x) (w x) (B x) (hL x) (hCompact x)
      (b x) (u x) (eig x) (hLift x) (hEig x) L F (hLower x)).toFinset
  have hMem (x : K) (i : ι) : i ∈ C x ↔ eig x i < F := Set.Finite.mem_toFinset _
  have hC (x : K) (i : ι) : i ∈ C x ↔ (eig x i : ℂ) ∈ ball c R := (hMem x i).trans (hSelect x i)
  let Q (x : K) := wannierGraphRiesz J (H x) c R
  have hQ (x : K) := wannier_graph_riesz_hilbert_eigencluster J (H x) c hRpos
    (hRes x) (b x) (u x) (eig x) (hLift x) (hEig x) (C x) (hC x)
  have hF (x : K) : FiniteDimensional ℂ (Q x).toLinearMap.range := by
    rw [(hQ x).2.2.1]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hQcont : Continuous Q := by
    obtain ⟨_, hAn⟩ := wannier_graph_riesz_analytic J c hRpos
    exact hAn.continuousOn.comp_continuous hH hRes
  have hCount : IsLocallyConstant (fun x => (C x).card) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hNear : ∀ᶠ y in 𝓝 x, Q y ∈ ball (Q x) 1 :=
      hQcont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    filter_upwards [hNear] with y hy
    letI : FiniteDimensional ℂ (Q x).toLinearMap.range := hF x
    letI : FiniteDimensional ℂ (Q y).toLinearMap.range := hF y
    have hd : ‖Q y - Q x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hy
    have he : ‖Q x - Q y‖ < 1 := by rwa [norm_sub_rev]
    have h₁ := close_projections_rank_le (Q y) (Q x) (hQ y).1 hd
    have h₂ := close_projections_rank_le (Q x) (Q y) (hQ x).1 he
    exact ((hQ y).2.2.2.symm.trans (le_antisymm h₁ h₂)).trans (hQ x).2.2.2
  have hPos : 0 < (C x₀).card :=
    Finset.card_pos.mpr (by obtain ⟨i, hi⟩ := hOccupied; exact ⟨i, (hMem x₀ i).mpr hi⟩)
  refine ⟨hRpos, hRes, C, (C x₀).card - 1, hMem, hC, ?_⟩
  intro x
  have he := hCount.apply_eq_of_preconnectedSpace x x₀
  omega

/-- The quadratic lower bound of the Fourier Schrödinger fiber is the
negative norm of the bounded potential, uniformly in the real momentum. -/
theorem wannier_fourier_fiber_uniform_lower_bound
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m)
    (V : lp (fun _ : Fin 3 → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ => ℂ) 2)
    (f : lp (fun _ : Fin 3 → ℤ => ℂ) 2) :
    let J := wannierPeriodicFreeInclusion k m hm
    let H := 1 - (m : ℂ) • J + V ∘L J
    (-‖V‖ * ‖J f‖^2 ≤ (inner ℂ (J f) (H f)).re) := by
  let J := wannierPeriodicFreeInclusion k m hm
  let x := J f
  let g := f - (m : ℂ) • x
  have hFree : 0 ≤ (inner ℂ x g).re := by
    rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner x g)]
    apply tsum_nonneg
    intro n
    let d := wannierPeriodicFreeEnergy k n
    let a := (m + d)⁻¹
    have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmD : 0 < m + d := by linarith
    have ha : 0 ≤ a := (inv_pos.mpr hmD).le
    have hma : m * a ≤ 1 := by
      calc
        _ ≤ (m + d) * a := mul_le_mul_of_nonneg_right (by linarith) ha
        _ = 1 := mul_inv_cancel₀ hmD.ne'
    have hX : x n = (a : ℂ) • f n := by
      dsimp only [x, J, wannierPeriodicFreeInclusion]
      exact wannier_fourier_diagonal_apply _ _ _ _ f n
    have hG : g n = ((1 - m * a : ℝ) : ℂ) • f n := by
      change f n - (m : ℂ) * x n = _
      rw [hX, smul_eq_mul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
      ring
    rw [hX, hG, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((a : ℂ) * (((1 - m * a : ℝ) : ℂ) * (‖f n‖ : ℂ)^2)).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  have hPot : -‖V‖ * ‖x‖^2 ≤ (inner ℂ x (V x)).re := by
    have hn : ‖inner ℂ x (V x)‖ ≤ ‖V‖ * ‖x‖^2 := by
      calc
        _ ≤ ‖x‖ * ‖V x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖V‖ * ‖x‖) := mul_le_mul_of_nonneg_left (V.le_opNorm x) (norm_nonneg _)
        _ = _ := by ring
    have hr := (abs_le.mp (Complex.abs_re_le_norm (inner ℂ x (V x)))).1
    linarith
  change -‖V‖ * ‖x‖^2 ≤ (inner ℂ x (g + V x)).re
  rw [inner_add_right, Complex.add_re]
  linarith

/-- Lower-bounded compact-resolvent eigenbases of an infinite
Hilbert space can all be indexed by the same type `ℕ`. -/
theorem wannier_graph_eigenbasis_reindex_nat {D E ι κ : Type*} [Infinite κ]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (w : ℂ) (B : E →L[ℂ] D)
    (hL : B ∘L (w • J - H) = 1) (hCompact : IsCompactOperator (J ∘L B))
    (bInfinite : HilbertBasis κ ℂ E) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hLift : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (L : ℝ) (hLower : ∀ i, L ≤ eig i) :
    ∃ (b' : HilbertBasis ℕ ℂ E) (u' : ℕ → D) (eig' : ℕ → ℝ),
      (∀ i, J (u' i) = b' i) ∧ (∀ i, H (u' i) = (eig' i : ℂ) • b' i) ∧
      (∀ i, L ≤ eig' i) ∧ range eig' = range eig := by
  have hCount : Countable ι := by
    apply Set.countable_univ_iff.mp
    have hCover : (univ : Set ι) = ⋃ n : ℕ, {i | eig i < (n : ℝ)} := by
      symm
      apply eq_univ_of_forall
      intro i
      obtain ⟨n, hn⟩ := exists_nat_gt (eig i)
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    rw [hCover]
    exact Set.countable_iUnion fun n =>
      (wannier_fermi_occupied_finite J H w B hL hCompact b u eig hLift hEig L n hLower).countable
  have hInf : Infinite ι := by
    apply not_finite_iff_infinite.mp
    intro hf
    letI : Finite ι := hf
    letI : Fintype ι := Fintype.ofFinite ι
    letI : FiniteDimensional ℂ E := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
    exact Module.Finite.not_linearIndependent_of_infinite bInfinite bInfinite.orthonormal.linearIndependent
  letI : Countable ι := hCount
  letI : Infinite ι := hInf
  let e : ι ≃ ℕ := Classical.choice (inferInstance : Nonempty (ι ≃ ℕ))
  refine ⟨b.reindex e, u ∘ e.symm, eig ∘ e.symm, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [Function.comp_apply, b.reindex_apply] using hLift (e.symm i)
  · intro i
    simpa only [Function.comp_apply, b.reindex_apply] using hEig (e.symm i)
  · exact fun i => hLower (e.symm i)
  · ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, by simp⟩

/-- For the Fourier parametrization of a real Schrödinger fiber,
choose a common reference shift larger than the potential norm. All
fibers have complete signed spectra indexed by the same natural numbers. -/
theorem wannier_fourier_fiber_natural_spectral_data
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m)
    (V : lp (fun _ : Fin 3 → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ => ℂ) 2)
    (hV : V.IsSymmetric) (hmV : ‖V‖ < m) :
    let E := lp (fun _ : Fin 3 → ℤ => ℂ) 2
    let J := wannierPeriodicFreeInclusion k m hm
    let H := 1 - (m : ℂ) • J + V ∘L J
    (∀ u v : E, inner ℂ (H u) (J v) = inner ℂ (J u) (H v)) ∧
    ∃ B : E →L[ℂ] E, B ∘L ((-(m : ℂ)) • J - H) = 1 ∧
      ((-(m : ℂ)) • J - H) ∘L B = 1 ∧ IsCompactOperator (J ∘L B) ∧
      ∃ (b : HilbertBasis ℕ ℂ E) (u : ℕ → E) (eig : ℕ → ℝ),
        (∀ i, J (u i) = b i) ∧ (∀ i, H (u i) = (eig i : ℂ) • b i) ∧
        ∀ i, -‖V‖ ≤ eig i := by
  let E := lp (fun _ : Fin 3 → ℤ => ℂ) 2
  let J := wannierPeriodicFreeInclusion k m hm
  let H := 1 - (m : ℂ) • J + V ∘L J
  have hSym := (wannier_periodic_free_inclusion_properties k m hm).2.2.1
  refine ⟨?_, ?_⟩
  · intro u v
    change inner ℂ (u - (m : ℂ) • J u + V (J u)) (J v) =
      inner ℂ (J u) (v - (m : ℂ) • J v + V (J v))
    have hJinner : inner ℂ u (J v) = inner ℂ (J u) v := (hSym u v).symm
    have hVinner : inner ℂ (V (J u)) (J v) = inner ℂ (J u) (V (J v)) := hV (J u) (J v)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hJinner, hVinner]
  · obtain ⟨⟨B, hL, hR, hCompact⟩, ι, b, u, eig, hJ, hEig⟩ :=
      wannier_fourier_fiber_compact_resolvent_and_eigenbasis k m hm V hV hmV
    have hLower (i : ι) : -‖V‖ ≤ eig i := by
      have h := wannier_fourier_fiber_uniform_lower_bound k m hm V (u i)
      change -‖V‖ * ‖J (u i)‖^2 ≤ (inner ℂ (J (u i)) (H (u i))).re at h
      rw [hJ, hEig, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one] at h
      simpa using h
    let bInfinite : HilbertBasis (Fin 3 → ℤ) ℂ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ E)
    letI : Infinite (Fin 3 → ℤ) := Infinite.of_surjective (fun n : Fin 3 → ℤ => n 0)
      (fun n => ⟨fun _ => n, rfl⟩)
    obtain ⟨b', u', eig', hJ', hEig', hLower', _⟩ :=
      wannier_graph_eigenbasis_reindex_nat J H (-(m : ℂ)) B hL hCompact bInfinite b u eig hJ hEig (-‖V‖) hLower
    exact ⟨B, hL, hR, hCompact, b', u', eig', hJ', hEig', hLower'⟩

/-- For the periodic Schrödinger graph with a fixed Fermi level, the
common contour, its graph resolvent, and the positive constant occupied
rank follow from the spectral inputs. Localization is equivalent to
the vanishing of its three intrinsic occupied fluxes. -/
theorem wannier_periodic_schrodinger_fermi_gap_localization {ι : Type*}
    (μ : MeasureTheory.Measure (Fin 3 → unitInterval)) [MeasureTheory.IsFiniteMeasure μ]
    (V : (Fin 3 → ℝ) → ℂ) (hV : Continuous V)
    (L F : ℝ) (hLF : L < F) :
    let core := wannierPeriodicSchrodingerCore μ V hV
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let P := wannierSchrodingerMomentum core
    let H₀ := wannierSchrodingerHamiltonian core
    let H := wannierBlochGraphPolynomial J H₀ P
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hSym : ∀ (x : Fin 3 → ℝ) (u v : D), inner ℂ (A x u) (J v) = inner ℂ (J u) (A x v))
      (w : (Fin 3 → ℝ) → ℂ) (B : (Fin 3 → ℝ) → Lp ℂ 2 μ →L[ℂ] D)
      (hL : ∀ x, B x ∘L (w x • J - A x) = 1) (hR : ∀ x, (w x • J - A x) ∘L B x = 1)
      (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
      (b : (Fin 3 → ℝ) → HilbertBasis ι ℂ (Lp ℂ 2 μ)) (u : (Fin 3 → ℝ) → ι → D)
      (eig : (Fin 3 → ℝ) → ι → ℝ)
      (hLift : ∀ x i, J (u x i) = b x i)
      (hEig : ∀ x i, A x (u x i) = (eig x i : ℂ) • b x i)
      (hLower : ∀ x i, L ≤ eig x i) (hGap : ∀ x i, eig x i ≠ F)
      (x₀ : Fin 3 → ℝ) (hOccupied : ∃ i, eig x₀ i < F),
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ ∃ (C : (Fin 3 → ℝ) → Finset ι) (r : ℕ),
      (∀ x i, i ∈ C x ↔ eig x i < F) ∧ (∀ x, (C x).card = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  intro core D J P H₀ H A hSym w B hL hR hCompact b u eig hLift hEig hLower hGap x₀ hOccupied
  letI : CompleteSpace D :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℂ core)).isComplete.completeSpace_coe
  have hJ : Function.Injective J := wannier_graph_inclusion_injective_of_eigenbasis J
    (A x₀) (w x₀) ⟨B x₀, hL x₀, hR x₀⟩ (b x₀) (u x₀) (eig x₀) (hLift x₀) (hEig x₀)
  have hA : Continuous A := by
    have hC : Continuous H := continuous_iff_continuousAt.mpr fun z =>
      (wannier_bloch_graph_polynomial_analytic J H₀ P z).continuousAt
    exact hC.comp (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  obtain ⟨hRpos, hRes, C, r, hMem, hC, hRank⟩ :=
    wannier_fermi_gap_constant_occupied_cluster J A hA hJ hSym w B hL hR hCompact b u eig hLift hEig
      L F hLF hLower hGap x₀ hOccupied
  obtain ⟨_, ht, hLoc⟩ :=
    wannier_periodic_schrodinger_intrinsic_localization_criterion μ V hV
      (wannierGapCircleCenter (L - 1) F) hRpos hRes b u eig hLift hEig C hC hRank
  exact ⟨ht, C, r, hMem, hRank, hLoc⟩

/-- A real continuous cell potential gives a symmetric multiplication operator. -/
lemma real_cell_potential_symmetric (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V) :
    (wannierFourierPhysicalPotential (fun x => (V x : ℂ)) (Complex.continuous_ofReal.comp hV)).IsSymmetric := by
  let μ := wannierFourierCellMeasure
  let W := wannierFourierPhysicalPotential (fun x => (V x : ℂ)) (Complex.continuous_ofReal.comp hV)
  intro f g
  change inner ℂ (W f) g = inner ℂ f (W g)
  have hAE (u : Lp ℂ 2 μ) : W u =ᵐ[μ] fun x => (V (fun j => (x j : ℝ)) : ℂ) * u x := by
    let a : C(Fin 3 → unitInterval, ℂ) :=
      ⟨fun x => (V (fun j => (x j : ℝ)) : ℂ),
        (Complex.continuous_ofReal.comp hV).comp (continuous_pi fun j =>
          continuous_subtypeVal.comp (continuous_apply j))⟩
    have hMem : MemLp (fun x => a x * u x) 2 μ :=
      (Lp.memLp u).of_le_mul
        (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))
    exact MemLp.coeFn_toLp hMem
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hAE f, hAE g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Once the physical common graph and its Fourier resolvent
parametrization are identified, spectral symmetry, a compact reference
inverse, an eigenbasis on a common index, and the uniform lower bound
all follow. The Fermi assumptions refer directly to the physical fiber. -/
theorem wannier_real_cell_fermi_gap_localization_of_fourier_graph
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V)
    (T : Lp ℂ 2 wannierFourierCellMeasure ≃ₗᵢ[ℂ] WannierFiberCoefficients)
    (F : ℝ) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core) (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    let Vc := T.toContinuousLinearEquiv.conjContinuousAlgEquiv (wannierFourierPhysicalPotential V₀ hV₀)
    let m : ℝ := ‖Vc‖ + 1
    let Jf (k : Fin 3 → ℝ) := wannierPeriodicFreeInclusion k m (by dsimp [m]; positivity)
    let Af (k : Fin 3 → ℝ) := 1 - (m : ℂ) • Jf k + Vc ∘L Jf k
    let L := min (-‖Vc‖) (F - 1)
    ∀ (S : (Fin 3 → ℝ) → D ≃L[ℂ] WannierFiberCoefficients)
      (hJ : ∀ k v, T (J v) = Jf k (S k v))
      (hH : ∀ k v, T (A k v) = Af k (S k v))
      (hGap : ∀ k v, J v ≠ 0 → A k v ≠ (F : ℂ) • J v)
      (x₀ : Fin 3 → ℝ)
      (hOccupied : ∃ (e : ℝ) (v : D), e < F ∧ J v ≠ 0 ∧ A x₀ v = (e : ℂ) • J v),
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ ∃ r : ℕ,
      WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t := by
  intro μ V₀ hV₀ core D J H A Vc m Jf Af L S hJ hH hGap x₀ hOccupied
  have hm : 0 < m := by dsimp [m]; positivity
  have hmV : ‖Vc‖ < m := by dsimp [m]; linarith
  have hVsym : Vc.IsSymmetric := by
    intro f g
    let W := wannierFourierPhysicalPotential V₀ hV₀
    have hs := real_cell_potential_symmetric V hV
    change inner ℂ (T (W (T.symm f))) g = inner ℂ f (T (W (T.symm g)))
    have h₁ := T.inner_map_map (W (T.symm f)) (T.symm g)
    have h₂ := T.inner_map_map (T.symm f) (W (T.symm g))
    rw [T.apply_symm_apply] at h₁ h₂
    exact h₁.trans ((hs (T.symm f) (T.symm g)).trans h₂.symm)
  have hData (k : Fin 3 → ℝ) := wannier_fourier_fiber_natural_spectral_data k m hm Vc hVsym hmV
  have hSym (k : Fin 3 → ℝ) (u v : D) : inner ℂ (A k u) (J v) = inner ℂ (J u) (A k v) := by
    rw [← T.inner_map_map (A k u) (J v), ← T.inner_map_map (J u) (A k v)]
    rw [hH k u, hH k v, hJ k u, hJ k v]
    exact (hData k).1 (S k u) (S k v)
  have hPhys (k : Fin 3 → ℝ) :
      ∃ B : Lp ℂ 2 μ →L[ℂ] D, B ∘L ((-(m : ℂ)) • J - A k) = 1 ∧
        ((-(m : ℂ)) • J - A k) ∘L B = 1 ∧ IsCompactOperator (J ∘L B) ∧
        ∃ (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (u : ℕ → D) (eig : ℕ → ℝ),
          (∀ i, J (u i) = b i) ∧ (∀ i, A k (u i) = (eig i : ℂ) • b i) ∧ ∀ i, L ≤ eig i := by
    obtain ⟨Bk, hLk, hRk, hCk, bk, uk, ek, hLift, hEig, hLow⟩ := (hData k).2
    obtain ⟨⟨B, hL, hR, hC⟩, b, u, hLb, hEb⟩ :=
      wannier_graph_spectral_data_transport J (A k) (Jf k) (Af k) (S k) T (hJ k) (hH k)
        (-(m : ℂ)) Bk hLk hRk hCk bk uk ek hLift hEig
    exact ⟨B, hL, hR, hC, b, u, ek, hLb, hEb, fun i => (min_le_left _ _).trans (hLow i)⟩
  choose B hL hR hC b u eig hLift hEig hLow using hPhys
  have hFermi (k : Fin 3 → ℝ) (i : ℕ) : eig k i ≠ F := by
    intro he
    exact hGap k (u k i) (by rw [hLift]; exact (b k).orthonormal.ne_zero i) (by rw [hEig, he, hLift])
  have hInj : Function.Injective J := wannier_graph_inclusion_injective_of_eigenbasis J (A x₀)
    (-(m : ℂ)) ⟨B x₀, hL x₀, hR x₀⟩ (b x₀) (u x₀) (eig x₀) (hLift x₀) (hEig x₀)
  have hOcc : ∃ i, eig x₀ i < F := by
    obtain ⟨e, v, he, hv, hEv⟩ := hOccupied
    suffices he' : ∃ i, eig x₀ i = e by
      obtain ⟨i, hi⟩ := he'
      exact ⟨i, hi.symm ▸ he⟩
    by_contra! hAway
    obtain ⟨Bₑ, hBₑ, _⟩ := wannier_graph_invertible_off_complete_eigenvalues J (A x₀)
      hInj (hSym x₀) (-(m : ℂ)) (e : ℂ) (B x₀) (hL x₀) (hR x₀) (hC x₀)
      (b x₀) (u x₀) (eig x₀) (hLift x₀) (hEig x₀) (fun i h => hAway i (Complex.ofReal_injective h).symm)
    have hZero : ((e : ℂ) • J - A x₀) v = 0 := by
      change (e : ℂ) • J v - A x₀ v = 0
      rw [hEv, sub_self]
    have he₀ := DFunLike.congr_fun hBₑ v
    change Bₑ (((e : ℂ) • J - A x₀) v) = v at he₀
    rw [hZero, map_zero] at he₀
    exact hv (by rw [← he₀, map_zero])
  have hLF : L < F := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ht, _, r, _, _, hLoc⟩ := wannier_periodic_schrodinger_fermi_gap_localization μ V₀ hV₀
    L F hLF hSym (fun _ => -(m : ℂ)) B hL hR hC b u eig hLift hEig hLow hFermi x₀ hOcc
  exact ⟨ht, r, hLoc⟩

/-- Three-dimensional Fermi-band localization for the physical periodic
Schrödinger fiber with a real continuous potential. The spectral assumption
is that the fixed Fermi level has no fiber eigenvector and that the occupied
cluster is nonempty at one momentum. -/
theorem wannier_real_periodic_schrodinger_fermi_gap_localization
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V) (F : ℝ) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let W := wannierFourierPhysicalPotential V₀ hV₀
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core) (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hGap : ∀ k v, J v ≠ 0 → A k v ≠ (F : ℂ) • J v)
      (x₀ : Fin 3 → ℝ)
      (hOccupied : ∃ (e : ℝ) (v : D), e < F ∧ J v ≠ 0 ∧ A x₀ v = (e : ℂ) • J v),
    let L := min (-‖W‖) (F - 1)
    let c := wannierGapCircleCenter (L - 1) F
    let R := wannierGapCircleRadius (L - 1) F
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
    let t := {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
    IsOpen t ∧ ∃ r : ℕ,
      WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t := by
  intro μ V₀ hV₀ W core D J H A hGap x₀ hOccupied
  obtain ⟨e, hCoord⟩ := wannier_physical_fiber_resolvent_coordinates V₀ hV₀
  let Vc := e.toContinuousLinearEquiv.conjContinuousAlgEquiv W
  let m : ℝ := ‖Vc‖ + 1
  have hm : 0 < m := by dsimp [m]; positivity
  choose S hS using fun k => hCoord k m hm
  have hNorm : ‖Vc‖ = ‖W‖ := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro y
      change ‖e (W (e.symm y))‖ ≤ ‖W‖ * ‖y‖
      simpa only [e.norm_map, e.symm.norm_map] using W.le_opNorm (e.symm y)
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have he := Vc.le_opNorm (e x)
      change ‖e (W (e.symm (e x)))‖ ≤ ‖Vc‖ * ‖e x‖ at he
      simpa only [e.symm_apply_apply, e.norm_map] using he
  have hLoc := wannier_real_cell_fermi_gap_localization_of_fourier_graph V hV e F S
    (fun k v => (hS k v).1) (fun k v => (hS k v).2) hGap x₀ hOccupied
  let Lc := min (-‖Vc‖) (F - 1)
  let c := wannierGapCircleCenter (Lc - 1) F
  let R := wannierGapCircleRadius (Lc - 1) F
  let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
  let Q (z : Fin 3 → ℂ) := U z * wannierGraphRiesz J (H z) c R * Ring.inverse (U z)
  let t := {z | ∀ w ∈ sphere c R, WannierGraphInvertible (w • J - H z)}
  change IsOpen t ∧ ∃ r : ℕ,
    WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
      WannierHilbertThreeDimensionalLocalization (r + 1) Q t at hLoc
  simpa only [Q, t, c, R, Lc, hNorm] using hLoc

end Coelestis.SolidElectronic
