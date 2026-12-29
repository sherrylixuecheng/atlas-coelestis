import Coelestis.SolidElectronic.WannierCompositePhysicalLocalization
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Compactness.Paracompact

/-!
# BS-15 · Periodic gap selection for a composite Schrödinger cluster

A cut is in the gap at a given spectral ordinal if it is no eigenvalue
and the span of eigenvectors strictly below it has the prescribed dimension.
For a compact-resolvent fiber, the cuts at one ordinal form a convex set and
every admissible constant cut remains admissible locally. Reciprocal graph
covariance makes these sets descend to the Brillouin torus. A partition of
unity there supplies continuous periodic cuts at the two prescribed ordinals.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
*Exponential Localization of Wannier Functions in Insulators*, Phys. Rev. Lett.
98 (2007), 046402, p. 3, doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set Metric Filter MeasureTheory
open scoped Classical InnerProduct Topology

/-- A basis-independent lower spectral subspace of a graph fiber. -/
def wannierBelowFiber {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J A : D →L[ℂ] E) (cut : ℝ) : Submodule ℂ E :=
  Submodule.span ℂ {f | ∃ (d : ℝ) (v : D), d < cut ∧ J v = f ∧ A v = (d : ℂ) • J v}

/-- The cut is no eigenvalue and the lower spectral subspace has the given
dimension. For the lower-bounded compact-resolvent fibers below, this is
the number of lower eigenvalues counting multiplicity. -/
def WannierOrdinalGap {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J A : D →L[ℂ] E) (n : ℕ) (cut : ℝ) : Prop :=
  (∀ v, J v ≠ 0 → A v ≠ (cut : ℂ) • J v) ∧
    Module.finrank ℂ (wannierBelowFiber J A cut) = n

/-- Convex admissible sets with locally admissible constants and reciprocal
periods have a continuous periodic selection. The partition of unity is
taken on the Brillouin torus. -/
theorem wannier_periodic_convex_gap_selection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : (ι → ℝ) → Set ℝ) (hConvex : ∀ x, Convex ℝ (G x))
    (hPeriod : ∀ j, Function.Periodic G (Pi.single j (2 * Real.pi)))
    (hLocal : ∀ x, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ G y) :
    ∃ f : (ι → ℝ) → ℝ, Continuous f ∧
      (∀ j, Function.Periodic f (Pi.single j (2 * Real.pi))) ∧ ∀ x, f x ∈ G x := by
  let p : ℝ := 2 * Real.pi
  letI : Fact (0 < p) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  let K := ι → AddCircle p
  let q (x : (ι → ℝ)) : K := fun j => (x j : AddCircle p)
  have hSurj₀ : Function.Surjective (fun t : ℝ => (t : AddCircle p)) :=
    QuotientAddGroup.mk_surjective
  have hSurj : Function.Surjective q := by
    intro z
    choose x hx using fun j => hSurj₀ (z j)
    exact ⟨x, funext hx⟩
  have hOpen : IsOpenMap q :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => hSurj₀)
  have hContinuous : Continuous q := Continuous.piMap (fun _ => AddCircle.continuous_mk' p)
  have hSame (x y : (ι → ℝ)) (hxy : q x = q y) : G x = G y := by
    have hDiff (j : ι) : ∃ n : ℤ, n • p = y j - x j := by
      apply (AddCircle.coe_eq_zero_iff p).mp
      rw [AddCircle.coe_sub, show (y j : AddCircle p) = (x j : AddCircle p) from
        (congrFun hxy j).symm, sub_self]
    choose n hn using hDiff
    let a (j : ι) : (ι → ℝ) := Pi.single j p
    have hVec : y = x + ∑ j, n j • a j := by
      funext i
      have hSum : (∑ j, n j • a j) i = n i • p := by
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp [a]
        · intro j _ hji
          simp [a, Pi.single_eq_of_ne hji.symm]
        · simp
      change y i = x i + (∑ j, n j • a j) i
      rw [hSum, hn]
      abel
    have hShift (s : Finset ι) : Function.Periodic G (∑ j ∈ s, n j • a j) := by
      induction s using Finset.induction_on with
      | empty => intro x; simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj]
        exact ((hPeriod j).zsmul (n j)).add_period ih
    exact ((hShift Finset.univ) x).symm.trans (congrArg G hVec.symm)
  let S (z : K) : Set ℝ := {d | ∃ x : (ι → ℝ), q x = z ∧ d ∈ G x}
  have hS (x : (ι → ℝ)) : S (q x) = G x := by
    ext d
    constructor
    · rintro ⟨y, hy, hd⟩
      rwa [hSame y x hy] at hd
    · exact fun hd => ⟨x, rfl, hd⟩
  have hFiber (z : K) : Convex ℝ (S z) := by
    obtain ⟨x, rfl⟩ := hSurj z
    rw [hS]
    exact hConvex x
  have hNear (z : K) : ∃ c : ℝ, ∀ᶠ w in 𝓝 z, c ∈ S w := by
    obtain ⟨x, rfl⟩ := hSurj z
    obtain ⟨c, hc⟩ := hLocal x
    refine ⟨c, Filter.mem_of_superset (hOpen.image_mem_nhds hc) ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, rfl, hy⟩
  obtain ⟨f, hf⟩ := exists_continuous_forall_mem_convex_of_local_const hFiber hNear
  refine ⟨f ∘ q, f.continuous.comp hContinuous, fun j x => ?_, fun x => ?_⟩
  · change f (q (x + Pi.single j p)) = f (q x)
    congr 1
    funext i
    by_cases hi : i = j
    · subst i
      simpa only [q, Pi.add_apply, Pi.single_eq_same] using AddCircle.coe_add_period p (x j)
    · simp [q, Pi.single_eq_of_ne hi]
  · show f (q x) ∈ G x
    rw [← hS]
    exact hf (q x)

private abbrev RealMomentum := Fin 3 → ℝ

private lemma below_eq_basis_span {D E ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J A : D →L[ℂ] E)
    (hSym : ∀ u v, inner ℂ (A u) (J v) = inner ℂ (J u) (A v))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hJ : ∀ i, J (u i) = b i) (hEig : ∀ i, A (u i) = (eig i : ℂ) • b i)
    (c : ℝ) (C : Finset ι) (hC : ∀ i, i ∈ C ↔ eig i < c) :
    wannierBelowFiber J A c = Submodule.span ℂ (range (fun i : C => b i)) := by
  let W := Submodule.span ℂ (range (fun i : C => b i))
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hClosed : IsClosed (W : Set E) := Submodule.isClosed_of_finiteDimensional W
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨d, v, hd, rfl, hv⟩
    have hLimit := b.hasSum_repr (J v)
    apply hClosed.mem_of_tendsto hLimit
    apply Eventually.of_forall
    intro F
    apply W.sum_mem
    intro i _
    by_cases hi : i ∈ C
    · exact W.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · have hdi : d ≠ eig i := fun he => hi ((hC i).mpr (he ▸ hd))
      have hPair := hSym (u i) v
      rw [hJ, hEig, hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hPair
      have hMul : ((eig i : ℂ) - (d : ℂ)) * inner ℂ (b i) (J v) = 0 := by
        rw [sub_mul, hPair, sub_self]
      have hz := (mul_eq_zero.mp hMul).resolve_left
        (sub_ne_zero.mpr (fun he => hdi (Complex.ofReal_injective he).symm))
      rw [b.repr_apply_apply, hz, zero_smul]
      exact W.zero_mem
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨eig i, u i, (hC i).mp i.property, hJ i, by rw [hEig, hJ]⟩

private lemma gap_ordinal_covariant {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J A A' : D →L[ℂ] E) (S : D ≃L[ℂ] D) (T : E ≃L[ℂ] E)
    (hJ : ∀ v, J (S v) = T (J v)) (hA : ∀ v, A' (S v) = T (A v))
    (n : ℕ) (c : ℝ) :
    WannierOrdinalGap J A' n c ↔ WannierOrdinalGap J A n c := by
  have hCarry (v : D) (d : ℝ) : A' (S v) = (d : ℂ) • J (S v) ↔ A v = (d : ℂ) • J v := by
    rw [hA, hJ, ← map_smul]
    exact T.injective.eq_iff
  have hMap : (wannierBelowFiber J A c).map T.toLinearEquiv.toLinearMap =
      wannierBelowFiber J A' c := by
    rw [wannierBelowFiber, Submodule.map_span, wannierBelowFiber]
    congr 1
    ext f
    constructor
    · rintro ⟨_, ⟨d, v, hd, rfl, he⟩, rfl⟩
      exact ⟨d, S v, hd, hJ v, (hCarry v d).mpr he⟩
    · rintro ⟨d, v, hd, rfl, he⟩
      obtain ⟨u, rfl⟩ := S.surjective v
      exact ⟨J u, ⟨d, u, hd, rfl, (hCarry u d).mp he⟩, (hJ u).symm⟩
  have hRank : Module.finrank ℂ (wannierBelowFiber J A' c) =
      Module.finrank ℂ (wannierBelowFiber J A c) := by
    rw [← hMap]
    exact (Submodule.equivMapOfInjective _ T.injective _).finrank_eq.symm
  have hNo :
      (∀ v, J v ≠ 0 → A' v ≠ (c : ℂ) • J v) ↔
        (∀ v, J v ≠ 0 → A v ≠ (c : ℂ) • J v) := by
    constructor
    · intro h v hn he
      apply h (S v) _ ((hCarry v c).mpr he)
      rw [hJ]
      exact fun hz => hn (T.injective (hz.trans (map_zero T).symm))
    · intro h v hn he
      obtain ⟨u, rfl⟩ := S.surjective v
      apply h u _ ((hCarry u c).mp he)
      exact fun hz => hn (by rw [hJ, hz, map_zero])
  unfold WannierOrdinalGap
  rw [hRank, hNo]

private lemma no_eigenvalue_of_invertible {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J A : D →L[ℂ] E) (c : ℝ) (h : WannierGraphInvertible ((c : ℂ) • J - A))
    (v : D) (hv : J v ≠ 0) : A v ≠ (c : ℂ) • J v := by
  intro he
  obtain ⟨B, hL, _⟩ := h
  have hz : ((c : ℂ) • J - A) v = 0 := by
    change (c : ℂ) • J v - A v = 0
    rw [he, sub_self]
  have hBack := DFunLike.congr_fun hL v
  change B (((c : ℂ) • J - A) v) = v at hBack
  rw [hz, map_zero] at hBack
  exact hv (by rw [← hBack, map_zero])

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

/-- With complete compact-resolvent spectral data, an ordinal gap at a point
persists locally with the very same constant cut. The admissible cuts at
each point are convex. -/
theorem wannier_ordinal_gap_geometry {D E ι X : Type*} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (A : X → D →L[ℂ] E) (hA : Continuous A)
    (hInj : Function.Injective J)
    (hSym : ∀ x u v, inner ℂ (A x u) (J v) = inner ℂ (J u) (A x v))
    (w : ℂ) (B : X → E →L[ℂ] D)
    (hL : ∀ x, B x ∘L (w • J - A x) = 1)
    (hR : ∀ x, (w • J - A x) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : X → HilbertBasis ι ℂ E) (u : X → ι → D) (eig : X → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i) (hEig : ∀ x i, A x (u x i) = (eig x i : ℂ) • b x i)
    (L : ℝ) (hLower : ∀ x i, L ≤ eig x i) :
    let C (x : X) (c : ℝ) := (wannier_fermi_occupied_finite J (A x) w (B x) (hL x) (hCompact x)
      (b x) (u x) (eig x) (hJ x) (hEig x) L c (hLower x)).toFinset
    (∀ x c, Module.finrank ℂ (wannierBelowFiber J (A x) c) = (C x c).card) ∧
    (∀ x n, Convex ℝ {c | WannierOrdinalGap J (A x) n c}) ∧
    (∀ x n c, WannierOrdinalGap J (A x) n c → ∀ᶠ y in 𝓝 x, WannierOrdinalGap J (A y) n c) := by
  intro C
  have hMem (x : X) (c : ℝ) (i : ι) : i ∈ C x c ↔ eig x i < c :=
    Set.Finite.mem_toFinset _
  have hSpan (x : X) (c : ℝ) := below_eq_basis_span J (A x) (hSym x)
    (b x) (u x) (eig x) (hJ x) (hEig x) c (C x c) (hMem x c)
  have hCount (x : X) (c : ℝ) :
      Module.finrank ℂ (wannierBelowFiber J (A x) c) = (C x c).card := by
    rw [hSpan]
    have hOrtho : Orthonormal ℂ (fun i : C x c => b x i) :=
      (b x).orthonormal.comp Subtype.val Subtype.val_injective
    exact (finrank_span_eq_card hOrtho.linearIndependent).trans (Fintype.card_coe (C x c))
  have hGapIff (x : X) (n : ℕ) (c : ℝ) :
      WannierOrdinalGap J (A x) n c ↔ (∀ i, eig x i ≠ c) ∧ (C x c).card = n := by
    unfold WannierOrdinalGap
    rw [hCount]
    constructor
    · rintro ⟨hn, hc⟩
      refine ⟨fun i he => hn (u x i) ?_ ?_, hc⟩
      · rw [hJ]
        exact (b x).orthonormal.ne_zero i
      · rw [hEig, hJ, he]
    · rintro ⟨hn, hc⟩
      have hInv := wannier_graph_invertible_off_complete_eigenvalues J (A x) hInj (hSym x)
        w (c : ℂ) (B x) (hL x) (hR x) (hCompact x)
        (b x) (u x) (eig x) (hJ x) (hEig x) (fun i he => hn i (Complex.ofReal_injective he).symm)
      exact ⟨no_eigenvalue_of_invertible J (A x) c hInv, hc⟩
  refine ⟨hCount, ?_, ?_⟩
  · intro x n
    apply convex_iff_ordConnected.mpr
    constructor
    intro a ha b' hb c hc
    have ha' := (hGapIff x n a).mp ha
    have hb' := (hGapIff x n b').mp hb
    have hSub₁ : C x a ⊆ C x c := fun i hi =>
      (hMem x c i).mpr (((hMem x a i).mp hi).trans_le hc.1)
    have hSub₂ : C x c ⊆ C x b' := fun i hi =>
      (hMem x b' i).mpr (((hMem x c i).mp hi).trans_le hc.2)
    have hEq : C x a = C x b' := Finset.eq_of_subset_of_card_le (hSub₁.trans hSub₂)
      (by rw [ha'.2, hb'.2])
    apply (hGapIff x n c).mpr
    constructor
    · intro i he
      have hlt : eig x i < b' := lt_of_le_of_ne (he.symm ▸ hc.2) (hb'.1 i)
      have hInside : i ∈ C x a := by rw [hEq]; exact (hMem x b' i).mpr hlt
      exact (not_lt_of_ge hc.1) (he ▸ (hMem x a i).mp hInside)
    · have h₁ := Finset.card_le_card hSub₁
      have h₂ := Finset.card_le_card hSub₂
      omega
  · intro x n c hGap
    let F := min L (c - 1)
    have hFC : F < c := (min_le_right _ _).trans_lt (by linarith)
    let a := F - 1
    let ctr := wannierGapCircleCenter a c
    let rad := wannierGapCircleRadius a c
    have hac : a < c := by dsimp [a]; linarith
    obtain ⟨hPos, hRes, _⟩ :=
      wannier_fermi_gap_fixed_contour J (fun _ : Unit => A x) hInj (fun _ => hSym x)
        (fun _ => w) (fun _ => B x) (fun _ => hL x) (fun _ => hR x) (fun _ => hCompact x)
        (fun _ => b x) (fun _ => u x) (fun _ => eig x) (fun _ => hJ x) (fun _ => hEig x)
        F c hFC (fun _ i => (min_le_left _ _).trans (hLower x i))
        (fun _ => ((hGapIff x n c).mp hGap).1)
    obtain ⟨hOpen, hAnalytic⟩ := wannier_graph_riesz_analytic J ctr hPos
    let O := {M : D →L[ℂ] E | ∀ z ∈ sphere ctr rad, WannierGraphInvertible (z • J - M)}
    have hAx : A x ∈ O := hRes ()
    have hNear : ∀ᶠ y in 𝓝 x, A y ∈ O := hA.continuousAt (hOpen.mem_nhds hAx)
    have hSelect (y : X) (i : ι) : i ∈ C y c ↔ (eig y i : ℂ) ∈ ball ctr rad := by
      rw [hMem, (wannier_gap_circle_real_axis a c (eig y i) hac).1]
      have hlt : a < eig y i := (sub_lt_self F (by norm_num)).trans_le
        ((min_le_left _ _).trans (hLower y i))
      exact (and_iff_right hlt).symm
    let P (y : X) := wannierGraphRiesz J (A y) ctr rad
    have hCont : ContinuousAt P x :=
      (hAnalytic (A x) hAx).continuousAt.comp hA.continuousAt
    have hClose : ∀ᶠ y in 𝓝 x, P y ∈ ball (P x) 1 :=
      hCont (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
    have hData (y : X) (hy : A y ∈ O) := wannier_graph_riesz_hilbert_eigencluster J (A y)
      ctr hPos hy (b y) (u y) (eig y) (hJ y) (hEig y) (C y c) (hSelect y)
    filter_upwards [hNear, hClose] with y hy hNearP
    have hd : ‖P y - P x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hNearP
    have he : ‖P x - P y‖ < 1 := by rwa [norm_sub_rev]
    have hxData := hData x hAx
    have hyData := hData y hy
    letI : FiniteDimensional ℂ (P x).toLinearMap.range := by
      rw [hxData.2.2.1]
      exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    letI : FiniteDimensional ℂ (P y).toLinearMap.range := by
      rw [hyData.2.2.1]
      exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h₁ := close_projections_rank_le (P y) (P x) hyData.1 hd
    have h₂ := close_projections_rank_le (P x) (P y) hxData.1 he
    have hOn : (c : ℂ) ∈ sphere ctr rad :=
      (wannier_gap_circle_real_axis a c c hac).2.mpr (Or.inr rfl)
    refine ⟨no_eigenvalue_of_invertible J (A y) c (hy _ hOn), ?_⟩
    exact (hCount y c).trans (hyData.2.2.2.symm.trans
      ((le_antisymm h₁ h₂).trans (hxData.2.2.2.trans ((hCount x c).symm.trans hGap.2))))

/-- A block of consecutive bands isolated at each real momentum by cuts at
two fixed ordinals has the intrinsic three-dimensional Wannier localization
criterion. Arbitrary pointwise cuts suffice. The two threshold functions and
the common positive cluster rank are obtained in the proof. -/
theorem wannier_real_periodic_schrodinger_ordinal_cluster_localization
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hIsolated : ∀ x, (∃ c, WannierOrdinalGap J (A x) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (A x) n₂ c)),
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ)
      (Q : (Fin 3 → ℂ) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (t : Set (Fin 3 → ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ j, Function.Periodic α (Pi.single j (2 * Real.pi))) ∧
      (∀ j, Function.Periodic β (Pi.single j (2 * Real.pi))) ∧
      (∀ x, WannierOrdinalGap J (A x) n₁ (α x) ∧ WannierOrdinalGap J (A x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        Module.finrank ℂ (Q z).toLinearMap.range = r + 1) ∧
      (WannierHilbertThreeFaceFluxZero (fun q => Q (wannierGappedMomentum q)) ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q t) := by
  intro μ V₀ hV₀ core D J H A hIsolated U
  let x₀ : RealMomentum := 0
  letI : CompleteSpace D :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℂ core)).isComplete.completeSpace_coe
  obtain ⟨e, hCoord⟩ := wannier_physical_fiber_resolvent_coordinates V₀ hV₀
  let W := wannierFourierPhysicalPotential V₀ hV₀
  let Vc := e.toContinuousLinearEquiv.conjContinuousAlgEquiv W
  let m : ℝ := ‖Vc‖ + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hmV : ‖Vc‖ < m := by dsimp [m]; linarith
  let Jf (k : RealMomentum) := wannierPeriodicFreeInclusion k m hm
  let Af (k : RealMomentum) := 1 - (m : ℂ) • Jf k + Vc ∘L Jf k
  choose S hS using fun k => hCoord k m hm
  have hJ (k : RealMomentum) (v : D) : e (J v) = Jf k (S k v) := (hS k v).1
  have hH (k : RealMomentum) (v : D) : e (A k v) = Af k (S k v) := (hS k v).2
  have hVsym : Vc.IsSymmetric := by
    intro f g
    have hs := real_cell_potential_symmetric V hV
    change inner ℂ (e (W (e.symm f))) g = inner ℂ f (e (W (e.symm g)))
    have h₁ := e.inner_map_map (W (e.symm f)) (e.symm g)
    have h₂ := e.inner_map_map (e.symm f) (W (e.symm g))
    rw [e.apply_symm_apply] at h₁ h₂
    exact h₁.trans ((hs (e.symm f) (e.symm g)).trans h₂.symm)
  have hData (k : RealMomentum) := wannier_fourier_fiber_natural_spectral_data k m hm Vc hVsym hmV
  have hSym (k : RealMomentum) (v w : D) : inner ℂ (A k v) (J w) = inner ℂ (J v) (A k w) := by
    rw [← e.inner_map_map (A k v) (J w), ← e.inner_map_map (J v) (A k w)]
    rw [hH k v, hJ k w, hJ k v, hH k w]
    exact (hData k).1 (S k v) (S k w)
  have hPhys (k : RealMomentum) :
      ∃ B : Lp ℂ 2 μ →L[ℂ] D, B ∘L ((-(m : ℂ)) • J - A k) = 1 ∧
        ((-(m : ℂ)) • J - A k) ∘L B = 1 ∧ IsCompactOperator (J ∘L B) ∧
        ∃ (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (u : ℕ → D) (eig : ℕ → ℝ),
          (∀ i, J (u i) = b i) ∧ (∀ i, A k (u i) = (eig i : ℂ) • b i) ∧
          ∀ i, -‖Vc‖ ≤ eig i := by
    obtain ⟨Bk, hLk, hRk, hCk, bk, uk, ek, hLift, hEig, hLow⟩ := (hData k).2
    obtain ⟨⟨B, hL, hR, hC⟩, b, u, hLb, hEb⟩ :=
      wannier_graph_spectral_data_transport J (A k) (Jf k) (Af k) (S k) e (hJ k) (hH k)
        (-(m : ℂ)) Bk hLk hRk hCk bk uk ek hLift hEig
    exact ⟨B, hL, hR, hC, b, u, ek, hLb, hEb, hLow⟩
  choose B hL hR hC b u eig hLift hEig hLow using hPhys
  have hInj : Function.Injective J := wannier_graph_inclusion_injective_of_eigenbasis J (A x₀)
    (-(m : ℂ)) ⟨B x₀, hL x₀, hR x₀⟩ (b x₀) (u x₀) (eig x₀) (hLift x₀) (hEig x₀)
  have hAnalytic : ∀ z, AnalyticAt ℂ H z :=
    wannier_bloch_graph_polynomial_analytic J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core)
  have hCont : Continuous A :=
    (continuous_iff_continuousAt.mpr fun z => (hAnalytic z).continuousAt).comp
      (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  let P := wannierSchrodingerMomentum core
  let H₀ := wannierSchrodingerHamiltonian core
  let T := wannierCellBlochTranslation μ wannierUnitCubeCoordinates
  have hCore (k : Fin 3) : wannierSchrodingerShift k (2 * Real.pi) (T k) '' core = core :=
    wannier_periodic_schrodinger_core_shift μ V₀ hV₀ k
  choose Sshift hSshift using fun k => wannier_schrodinger_shift_closure core k (2 * Real.pi) (T k) (hCore k)
  have hInc (k : Fin 3) (v : D) : J (Sshift k v) = T k (J v) :=
    congrArg Prod.fst (hSshift k v)
  have hP (k j : Fin 3) (v : D) : P j (Sshift k v) = T k
      (P j v - if j = k then (2 * (Real.pi : ℂ)) • J v else 0) := by
    have he := congrArg (fun y : WannierSchrodingerGraph (Lp ℂ 2 μ) => y.2.1 j) (hSshift k v)
    change P j (Sshift k v) = T k (P j v - (if j = k then (2 * (Real.pi : ℂ)) else 0) • J v) at he
    split_ifs at he ⊢ <;> simpa only [zero_smul] using he
  have hH₀ (k : Fin 3) (v : D) : H₀ (Sshift k v) = T k
      (H₀ v - (4 * (Real.pi : ℂ)) • P k v + (2 * (Real.pi : ℂ))^2 • J v) := by
    have he := congrArg (fun y : WannierSchrodingerGraph (Lp ℂ 2 μ) => y.2.2) (hSshift k v)
    change H₀ (Sshift k v) = T k
      (H₀ v - (2 * (2 * (Real.pi : ℂ))) • P k v + (2 * (Real.pi : ℂ))^2 • J v) at he
    rw [show (2 : ℂ) * (2 * (Real.pi : ℂ)) = 4 * (Real.pi : ℂ) by ring] at he
    exact he
  let G (n : ℕ) (x : RealMomentum) : Set ℝ := {c | WannierOrdinalGap J (A x) n c}
  have hPeriodic (n : ℕ) (j : Fin 3) : Function.Periodic (G n) (Pi.single j (2 * Real.pi)) := by
    intro x
    let y := x + Pi.single j (2 * Real.pi)
    let z : Fin 3 → ℂ := fun i => (x i : ℂ)
    have hShift : Function.update z j (z j + 2 * Real.pi) = fun i => (y i : ℂ) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [z, y, Complex.ofReal_add, Complex.ofReal_mul]
      · simp [z, y, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    have hCov (v : D) : A y (Sshift j v) = T j (A x v) := by
      change H (fun i => (y i : ℂ)) (Sshift j v) = T j (H z v)
      rw [← hShift]
      exact wannier_bloch_graph_polynomial_covariant J H₀ P Sshift T hInc hP hH₀ z j v
    ext c
    exact gap_ordinal_covariant J (A x) (A y) (Sshift j) (T j) (hInc j) hCov n c
  obtain ⟨hCount, hConvex, hStable⟩ :=
    wannier_ordinal_gap_geometry J A hCont hInj hSym (-(m : ℂ)) B hL hR hC
      b u eig hLift hEig (-‖Vc‖) hLow
  obtain ⟨α, hα, hαper, hαGap⟩ := wannier_periodic_convex_gap_selection (G n₁)
    (fun x => hConvex x n₁) (hPeriodic n₁) (fun x => by
      obtain ⟨c, hc⟩ := (hIsolated x).1
      exact ⟨c, hStable x n₁ c hc⟩)
  obtain ⟨β, hβ, hβper, hβGap⟩ := wannier_periodic_convex_gap_selection (G n₂)
    (fun x => hConvex x n₂) (hPeriodic n₂) (fun x => by
      obtain ⟨c, hc⟩ := (hIsolated x).2
      exact ⟨c, hStable x n₂ c hc⟩)
  let C (x : RealMomentum) (c : ℝ) :=
    (wannier_fermi_occupied_finite J (A x) (-(m : ℂ)) (B x) (hL x) (hC x)
      (b x) (u x) (eig x) (hLift x) (hEig x) (-‖Vc‖) c (hLow x)).toFinset
  have hMem (x : RealMomentum) (c : ℝ) (i : ℕ) : i ∈ C x c ↔ eig x i < c :=
    Set.Finite.mem_toFinset _
  have hCardα (x : RealMomentum) : (C x (α x)).card = n₁ :=
    (hCount x (α x)).symm.trans (hαGap x).2
  have hCardβ (x : RealMomentum) : (C x (β x)).card = n₂ :=
    (hCount x (β x)).symm.trans (hβGap x).2
  have hOrder (x : RealMomentum) : α x < β x := by
    by_contra! h
    have hSub : C x (β x) ⊆ C x (α x) := fun i hi => (hMem x (α x) i).mpr
      (((hMem x (β x) i).mp hi).trans_le h)
    have hCard := Finset.card_le_card hSub
    rw [hCardα, hCardβ] at hCard
    exact (not_le_of_gt hn) hCard
  have hGap : ∀ x v, J v ≠ 0 →
      A x v ≠ (α x : ℂ) • J v ∧ A x v ≠ (β x : ℂ) • J v :=
    fun x v hv => ⟨(hαGap x).1 v hv, (hβGap x).1 v hv⟩
  have hOccupied : ∃ (d : ℝ) (v : D), α x₀ < d ∧ d < β x₀ ∧
      J v ≠ 0 ∧ A x₀ v = (d : ℂ) • J v := by
    have hNotSub : ¬ C x₀ (β x₀) ⊆ C x₀ (α x₀) := by
      intro hs
      have hh := Finset.card_le_card hs
      rw [hCardα, hCardβ] at hh
      exact (not_le_of_gt hn) hh
    obtain ⟨i, hβi, hαi⟩ := Finset.not_subset.mp hNotSub
    have hne : J (u x₀ i) ≠ 0 := by rw [hLift]; exact (b x₀).orthonormal.ne_zero i
    have hN : eig x₀ i ≠ α x₀ := by
      intro he
      exact (hGap x₀ (u x₀ i) hne).1 (by rw [hEig, hLift, he])
    refine ⟨eig x₀ i, u x₀ i, ?_, (hMem x₀ (β x₀) i).mp hβi, hne, by rw [hEig, hLift]⟩
    exact lt_of_le_of_ne (le_of_not_gt fun h => hαi ((hMem x₀ (α x₀) i).mpr h)) hN.symm
  obtain ⟨r, Q, t, ht, hQ, hPer, hReal, hRank, hLoc⟩ :=
    wannier_real_periodic_schrodinger_composite_localization V hV α β hα hβ
      hαper hβper hOrder x₀ hGap hOccupied
  exact ⟨α, β, r, Q, t, hα, hβ, hαper, hβper, fun x => ⟨hαGap x, hβGap x, hOrder x⟩,
    ht, hQ, hPer, hReal, hRank, hLoc⟩

end Coelestis.SolidElectronic
