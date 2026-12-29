import CoelestisShared.WannierL2BlochOperators
import CoelestisShared.WannierPeriodicFreeFiber
import Coelestis.SolidElectronic.WannierIntrinsicLocalization
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Coelestis.SolidElectronic.WannierCompactInverseEigenbasis

/-!
# BS-15 · Compact resolvents of Schrödinger graph fibers

Bounded perturbations preserve a compact graph resolvent wherever the
Neumann correction of the free inverse converges. We use the common
graph-domain formulation of the periodic Bloch fibers.

Reference: Brouder et al., Phys. Rev. Lett. 98 (2007), 046402,
doi:10.1103/PhysRevLett.98.046402, for the isolated-band Bloch formulation.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Set Module.End
open scoped Classical InnerProduct

namespace Coelestis.SolidElectronic

/-- A bounded perturbation of a graph fiber has a compact ambient
resolvent once its norm times the reference resolvent norm is below one. -/
theorem wannier_graph_compact_resolvent_bounded_perturbation
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (J G : D →L[ℂ] E) (B₀ : E →L[ℂ] D) (V : E →L[ℂ] E)
    (hLeft : B₀ ∘L G = 1) (hRight : G ∘L B₀ = 1)
    (hCompact : IsCompactOperator (J ∘L B₀))
    (hSmall : ‖V‖ * ‖J ∘L B₀‖ < 1) :
    ∃ B : E →L[ℂ] D, B ∘L (G - V ∘L J) = 1 ∧
      (G - V ∘L J) ∘L B = 1 ∧ IsCompactOperator (J ∘L B) := by
  let R₀ := J ∘L B₀
  let C := 1 - V * R₀
  have hC : IsUnit C :=
    (Units.oneSub (V * R₀) ((norm_mul_le V R₀).trans_lt hSmall)).isUnit
  let I := Ring.inverse C
  let B := B₀ ∘L I
  have hCorr : C = (G - V ∘L J) ∘L B₀ := by
    simp only [C, R₀, ContinuousLinearMap.sub_comp, hRight, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  have hG : C ∘L G = G - V ∘L J := by
    rw [hCorr, ContinuousLinearMap.comp_assoc, hLeft]
    ext x
    rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · change (B₀ ∘L I) ∘L (G - V ∘L J) = 1
    rw [← hG, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc I C]
    have hIC : I ∘L C = 1 := Ring.inverse_mul_cancel C hC
    rw [hIC, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hLeft]
  · change (G - V ∘L J) ∘L (B₀ ∘L I) = 1
    rw [← ContinuousLinearMap.comp_assoc, ← hCorr]
    exact Ring.mul_inverse_cancel C hC
  · change IsCompactOperator (J ∘L (B₀ ∘L I))
    rw [← ContinuousLinearMap.comp_assoc]
    exact hCompact.comp_clm I

/-- A compact resolvent at one real reference point provides a complete
real eigenbasis of the graph fiber. The eigenvectors lift to the original
common domain. -/
theorem wannier_compact_graph_resolvent_real_eigenbasis
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (hJ : Function.Injective J)
    (hSym : ∀ u v, inner ℂ (H u) (J v) = inner ℂ (J u) (H v))
    (w : ℝ) (B : E →L[ℂ] D)
    (hL : B ∘L ((w : ℂ) • J - H) = 1) (hR : ((w : ℂ) • J - H) ∘L B = 1)
    (hCompact : IsCompactOperator (J ∘L B)) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ),
      (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := by
  let A := (w : ℂ) • J - H
  let R := J ∘L B
  have hRight (x : E) : A (B x) = x := DFunLike.congr_fun hR x
  have hInj : Function.Injective R :=
    hJ.comp (Function.LeftInverse.injective hRight)
  have hRSym : R.IsSymmetric := by
    intro x y
    change inner ℂ (J (B x)) y = inner ℂ x (J (B y))
    calc
      _ = inner ℂ (J (B x)) (A (B y)) := by rw [hRight]
      _ = inner ℂ (A (B x)) (J (B y)) := by
        change inner ℂ (J (B x)) ((w : ℂ) • J (B y) - H (B y)) =
          inner ℂ ((w : ℂ) • J (B x) - H (B x)) (J (B y))
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, hSym]
      _ = _ := by rw [hRight]
  obtain ⟨ι, b, ν, hν, hDiag⟩ :=
    wannier_compact_injective_symmetric_eigenbasis R hCompact hRSym hInj
  let u (i : ι) := ((ν i : ℂ)⁻¹) • B (b i)
  have hνC (i : ι) : (ν i : ℂ) ≠ 0 := by exact_mod_cast hν i
  have hLift (i : ι) : J (u i) = b i := by
    change J (((ν i : ℂ)⁻¹) • B (b i)) = b i
    rw [map_smul, show J (B (b i)) = (ν i : ℂ) • b i from hDiag i,
      smul_smul, inv_mul_cancel₀ (hνC i), one_smul]
  refine ⟨ι, b, u, fun i => w - (ν i)⁻¹, hLift, fun i => ?_⟩
  have hAu : A (u i) = ((ν i : ℂ)⁻¹) • b i := by
    dsimp only [u]
    rw [map_smul, hRight]
  change (w : ℂ) • J (u i) - H (u i) = ((ν i : ℂ)⁻¹) • b i at hAu
  rw [hLift] at hAu
  rw [Complex.ofReal_sub, Complex.ofReal_inv, sub_smul]
  rw [← hAu]
  abel

/-- A diagonal Fourier multiplier whose entries vanish outside finite
sets at each positive threshold is compact in operator norm. -/
theorem wannier_fourier_diagonal_compact {ι : Type*}
    (a : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (ha : ∀ i, ‖a i‖ ≤ M)
    (hTail : ∀ ε : ℝ, 0 < ε → Set.Finite {i | ε ≤ ‖a i‖}) :
    IsCompactOperator (wannierFourierDiagonal a M hM ha) := by
  let E := lp (fun _ : ι => ℂ) 2
  let T : E →L[ℂ] E := wannierFourierDiagonal a M hM ha
  let K : Set (E →L[ℂ] E) := {S | IsCompactOperator S}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator
  change T ∈ K
  rw [← hK.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let F := (hTail (ε / 2) (by positivity)).toFinset
  let R (i : ι) : E →L[ℂ] E :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i).comp (a i •
      lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i)
  let S := ∑ i ∈ F, R i
  have hR (i : ι) : IsCompactOperator (R i) :=
    (isCompactOperator_of_locallyCompactSpace_dom (a i •
      lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i)).clm_comp
        (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i)
  have hSum (G : Finset ι) : IsCompactOperator ((∑ i ∈ G, R i : E →L[ℂ] E)) := by
    induction G using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, FunLike.coe_zero]
      exact isCompactOperator_zero
    | insert i G hi ih =>
      rw [Finset.sum_insert hi]
      exact (hR i).add ih
  refine ⟨S, hSum F, ?_⟩
  have hS (f : E) (j : ι) : S f j = if j ∈ F then a j * f j else 0 := by
    have hRapply (i : ι) : R i f = lp.single 2 i (a i * f i) := rfl
    have hEval (i : ι) : R i f j = (Pi.single i (a i * f i) : ι → ℂ) j := by
      rw [hRapply, lp.coeFn_single]
    change ((∑ i ∈ F, R i) f) j = _
    rw [ContinuousLinearMap.sum_apply, lp.coeFn_sum]
    simp only [Finset.sum_apply, hEval, Finset.sum_pi_single]
  rw [dist_eq_norm]
  have hCtrl (f : E) (i : ι) : ‖((T - S) f) i‖ ≤ ‖(((ε / 2 : ℝ) : ℂ) • f : E) i‖ := by
    change ‖((T - S) f) i‖ ≤ ‖(((ε / 2 : ℝ) : ℂ) • f : E) i‖
    rw [ContinuousLinearMap.sub_apply, lp.coeFn_sub, Pi.sub_apply, hS]
    change ‖a i * f i - (if i ∈ F then a i * f i else 0)‖ ≤ ‖((ε / 2 : ℝ) : ℂ) * f i‖
    split_ifs with hi
    · rw [sub_self, norm_zero]
      exact norm_nonneg _
    · simp only [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ε / 2)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (lt_of_not_ge (fun h => hi ((hTail (ε / 2) (by positivity)).mem_toFinset.mpr h))).le
  apply lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ ε / 2) ?_) (by linarith)
  intro f
  have hh : ‖(T - S) f‖ ≤ ‖(((ε / 2 : ℝ) : ℂ) • f : E)‖ :=
    lp.norm_mono (by norm_num) (hCtrl f)
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ε / 2)] using hh

private lemma periodicFreeEnergy_finite_sublevel (k : Fin 3 → ℝ) (L : ℝ) (hL : 0 ≤ L) :
    Set.Finite {n : Fin 3 → ℤ | wannierPeriodicFreeEnergy k n ≤ L} := by
  let N (j : Fin 3) : ℤ := ⌈(Real.sqrt L + |k j|) / (2 * Real.pi)⌉
  refine (Set.Finite.pi' fun j => Set.finite_Icc (-N j) (N j)).subset ?_
  intro n hn
  intro j
  have hsq : (2 * Real.pi * (n j : ℝ) + k j)^2 ≤ L :=
    (Finset.single_le_sum (fun i _ => sq_nonneg (2 * Real.pi * (n i : ℝ) + k i))
      (Finset.mem_univ j)).trans hn
  have habs : |2 * Real.pi * (n j : ℝ) + k j| ≤ Real.sqrt L := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt hL]
    exact hsq
  have htri := abs_sub (2 * Real.pi * (n j : ℝ) + k j) (k j)
  rw [add_sub_cancel_right, abs_mul, abs_of_pos Real.two_pi_pos] at htri
  have hN : |(n j : ℝ)| ≤ (N j : ℝ) :=
    ((le_div_iff₀ Real.two_pi_pos).mpr (by linarith)).trans (Int.le_ceil _)
  have hh := abs_le.mp hN
  exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

/-- The concrete free inclusion has compact Fourier tails, is
injective and symmetric, and has norm at most the inverse shift. -/
theorem wannier_periodic_free_inclusion_properties
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m) :
    let J := wannierPeriodicFreeInclusion k m hm
    IsCompactOperator J ∧ Function.Injective J ∧ J.IsSymmetric ∧ ‖J‖ ≤ m⁻¹ := by
  let J := wannierPeriodicFreeInclusion k m hm
  let E := lp (fun _ : Fin 3 → ℤ => ℂ) 2
  let a (n : Fin 3 → ℤ) : ℝ := (m + wannierPeriodicFreeEnergy k n)⁻¹
  have hPos (n : Fin 3 → ℤ) : 0 < a n :=
    inv_pos.mpr (hm.trans_le (le_add_of_nonneg_right (WannierPeriodicFreeFiber.energy_nonneg k n)))
  have hEval (f : E) (n : Fin 3 → ℤ) : J f n = (a n : ℂ) * f n :=
    wannier_fourier_diagonal_apply _ _ _ _ f n
  have hCompact : IsCompactOperator J := by
    apply wannier_fourier_diagonal_compact
    intro ε hε
    apply (periodicFreeEnergy_finite_sublevel k ε⁻¹ (inv_nonneg.mpr hε.le)).subset
    intro n hn
    change ε ≤ ‖(a n : ℂ)‖ at hn
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hPos n)] at hn
    have hD : 0 < m + wannierPeriodicFreeEnergy k n := by
      linarith [WannierPeriodicFreeFiber.energy_nonneg k n]
    have hh : m + wannierPeriodicFreeEnergy k n ≤ ε⁻¹ :=
      (inv_le_inv₀ (inv_pos.mpr hε) hD).mp (by simpa only [inv_inv] using hn)
    change wannierPeriodicFreeEnergy k n ≤ ε⁻¹
    linarith
  have hInj : Function.Injective J := by
    intro f g he
    apply lp.ext
    funext n
    have ha : (a n : ℂ) ≠ 0 := by exact_mod_cast (hPos n).ne'
    apply mul_left_cancel₀ ha
    rw [← hEval, ← hEval, he]
  have hSym : J.IsSymmetric := by
    intro f g
    change inner ℂ (J f) g = inner ℂ f (J g)
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    rw [hEval, hEval, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  refine ⟨hCompact, hInj, hSym, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le) ?_⟩
  intro f
  change ‖J f‖ ≤ m⁻¹ * ‖f‖
  have hCmp : ‖J f‖ ≤ ‖((m⁻¹ : ℝ) : ℂ) • f‖ := by
    apply lp.norm_mono (by norm_num)
    intro n
    change ‖J f n‖ ≤ ‖((m⁻¹ : ℝ) : ℂ) * f n‖
    simp only [hEval, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hm)]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using WannierPeriodicFreeFiber.weight_bound k m hm n) (norm_nonneg _)
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)] using hCmp

/-- At each real momentum, the free diagonal graph fiber plus a bounded
symmetric perturbation has a compact resolvent and a complete eigenbasis.
The domain is parametrized by the reference free resolvent. -/
theorem wannier_fourier_fiber_compact_resolvent_and_eigenbasis
    (k : Fin 3 → ℝ) (m : ℝ) (hm : 0 < m)
    (V : lp (fun _ : Fin 3 → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 3 → ℤ => ℂ) 2)
    (hV : V.IsSymmetric) (hmV : ‖V‖ < m) :
    let J := wannierPeriodicFreeInclusion k m hm
    let H := 1 - (m : ℂ) • J + V ∘L J
    (∃ B, B ∘L ((-((m : ℝ) : ℂ)) • J - H) = 1 ∧ ((-((m : ℝ) : ℂ)) • J - H) ∘L B = 1 ∧
      IsCompactOperator (J ∘L B)) ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (lp (fun _ : Fin 3 → ℤ => ℂ) 2))
      (u : ι → lp (fun _ : Fin 3 → ℤ => ℂ) 2) (eig : ι → ℝ),
      (∀ i, J (u i) = b i) ∧ ∀ i, H (u i) = (eig i : ℂ) • b i := by
  let E := lp (fun _ : Fin 3 → ℤ => ℂ) 2
  let J := wannierPeriodicFreeInclusion k m hm
  let H := 1 - (m : ℂ) • J + V ∘L J
  obtain ⟨hC, hInj, hSym, hNorm⟩ := wannier_periodic_free_inclusion_properties k m hm
  have hSmall : ‖V‖ * ‖J ∘L (-(1 : E →L[ℂ] E))‖ < 1 := by
    have hS : J ∘L (-(1 : E →L[ℂ] E)) = -J := by ext x; simp
    rw [hS, norm_neg]
    exact (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)).trans_lt
      (by simpa [div_eq_mul_inv] using (div_lt_one hm).mpr hmV)
  have hNeg : (-(1 : E →L[ℂ] E)) ∘L (-(1 : E →L[ℂ] E)) = 1 := by
    ext x
    simp
  have hC' : IsCompactOperator (J ∘L (-(1 : E →L[ℂ] E))) := hC.comp_clm _
  obtain ⟨B, hL, hR, hCompact⟩ := wannier_graph_compact_resolvent_bounded_perturbation
    J (-(1 : E →L[ℂ] E)) (-(1 : E →L[ℂ] E)) V hNeg hNeg hC' hSmall
  have hG : ((-m : ℂ) • J - H) = -(1 : E →L[ℂ] E) - V ∘L J := by
    dsimp only [H]
    have he : ((-m : ℂ) • J) = -((m : ℂ) • J) := by
      first
      | exact neg_smul (m : ℂ) J
      | simpa only [Complex.ofReal_neg] using neg_smul (m : ℂ) J
    rw [he]
    abel
  have hL' : B ∘L ((-m : ℂ) • J - H) = 1 := by rw [hG]; exact hL
  have hR' : ((-m : ℂ) • J - H) ∘L B = 1 := by rw [hG]; exact hR
  have hHSym (u v : E) : inner ℂ (H u) (J v) = inner ℂ (J u) (H v) := by
    change inner ℂ (u - (m : ℂ) • J u + V (J u)) (J v) =
      inner ℂ (J u) (v - (m : ℂ) • J v + V (J v))
    have hJinner : inner ℂ u (J v) = inner ℂ (J u) v := (hSym u v).symm
    have hVinner : inner ℂ (V (J u)) (J v) = inner ℂ (J u) (V (J v)) := hV (J u) (J v)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hJinner, hVinner]
  exact ⟨⟨B, hL', hR', hCompact⟩,
    wannier_compact_graph_resolvent_real_eigenbasis J H hInj hHSym (-m) B
      (by simpa only [Complex.ofReal_neg] using hL') (by simpa only [Complex.ofReal_neg] using hR') hCompact⟩

/-- A continuous graph equivalence and a unitary equivalence of the
ambient spaces transport the compact reference resolvent and the full
lifted eigenbasis of a Fourier realization to the physical domain. -/
theorem wannier_graph_spectral_data_transport
    {D D' E E' ι : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup D'] [NormedSpace ℂ D']
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    (J H : D →L[ℂ] E) (J' H' : D' →L[ℂ] E')
    (S : D ≃L[ℂ] D') (T : E ≃ₗᵢ[ℂ] E')
    (hJ : ∀ v, T (J v) = J' (S v)) (hH : ∀ v, T (H v) = H' (S v))
    (w : ℂ) (B' : E' →L[ℂ] D')
    (hL' : B' ∘L (w • J' - H') = 1) (hR' : (w • J' - H') ∘L B' = 1)
    (hCompact : IsCompactOperator (J' ∘L B'))
    (b' : HilbertBasis ι ℂ E') (u' : ι → D') (eig : ι → ℝ)
    (hLift : ∀ i, J' (u' i) = b' i) (hEig : ∀ i, H' (u' i) = (eig i : ℂ) • b' i) :
    (∃ B : E →L[ℂ] D, B ∘L (w • J - H) = 1 ∧
      (w • J - H) ∘L B = 1 ∧ IsCompactOperator (J ∘L B)) ∧
    ∃ (b : HilbertBasis ι ℂ E) (u : ι → D), (∀ i, J (u i) = b i) ∧
      ∀ i, H (u i) = (eig i : ℂ) • b i := by
  let G := w • J - H
  let G' := w • J' - H'
  let t := T.toContinuousLinearEquiv
  let B := S.symm.toContinuousLinearMap ∘L (B' ∘L t.toContinuousLinearMap)
  have hG (v : D) : T (G v) = G' (S v) := by
    change T (w • J v - H v) = w • J' (S v) - H' (S v)
    rw [map_sub, map_smul, hJ, hH]
  have hL (v : D') : B' (G' v) = v := DFunLike.congr_fun hL' v
  have hR (f : E') : G' (B' f) = f := DFunLike.congr_fun hR' f
  have hB (f : E) : S (B f) = B' (T f) := S.apply_symm_apply (B' (T f))
  have hPhysL : B ∘L G = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    apply S.injective
    change S (B (G v)) = S v
    rw [hB, hG, hL]
  have hPhysR : G ∘L B = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply T.injective
    change T (G (B f)) = T f
    rw [hG, hB, hR]
  have hEq : J ∘L B = t.symm.toContinuousLinearMap ∘L
      ((J' ∘L B') ∘L t.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro f
    apply T.injective
    change T (J (B f)) = T (T.symm (J' (B' (T f))))
    rw [hJ, hB, T.apply_symm_apply]
  have hPhysCompact : IsCompactOperator (J ∘L B) := by
    rw [hEq]
    exact (hCompact.comp_clm t.toContinuousLinearMap).clm_comp t.symm.toContinuousLinearMap
  let b : HilbertBasis ι ℂ E := HilbertBasis.ofRepr (T.trans b'.repr)
  let u (i : ι) := S.symm (u' i)
  have hBasis (i : ι) : b i = T.symm (b' i) := rfl
  refine ⟨⟨B, hPhysL, hPhysR, hPhysCompact⟩, b, u, ?_, ?_⟩
  · intro i
    apply T.injective
    rw [hJ, hBasis, T.apply_symm_apply]
    change J' (S (S.symm (u' i))) = b' i
    rw [S.apply_symm_apply, hLift]
  · intro i
    apply T.injective
    rw [hH, map_smul, hBasis, T.apply_symm_apply]
    change H' (S (S.symm (u' i))) = (eig i : ℂ) • b' i
    rw [S.apply_symm_apply, hEig]

/-- A compact reference resolvent makes every point with trivial graph
eigenspace a bounded graph resolvent point. This applies pointwise to
each point of a contour that avoids graph eigenvalues. -/
theorem wannier_graph_invertible_of_compact_reference_and_no_eigenvector
    {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (w z : ℂ) (B : E →L[ℂ] D)
    (hL : B ∘L (w • J - H) = 1) (hR : (w • J - H) ∘L B = 1)
    (hCompact : IsCompactOperator (J ∘L B))
    (hNo : ∀ v : D, H v = z • J v → v = 0) :
    WannierGraphInvertible (z • J - H) := by
  let G := w • J - H
  let F := z • J - H
  let K := (w - z) • (J ∘L B)
  let C := 1 - K
  have hB (x : E) : G (B x) = x := DFunLike.congr_fun hR x
  have hCorr : C = F ∘L B := by
    apply ContinuousLinearMap.ext
    intro x
    have he := hB x
    change w • J (B x) - H (B x) = x at he
    change x - (w - z) • J (B x) = z • J (B x) - H (B x)
    calc
      _ = (w • J (B x) - H (B x)) - (w - z) • J (B x) :=
        congrArg (fun y => y - (w - z) • J (B x)) he.symm
      _ = _ := by rw [sub_smul]; abel
  have hK : IsCompactOperator K := hCompact.smul (w - z)
  have hUnit : IsUnit C := by
    rcases hK.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0) with hEig | hRes
    · obtain ⟨x, hx, hn⟩ := hEig.exists_hasEigenvector
      rw [mem_genEigenspace_one] at hx
      change K x = (1 : ℂ) • x at hx
      have hx' : K x = x := by simpa only [one_smul] using hx
      have hZero : F (B x) = 0 := by
        rw [← ContinuousLinearMap.comp_apply, ← hCorr]
        change x - K x = 0
        rw [hx', sub_self]
      have hBu : B x = 0 := hNo (B x) (sub_eq_zero.mp hZero).symm
      exact (hn (by simpa only [hBu, map_zero] using (hB x).symm)).elim
    · rw [spectrum.mem_resolventSet_iff, map_one] at hRes
      exact hRes
  let I := Ring.inverse C
  have hF : C ∘L G = F := by
    rw [hCorr, ContinuousLinearMap.comp_assoc, hL]
    ext x
    rfl
  refine ⟨B ∘L I, ?_, ?_⟩
  · change (B ∘L I) ∘L F = 1
    rw [← hF, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc I C]
    have hi : I ∘L C = 1 := Ring.inverse_mul_cancel C hUnit
    rw [hi, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hL]
  · change F ∘L (B ∘L I) = 1
    rw [← ContinuousLinearMap.comp_assoc, ← hCorr]
    exact Ring.mul_inverse_cancel C hUnit

/-- Avoiding the complete list of real fiber eigenvalues suffices for
bounded graph invertibility at any complex parameter. -/
theorem wannier_graph_invertible_off_complete_eigenvalues
    {D E ι : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J H : D →L[ℂ] E) (hJ : Function.Injective J)
    (hSym : ∀ u v, inner ℂ (H u) (J v) = inner ℂ (J u) (H v))
    (w z : ℂ) (B : E →L[ℂ] D)
    (hL : B ∘L (w • J - H) = 1) (hR : (w • J - H) ∘L B = 1)
    (hCompact : IsCompactOperator (J ∘L B))
    (b : HilbertBasis ι ℂ E) (u : ι → D) (eig : ι → ℝ)
    (hLift : ∀ i, J (u i) = b i) (hEig : ∀ i, H (u i) = (eig i : ℂ) • b i)
    (hAvoid : ∀ i, z ≠ (eig i : ℂ)) :
    WannierGraphInvertible (z • J - H) := by
  apply wannier_graph_invertible_of_compact_reference_and_no_eigenvector J H w z B hL hR hCompact
  intro v hv
  have hOrth (i : ι) : inner ℂ (b i) (J v) = 0 := by
    have he := hSym (u i) v
    rw [hEig i, hLift i, hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at he
    have hSub : ((eig i : ℂ) - z) * inner ℂ (b i) (J v) = 0 := by
      rw [sub_mul, he, sub_self]
    exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr (hAvoid i).symm)
  apply hJ
  rw [map_zero]
  apply b.repr.injective
  apply lp.ext
  funext i
  simp only [b.repr_apply_apply, hOrth, inner_zero_right]

end Coelestis.SolidElectronic
