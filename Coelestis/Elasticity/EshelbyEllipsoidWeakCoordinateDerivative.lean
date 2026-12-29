import Coelestis.Elasticity.EshelbyEllipsoidWeakPoisson

/-!
# EA-14 · Weak coordinate differentiation through the ellipsoid interface

For a continuous field whose classical coordinate derivative exists on
each side, testing the derivative does not add an interface-supported
term. Along almost every coordinate line the interface contains at most
two points, so the tested product satisfies the one-dimensional
fundamental theorem off a countable set. This gives the integration by
parts step needed to turn the tested Navier equation into a stress-flux
identity for Eshelby's actual ellipsoidal displacement (1957),
DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Coelestis.Elasticity

private abbrev Cartesian := Fin 3 → ℝ

private theorem insertNth_affine (i : Fin 3) (q : Fin 2 → ℝ) (t : ℝ) :
    (i.insertNth t q : Cartesian) = i.insertNth 0 q + t • Pi.single i 1 := by
  rw [funext_iff, i.forall_iff_succAbove]
  constructor
  · simp
  · intro j
    simp

private theorem insertNth_hasDerivAt (i : Fin 3) (q : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => (i.insertNth s q : Cartesian)) (Pi.single i 1) t := by
  rw [show (fun s => (i.insertNth s q : Cartesian)) = fun s => i.insertNth 0 q + s • Pi.single i 1
    from funext (insertNth_affine i q)]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Cartesian)).const_add (i.insertNth 0 q)

private theorem insertNth_isometry (i : Fin 3) (q : Fin 2 → ℝ) :
    Isometry (fun t => (i.insertNth t q : Cartesian)) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [dist_eq_norm, insertNth_affine i q s, insertNth_affine i q t, add_sub_add_left_eq_sub,
    ← sub_smul, norm_smul, Pi.norm_single, norm_one, mul_one, ← dist_eq_norm]

private theorem confocal_interface_countable_on_line (a : Cartesian) (ha : ∀ i, 0 < a i)
    (i : Fin 3) (q : Fin 2 → ℝ) :
    {t : ℝ | eshelbyConfocalLevel a (i.insertNth t q) 0 = 1}.Countable := by
  let S := {t : ℝ | eshelbyConfocalLevel a (i.insertNth t q) 0 = 1}
  change S.Countable
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨t₀, ht₀⟩
  · rw [hEmpty]
    exact countable_empty
  have hLevel (t : ℝ) : eshelbyConfocalLevel a (i.insertNth t q) 0 =
      t ^ 2 / a i ^ 2 + ∑ j, q j ^ 2 / a (i.succAbove j) ^ 2 := by
    unfold eshelbyConfocalLevel
    rw [Fin.sum_univ_succAbove (fun j => (i.insertNth t q : Cartesian) j ^ 2 / (a j ^ 2 + 0)) i]
    simp
  refine (Set.Finite.countable (s := {t₀, -t₀}) (by simp)).mono ?_
  intro t ht
  change eshelbyConfocalLevel a (i.insertNth t q) 0 = 1 at ht
  change eshelbyConfocalLevel a (i.insertNth t₀ q) 0 = 1 at ht₀
  rw [hLevel] at ht ht₀
  have hEq : t ^ 2 / a i ^ 2 = t₀ ^ 2 / a i ^ 2 := by linarith
  have hSquares := (div_left_inj₀ (sq_pos_of_pos (ha i)).ne').mp hEq
  simpa only [mem_insert_iff, mem_singleton_iff] using (sq_eq_sq_iff_eq_or_eq_neg.mp hSquares)

private theorem integral_derivative_off_countable_zero (g j : ℝ → ℝ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hjc : HasCompactSupport j)
    (hj : Integrable j) (S : Set ℝ) (hS : S.Countable)
    (hDer : ∀ t ∉ S, HasDerivAt g (j t) t) :
    (∫ t, j t) = 0 := by
  obtain ⟨C, hC⟩ := (hgc.isCompact.union hjc.isCompact).isBounded.exists_norm_le
  let R : ℝ := max C 0 + 1
  have hRC : C < R := by dsimp only [R]; linarith [le_max_left C 0]
  have hR : 0 < R := by dsimp only [R]; linarith [le_max_right C 0]
  have hOutside (t : ℝ) (ht : t ≤ -R ∨ R ≤ t) : g t = 0 ∧ j t = 0 := by
    have hBig : C < ‖t‖ := by
      rw [Real.norm_eq_abs]
      rcases ht with ht | ht
      · exact hRC.trans_le ((by simpa only [neg_neg] using neg_le_neg ht : R ≤ -t).trans
          (neg_le_abs t))
      · exact hRC.trans_le (ht.trans (le_abs_self t))
    exact ⟨image_eq_zero_of_notMem_tsupport (fun hm => hBig.not_ge (hC t (Or.inl hm))),
      image_eq_zero_of_notMem_tsupport (fun hm => hBig.not_ge (hC t (Or.inr hm)))⟩
  have hSupp : Function.support j ⊆ Ioc (-R) R := by
    intro t ht
    refine ⟨?_, ?_⟩
    · exact lt_of_not_ge fun h => ht (hOutside t (Or.inl h)).2
    · exact le_of_not_gt fun h => ht (hOutside t (Or.inr h.le)).2
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hSupp,
    integral_eq_of_hasDerivAt_off_countable_of_le g j (by linarith) hS hg.continuousOn
      (fun t ht => hDer t ht.2) hj.intervalIntegrable,
    (hOutside R (Or.inr le_rfl)).1, (hOutside (-R) (Or.inl le_rfl)).1, sub_zero]

private theorem integral_piecewise_slice_derivative_zero (a : Cartesian) (ha : ∀ i, 0 < a i)
    (i : Fin 3) (g J : Cartesian → ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hJc : HasCompactSupport J) (hJ : Integrable J)
    (hDer : ∀ (q : Fin 2 → ℝ) (t : ℝ), eshelbyConfocalLevel a (i.insertNth t q) 0 ≠ 1 →
      HasDerivAt (fun s => g (i.insertNth s q)) (J (i.insertNth t q)) t) :
    (∫ x, J x) = 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have hMP : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have hProduct : Integrable (J ∘ e) ((volume : Measure ℝ).prod volume) :=
    (hMP.integrable_comp_emb e.measurableEmbedding).mpr hJ
  rw [← hMP.integral_comp e.measurableEmbedding J]
  change (∫ p, (J ∘ e) p ∂(volume : Measure ℝ).prod volume) = 0
  rw [integral_prod_symm _ hProduct]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hProduct.prod_left_ae] with q hLine
  change (∫ t, J (i.insertNth t q)) = 0
  have hEmb := (insertNth_isometry i q).isClosedEmbedding
  exact integral_derivative_off_countable_zero _ _
    (hg.comp (insertNth_isometry i q).continuous)
    (hgc.comp_isClosedEmbedding hEmb) (hJc.comp_isClosedEmbedding hEmb) hLine _
    (confocal_interface_countable_on_line a ha i q) (hDer q)

/-- A continuous field with phase-wise coordinate derivatives has no interface term in one weak derivative. -/
theorem eshelby_ellipsoid_piecewise_weak_coordinate_derivative (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (i : Fin 3) (f g φ : (Fin 3 → ℝ) → ℝ)
    (hf : Continuous f) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hg : Integrable (fun x => g x * φ x))
    (hDer : ∀ (q : Fin 2 → ℝ) (t : ℝ), (i.insertNth t q : Fin 3 → ℝ) ∈ tsupport φ →
      eshelbyConfocalLevel a (i.insertNth t q) 0 ≠ 1 →
      HasDerivAt (fun s => f (i.insertNth s q)) (g (i.insertNth t q)) t) :
    (∫ x, f x * fderiv ℝ φ x (Pi.single i 1)) = -(∫ x, g x * φ x) := by
  let e : Cartesian := Pi.single i 1
  let F (x : Cartesian) := f x * φ x
  let J (x : Cartesian) := f x * fderiv ℝ φ x e + g x * φ x
  have hF : Continuous F := hf.mul hφ.continuous
  have hFc : HasCompactSupport F := hφc.mul_left
  have hDc : HasCompactSupport (fun x => fderiv ℝ φ x e) := HasCompactSupport.fderiv_apply ℝ hφc e
  have hD : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hL : Integrable (fun x => f x * fderiv ℝ φ x e) :=
    (hf.mul hD).integrable_of_hasCompactSupport hDc.mul_left
  have hJc : HasCompactSupport J := hDc.mul_left.add hφc.mul_left
  have hJ : Integrable J := hL.add hg
  have h0 : (∫ x, J x) = 0 := by
    apply integral_piecewise_slice_derivative_zero a ha i F J hF hFc hJc hJ
    intro q t ht
    let x : Cartesian := i.insertNth t q
    have hPath : HasDerivAt (fun s => (i.insertNth s q : Cartesian)) e t :=
      insertNth_hasDerivAt i q t
    have hTest : HasDerivAt (fun s => φ (i.insertNth s q)) (fderiv ℝ φ x e) t :=
      (hφ.differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt t hPath
    by_cases hIn : x ∈ tsupport φ
    · simpa only [F, J, add_comm] using (hDer q t hIn ht).fun_mul hTest
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hIn
      have hφD : fderiv ℝ φ x e = 0 := by rw [fderiv_of_notMem_tsupport ℝ hIn, zero_apply]
      have hEv : (fun s => F (i.insertNth s q)) =ᶠ[𝓝 t] fun _ => 0 := by
        have hφEv := notMem_tsupport_iff_eventuallyEq.mp hIn
        filter_upwards [hPath.continuousAt.eventually hφEv] with s hs
        simp [F, show φ (i.insertNth s q) = 0 from hs]
      have hZero : J x = 0 := by simp [J, hφ0, hφD]
      rw [hZero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEv
  have h' : (∫ x, f x * fderiv ℝ φ x e) + (∫ x, g x * φ x) = 0 :=
    (integral_add hL hg).symm.trans h0
  exact eq_neg_of_add_eq_zero_left h'

end Coelestis.Elasticity
