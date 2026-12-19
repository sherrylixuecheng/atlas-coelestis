import Coelestis.SolidElectronic.WannierCircleSeed
import Coelestis.SolidElectronic.WannierContinuousSeedLocalization
import Coelestis.SolidElectronic.WannierHermitianTwoBandStrip

/-!
# BS-10 · One-dimensional exponential localization for Hermitian two-band models

A trace-one idempotent matrix has a one-dimensional range. Descend its
real-axis family to the unit circle, construct a normalized continuous
seed, and pass its orbital components to the analytic Fourier construction.
For the Hermitian two-band Hamiltonian the gap supplies the strip projector
and its lower-band eigenvalue algebraically. Clipping the imaginary
coordinate gives the global continuous extension required by the Fourier
construction while preserving the projector on the strip.
-/

set_option autoImplicit false
open Set Matrix Filter
open scoped Matrix Matrix.Norms.Elementwise Topology BigOperators

namespace Coelestis.SolidElectronic

private theorem wannier_matrix_line {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (hM : M * M = M) (ht : M.trace = 1) :
    (∃ v : ι → ℂ, M *ᵥ v ≠ 0) ∧
    ∀ v w : ι → ℂ, M *ᵥ v = v → M *ᵥ w = w → v ≠ 0 → ∃ a : ℂ, w = a • v := by
  let L := M.mulVecLin
  have hT : LinearMap.trace ℂ (ι → ℂ) L = 1 := M.trace_mulVecLin_eq.trans ht
  have hL : IsIdempotentElem L := by
    change L * L = L
    apply LinearMap.ext
    intro v
    funext i
    change (M *ᵥ (M *ᵥ v)) i = (M *ᵥ v) i
    rw [Matrix.mulVec_mulVec, hM]
  have hr : Module.finrank ℂ (LinearMap.range L) = 1 := by
    have he := (LinearMap.IsIdempotentElem.isProj_range L hL).trace
    rw [hT] at he
    exact_mod_cast he.symm
  refine ⟨?_, ?_⟩
  · by_contra! h
    have hz : L = 0 := LinearMap.ext h
    simpa [hz] using hT
  · intro v w hv hw hn
    let V : LinearMap.range L := ⟨v, ⟨v, hv⟩⟩
    let W : LinearMap.range L := ⟨w, ⟨w, hw⟩⟩
    have hnV : V ≠ 0 := fun h => hn (congrArg Subtype.val h)
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hr hnV W
    exact ⟨c, (congrArg Subtype.val hc).symm⟩

theorem wannier_analytic_line_projector_localization {ι : Type*} [Fintype ι]
    (P : ℂ → Matrix ι ι ℂ) (d : ℝ) (hd : 0 < d)
    (hCont : ∀ i j, Continuous (fun z => P z i j))
    (hPer : Function.Periodic P (2 * Real.pi : ℂ))
    (hHol : ∀ i j z, |z.im| < d → DifferentiableAt ℂ (fun w => P w i j) z)
    (hIdem : ∀ x : ℝ, P x * P x = P x) (hTrace : ∀ x : ℝ, (P x).trace = 1) :
    ∃ g : ℂ → ι → ℂ, Function.Periodic g (2 * Real.pi : ℂ) ∧
      (∀ x : ℝ, P x *ᵥ g x = g x ∧ ∑ i, ‖g x i‖ ^ 2 = 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
        ‖wannierStripCoeff (fun z => g z i) n‖ ≤ M * Real.exp (-δ * |(n : ℝ)|) := by
  classical
  let A : Matrix ι ι ℂ →ₗ[ℂ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hA (X : Matrix ι ι ℂ) (v : ι → ℂ) : A X v = X *ᵥ v := rfl
  let Q (t : ℝ) := A (P (↑(t * (2 * Real.pi) : ℝ) : ℂ))
  have hQ : Continuous Q := A.continuous_of_finiteDimensional.comp
    ((continuous_matrix hCont).comp (by fun_prop))
  have hper : Function.Periodic Q 1 := by
    intro x
    have he : (↑((x + 1) * (2 * Real.pi) : ℝ) : ℂ) =
        (↑(x * (2 * Real.pi) : ℝ) : ℂ) + 2 * Real.pi := by push_cast; ring
    change A (P (↑((x + 1) * (2 * Real.pi) : ℝ) : ℂ)) = _
    rw [he, hPer]
  let C₁ : UnitAddCircle → ((ι → ℂ) →L[ℂ] (ι → ℂ)) := hper.lift
  have hc : Continuous C₁ := continuous_coinduced_dom.mpr hQ
  have hcoe (t : ℝ) : C₁ (t : UnitAddCircle) = Q t := hper.lift_coe t
  have hsurj : Function.Surjective (fun t : ℝ => (t : UnitAddCircle)) :=
    QuotientAddGroup.mk_surjective
  have hI (t : UnitAddCircle) (v : ι → ℂ) : C₁ t (C₁ t v) = C₁ t v := by
    obtain ⟨x,rfl⟩ := hsurj t
    rw [hcoe]
    simp only [Q, hA, Matrix.mulVec_mulVec, hIdem]
  have hNZ (t : UnitAddCircle) : ∃ v, C₁ t v ≠ 0 := by
    obtain ⟨x,rfl⟩ := hsurj t
    simpa only [hcoe, Q, hA] using
      (wannier_matrix_line _ (hIdem (x * (2 * Real.pi))) (hTrace (x * (2 * Real.pi)))).1
  have hLn (t : UnitAddCircle) (v w : ι → ℂ) (hv : C₁ t v = v) (hw : C₁ t w = w)
      (hn : v ≠ 0) : ∃ c : ℂ, w = c • v := by
    obtain ⟨x,rfl⟩ := hsurj t
    simp only [hcoe, Q, hA] at hv hw
    exact (wannier_matrix_line _ (hIdem (x * (2 * Real.pi)))
      (hTrace (x * (2 * Real.pi)))).2 v w hv hw hn
  obtain ⟨v,hv⟩ := wannier_circle_projector_unit_section 1 (by norm_num) C₁ hc hI hNZ hLn
  let u : ι → C(UnitAddTorus Unit, ℂ) := fun i =>
    ⟨fun t => v (t ()) i, (continuous_apply i).comp (v.continuous.comp (continuous_apply ()))⟩
  have hR (x : ℝ) : C₁ ((x / (2 * Real.pi) : ℝ) : UnitAddCircle) = A (P x) := by
    rw [hcoe]
    unfold Q
    rw [div_mul_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    (hper.isBounded_of_continuous (by norm_num : (1 : ℝ) ≠ 0) hQ)
  have hBound (x : ℝ) (w : ι → ℂ) : ‖P x *ᵥ w‖ ≤ max 1 B * ‖w‖ := by
    let t := x / (2 * Real.pi)
    have hQT : Q t = A (P x) := (hcoe t).symm.trans (hR x)
    have hnorm : ‖Q t‖ ≤ max 1 B := (hB _ ⟨t,rfl⟩).trans (le_max_right _ _)
    rw [← hA, ← hQT]
    exact ((Q t).le_opNorm w).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg w))
  apply wannier_continuous_seed_exponential P u d (max 1 B) hd
    (zero_lt_one.trans_le (le_max_left _ _)) hCont hPer hHol hIdem hBound
  · intro x
    exact (hv ((x / (2 * Real.pi) : ℝ) : UnitAddCircle)).2
  · intro x
    have he := (hv ((x / (2 * Real.pi) : ℝ) : UnitAddCircle)).1
    rwa [hR, hA] at he

/-- The isolated lower band of an entire periodic Hermitian two-band family
has a global normalized Bloch gauge with exponentially decaying Fourier coefficients. -/
theorem wannier_hermitian_two_band_exponential (a b : ℂ → ℂ)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hpa : Function.Periodic a (2 * Real.pi : ℂ)) (hpb : Function.Periodic b (2 * Real.pi : ℂ))
    (hReal : ∀ x : ℝ, (a x).im = 0)
    (hGap : ∀ x : ℝ, a x ≠ 0 ∨ b x ≠ 0) :
    ∃ g : ℂ → Fin 2 → ℂ, Function.Periodic g (2 * Real.pi : ℂ) ∧
      (∀ x : ℝ, (∑ i, ‖g x i‖ ^ 2) = 1 ∧
        twoBandCentered (a x) (b x) (wannierHermitianReflection b x) *ᵥ g x =
          (-Complex.sqrt (a x ^ 2 + b x * wannierHermitianReflection b x)) • g x) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
        ‖wannierStripCoeff (fun z => g z i) n‖ ≤ M * Real.exp (-δ * |(n : ℝ)|) := by
  let c := wannierHermitianReflection b
  let P (z : ℂ) := twoBandLowerProjector (a z) (b z) (c z)
  obtain ⟨hPer,d,hd,hStrip⟩ := wannier_hermitian_two_band_strip a b ha hb hpa hpb hReal hGap
  let T (z : ℂ) := (z.re : ℂ) + ((max (-d) (min d z.im) : ℝ) : ℂ) * Complex.I
  have hTc : Continuous T := by unfold T; fun_prop
  have hTim (z : ℂ) : (T z).im = max (-d) (min d z.im) := by
    simp [T, Complex.add_im, Complex.mul_im]
  have hTb (z : ℂ) : |(T z).im| ≤ d := by
    rw [hTim, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hTid (z : ℂ) (hz : |z.im| ≤ d) : T z = z := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hz
    apply Complex.ext
    · simp [T, Complex.add_re, Complex.mul_re]
    · rw [hTim, min_eq_right h₂, max_eq_right h₁]
  let R := P ∘ T
  have hRc (i j : Fin 2) : Continuous (fun z => R z i j) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((hStrip (T z) (hTb z)).2.2.2 i j).continuousAt.comp hTc.continuousAt
  have hRp : Function.Periodic R (2 * Real.pi : ℂ) := by
    intro z
    have hTp : T (z + 2 * Real.pi) = T z + 2 * Real.pi := by
      apply Complex.ext
      · simp [T, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im] <;> ring
      · simp [hTim, Complex.add_im, Complex.mul_im]
    change P (T (z + 2 * Real.pi)) = P (T z)
    rw [hTp]
    exact hPer (T z)
  have hRh (i j : Fin 2) (z : ℂ) (hz : |z.im| < d) :
      DifferentiableAt ℂ (fun w => R w i j) z := by
    apply ((hStrip z hz.le).2.2.2 i j).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds hz] with w hw
    change |w.im| < d at hw
    change P (T w) i j = P w i j
    rw [hTid w hw.le]
  have hr (x : ℝ) : |(x : ℂ).im| ≤ d := by simpa using hd.le
  have hRealR (x : ℝ) : R x = P x := by
    change P (T x) = P x
    rw [hTid _ (hr x)]
  obtain ⟨g,hg,hgx,δ,hδ,hdecay⟩ := wannier_analytic_line_projector_localization R d hd hRc hRp hRh
    (fun x => by rw [hRealR]; exact (hStrip x (hr x)).1)
    (fun x => by rw [hRealR]; exact (hStrip x (hr x)).2.1)
  refine ⟨g,hg,?_,δ,hδ,hdecay⟩
  intro x
  obtain ⟨hfix,hunit⟩ := hgx x
  rw [hRealR] at hfix
  refine ⟨hunit, ?_⟩
  conv_lhs => rw [← hfix]
  rw [Matrix.mulVec_mulVec, (hStrip x (hr x)).2.2.1, Matrix.smul_mulVec, hfix]

end Coelestis.SolidElectronic
