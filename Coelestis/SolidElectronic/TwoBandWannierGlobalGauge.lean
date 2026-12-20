import Coelestis.SolidElectronic.TwoBandGappedProjector
import Coelestis.SolidElectronic.WannierStripOverlap
import Coelestis.SolidElectronic.WannierStripDecay

/-!
# BS-10 · A global complex gauge for a real symmetric two-band model

The strip-to-exponential-decay step follows Kohn's one-dimensional Wannier
localization argument (1959), DOI `10.1103/PhysRev.115.809`, under the explicit
entire-periodic two-band hypotheses below.

The two real columns of the lower projector combine with a relative factor
of i. The squared norm of this combination is the trace of the real
projector, so it equals one even if either column vanishes somewhere.
A positive discriminant on the real axis extends to a positive-real-part
strip by compact periodicity. Contour shifting gives exponentially
decaying Wannier coefficients of this gauge. The model assumes entire
periodic entries and real symmetry on the real axis.
-/

set_option autoImplicit false
open Matrix Complex Set
open scoped ComplexOrder

namespace Coelestis.SolidElectronic

/-- A fixed complex linear combination of real-projector columns. -/
noncomputable def twoBandWannierGauge (P : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : ℂ :=
  P i 0 + I * P i 1

private theorem twoBandWannierGauge_mulVec (P : Matrix (Fin 2) (Fin 2) ℂ)
    (h : P * P = P) : P *ᵥ twoBandWannierGauge P = twoBandWannierGauge P := by
  have hform : twoBandWannierGauge P = P *ᵥ ![1, I] := by
    funext i
    simp [twoBandWannierGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hform, Matrix.mulVec_mulVec, h]

/-- Real symmetry and trace one normalize the complex two-column gauge. -/
theorem twoBand_wannier_gauge_unit (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hIdem : P * P = P) (hTrace : P.trace = 1)
    (hSym : ∀ i j, P i j = P j i) (hReal : ∀ i j, (P i j).im = 0) :
    ∑ i, ‖twoBandWannierGauge P i‖ ^ 2 = 1 := by
  have hd (j : Fin 2) := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A j j).re) hIdem
  have ht := congrArg Complex.re hTrace
  have hs := congrArg Complex.re (hSym 0 1)
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at ht
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re, hReal,
    mul_zero, sub_zero] at hd
  simp only [twoBandWannierGauge, Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, hReal, zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero]
  nlinarith [hd 0, hd 1, congrArg (fun x : ℝ => x ^ 2) hs]

/-- A global unit eigenstate with exponentially localized Wannier coefficients
for entire periodic real symmetric two-band Bloch Hamiltonians. -/
theorem twoBand_wannier_global_exponential (a b : ℂ → ℂ)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hpa : Function.Periodic a (2 * Real.pi : ℂ)) (hpb : Function.Periodic b (2 * Real.pi : ℂ))
    (hReal : ∀ x : ℝ, (a x).im = 0 ∧ (b x).im = 0)
    (hGap : ∀ x : ℝ, 0 < (a x ^ 2 + b x * b x).re) :
    let u := fun z => twoBandWannierGauge (twoBandLowerProjector (a z) (b z) (b z))
    (∀ x : ℝ, (∑ i, ‖u x i‖ ^ 2 = 1) ∧
      (twoBandCentered (a x) (b x) (b x)) *ᵥ u x =
        (-Complex.sqrt (a x ^ 2 + b x * b x)) • u x) ∧
    ∃ d : ℝ, 0 < d ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
      ‖wannierStripCoeff (fun z => u z i) n‖ ≤ M * Real.exp (-d * |(n : ℝ)|) := by
  let Δ := fun z => a z ^ 2 + b z * b z
  let P := fun z => twoBandLowerProjector (a z) (b z) (b z)
  let u := fun z => twoBandWannierGauge (P z)
  have hΔp : Function.Periodic Δ ((2 * Real.pi : ℝ) : ℂ) := by
    intro z
    push_cast
    simp only [Δ, hpa z, hpb z]
  obtain ⟨d, δ, hd, hδ, hStrip⟩ :=
    wannier_overlap_uniform_strip Δ (2 * Real.pi) (by positivity)
      ((ha.continuous.pow 2).add (hb.continuous.mul hb.continuous)) hΔp hGap
  refine ⟨?_, d, hd, ?_⟩
  · intro x
    obtain ⟨hIdem, hTrace, hEig⟩ := twoBand_lower_projector (a x) (b x) (b x) (hGap x)
    have hs : ∀ i j, P x i j = P x j i := by
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    have hΔr : (Δ x).im = 0 := by
      simp [Δ, pow_two, Complex.add_im, Complex.mul_im, (hReal x).1, (hReal x).2]
    have hsqrt : Complex.sqrt (Δ x) = (Real.sqrt (Δ x).re : ℂ) := by
      exact Complex.sqrt_of_nonneg
        ((RCLike.nonneg_iff_exists_ofReal).mpr ⟨(Δ x).re, (hGap x).le,
          Complex.ext (by simp) (by simpa [hΔr])⟩)
    have hr : ∀ i j, (P x i j).im = 0 := by
      intro i j
      have hr' : (Complex.sqrt (a x ^ 2 + b x * b x)).im = 0 := by
        change (Complex.sqrt (Δ x)).im = 0
        rw [hsqrt, Complex.ofReal_im]
      fin_cases i <;> fin_cases j <;>
        simp [P, twoBandLowerProjector, Complex.div_im, Complex.add_im,
          Complex.sub_im, Complex.neg_im, hr', (hReal x).1, (hReal x).2]
    refine ⟨twoBand_wannier_gauge_unit (P x) hIdem hTrace hs hr, ?_⟩
    let v : Fin 2 → ℂ := ![1, I]
    have hv : u x = P x *ᵥ v := by
      funext i
      simp [u, v, twoBandWannierGauge, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    change twoBandCentered (a x) (b x) (b x) *ᵥ u x =
      (-Complex.sqrt (a x ^ 2 + b x * b x)) • u x
    rw [hv, Matrix.mulVec_mulVec, hEig, Matrix.smul_mulVec]
  · intro i
    let f := fun z => u z i
    have hp : Function.Periodic f (2 * Real.pi : ℂ) := by
      intro z
      simp only [f, u, P, hpa z, hpb z]
    have hdiff : DifferentiableOn ℂ f {z | |z.im| ≤ d} := by
      intro z hz
      have hg : 0 < (Δ z).re := hδ.trans_le (hStrip z hz)
      exact ((twoBand_lower_projector_differentiableAt a b b z (ha z) (hb z) (hb z) hg i 0).add
        ((twoBand_lower_projector_differentiableAt a b b z (ha z) (hb z) (hb z) hg i 1).const_mul I)).differentiableWithinAt
    have hBound (y : ℝ) (hy : |y| = d) : ∃ M : ℝ, ∀ x : ℝ, ‖f (x + y * I)‖ ≤ M := by
      let g := fun x : ℝ => f ((x : ℂ) + y * I)
      have hgp : Function.Periodic g (2 * Real.pi) := by
        intro x
        change f (((x + 2 * Real.pi : ℝ) : ℂ) + y * I) = f (x + y * I)
        rw [show (((x + 2 * Real.pi : ℝ) : ℂ) + y * I) =
          ((x : ℂ) + y * I) + (2 * Real.pi : ℂ) by push_cast; ring, hp]
      have hgc : Continuous g := by
        have hmap : MapsTo (fun t : ℝ => (t : ℂ) + y * I) univ {z | |z.im| ≤ d} := by
          intro t _
          simpa [Complex.add_im, Complex.mul_im, hy]
        exact hdiff.continuousOn.comp_continuous (by fun_prop) (fun t => hmap (mem_univ t))
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
        (hgp.isBounded_of_continuous (ne_of_gt (by positivity)) hgc)
      exact ⟨M, fun x => hM (g x) ⟨x, rfl⟩⟩
    obtain ⟨Mp, hpBound⟩ := hBound d (abs_of_pos hd)
    obtain ⟨Mn, hnBound⟩ := hBound (-d) (by rw [abs_neg, abs_of_pos hd])
    refine ⟨max Mp Mn, norm_wannierStripCoeff_le f hd hp hdiff ?_⟩
    intro x y hy
    rcases eq_or_ne y d with rfl | hne
    · exact (hpBound x).trans (le_max_left _ _)
    · have hn : y = -d := by
        rcases abs_choice y with h | h
        · exact (hne (h.symm.trans hy)).elim
        · linarith
      rw [hn]
      exact (hnBound x).trans (le_max_right _ _)

end Coelestis.SolidElectronic
