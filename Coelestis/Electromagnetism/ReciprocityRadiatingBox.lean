import Coelestis.Electromagnetism.ReciprocityBoxFlux

/-!
# EL-45 · Outgoing Lorentz reciprocity via Cartesian boxes

On a cube face the radial and face normals differ. The full vector flux
still has cancellation for transverse outgoing leading fields: write
H in terms of n×E and the Maxwell residual, then use the vector triple
product. Every remaining term contains a longitudinal component or a
radiation residual. Scaled decay bounds give a vanishing total flux on
six expanding faces. The box divergence theorem identifies this with
the compactly supported source integral. Scaled field bounds and
longitudinal decay are radiation hypotheses here.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Set Matrix
open scoped Matrix Topology ENNReal

/-- Full vector radiation cancellation with a longitudinal error. -/
theorem reciprocity_outgoing_vector_bound
    (n E₁ E₂ H₁ H₂ : Fin 3 → ℂ) (Z : ℂ) (hZ : Z ≠ 0) (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hE₁ : ∀ i, ‖E₁ i‖ ≤ C) (hE₂ : ∀ i, ‖E₂ i‖ ≤ C)
    (hL₁ : ‖n ⬝ᵥ E₁‖ ≤ ε) (hL₂ : ‖n ⬝ᵥ E₂‖ ≤ ε)
    (hR₁ : ∀ i, ‖(n ⨯₃ E₁ - Z • H₁) i‖ ≤ ε)
    (hR₂ : ∀ i, ‖(n ⨯₃ E₂ - Z • H₂) i‖ ≤ ε) (i : Fin 3) :
    ‖(E₁ ⨯₃ H₂ - E₂ ⨯₃ H₁) i‖ ≤ 6 * C * ε / ‖Z‖ := by
  let R₁ := n ⨯₃ E₁ - Z • H₁
  let R₂ := n ⨯₃ E₂ - Z • H₂
  have hAlg : Z * (E₁ ⨯₃ H₂ - E₂ ⨯₃ H₁) i =
      ((n ⬝ᵥ E₂) * E₁ i - (n ⬝ᵥ E₁) * E₂ i) -
      (E₁ ⨯₃ R₂) i + (E₂ ⨯₃ R₁) i := by
    fin_cases i <;>
      simp [R₁, R₂, cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
        vecHead, vecTail, Pi.smul_apply, smul_eq_mul] <;> ring
  have hcross (E R : Fin 3 → ℂ) (hE : ∀ j, ‖E j‖ ≤ C)
      (hR : ∀ j, ‖R j‖ ≤ ε) (j : Fin 3) : ‖(E ⨯₃ R) j‖ ≤ 2 * C * ε := by
    have hb (a b : Fin 3) : ‖E a * R b‖ ≤ C * ε := by
      rw [norm_mul]
      exact mul_le_mul (hE a) (hR b) (norm_nonneg _) hC
    fin_cases j <;> simp [cross_apply] <;>
      exact (norm_sub_le _ _).trans (by
        linarith [hb 0 1, hb 0 2, hb 1 0, hb 1 2, hb 2 0, hb 2 1])
  have h₁ : ‖(n ⬝ᵥ E₁) * E₂ i‖ ≤ ε * C := by
    rw [norm_mul]
    exact mul_le_mul hL₁ (hE₂ i) (norm_nonneg _) hε
  have h₂ : ‖(n ⬝ᵥ E₂) * E₁ i‖ ≤ ε * C := by
    rw [norm_mul]
    exact mul_le_mul hL₂ (hE₁ i) (norm_nonneg _) hε
  apply (le_div_iff₀ (norm_pos_iff.mpr hZ)).mpr
  rw [mul_comm, ← norm_mul, hAlg]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h₂ h₁))
      (hcross E₁ R₂ hE₁ hR₂ i))) (hcross E₂ R₁ hE₂ hR₁ i)) |>.trans_eq ?_
  ring

local notation "R3" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- Source reciprocity from Maxwell on expanding Cartesian cubes, assuming
uniform scaled outgoing bounds and a vanishing transverse residual. -/
theorem lorentz_reciprocity_of_radiating_boxes
    (ω : ℝ) (ε μ : R3 → Matrix (Fin 3) (Fin 3) ℂ)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hε : ∀ x, (ε x)ᵀ = ε x) (hμ : ∀ x, (μ x)ᵀ = μ x)
    (he₁ : Differentiable ℝ E₁) (hh₁ : Differentiable ℝ H₁)
    (he₂ : Differentiable ℝ E₂) (hh₂ : Differentiable ℝ H₂)
    (hF₁ : ∀ x, phasorCurl E₁ x = (Complex.I * ω) • (μ x *ᵥ H₁ x))
    (hA₁ : ∀ x, phasorCurl H₁ x = -(Complex.I * ω) • (ε x *ᵥ E₁ x) + J₁ x)
    (hF₂ : ∀ x, phasorCurl E₂ x = (Complex.I * ω) • (μ x *ᵥ H₂ x))
    (hA₂ : ∀ x, phasorCurl H₂ x = -(Complex.I * ω) • (ε x *ᵥ E₂ x) + J₂ x)
    (hJ : Integrable (fun x => E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x))
    (a : ℝ) (hSupport : ∀ x, (∃ i, a < |x i|) → E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x = 0)
    (Z : ℂ) (hZ : Z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (η : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (hη₀ : ∀ r, 0 ≤ η r)
    (hOutgoing : ∀ᶠ r in atTop, ∀ x : R3, r ≤ ‖x‖ →
      let n : Fin 3 → ℂ := fun i => ((x i / ‖x‖ : ℝ) : ℂ)
      let A₁ := (r : ℂ) • E₁ x
      let A₂ := (r : ℂ) • E₂ x
      let B₁ := (r : ℂ) • H₁ x
      let B₂ := (r : ℂ) • H₂ x
      (∀ i, ‖A₁ i‖ ≤ C ∧ ‖A₂ i‖ ≤ C ∧
        ‖(n ⨯₃ A₁ - Z • B₁) i‖ ≤ η r ∧ ‖(n ⨯₃ A₂ - Z • B₂) i‖ ≤ η r) ∧
      ‖n ⬝ᵥ A₁‖ ≤ η r ∧ ‖n ⬝ᵥ A₂‖ ≤ η r) :
    (∫ x, E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x) = 0 := by
  let S := fun x => E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x
  let flux := reciprocityFlux E₁ H₁ E₂ H₂
  have hbound : ∀ᶠ r in atTop, ‖∫ x, S x‖ ≤ 144 * C * η r / ‖Z‖ := by
    filter_upwards [hOutgoing, eventually_gt_atTop (max a 0)] with r hout hr
    have hr₀ : 0 < r := (le_max_right _ _).trans_lt hr
    have hra : a < r := (le_max_left _ _).trans_lt hr
    let lo : R3 := WithLp.toLp 2 (fun _ => -r)
    let hi : R3 := WithLp.toLp 2 (fun _ => r)
    let Q : Set (Fin 2 → ℝ) := Icc (fun _ => -r) (fun _ => r)
    have hle : lo ≤ hi := fun i => by
      change -r ≤ r
      linarith
    have hwhole : ∫ x in Icc lo hi, S x = ∫ x, S x := by
      rw [← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Icc lo hi
      · simp [hx]
      · rw [indicator_of_notMem hx]
        symm
        apply hSupport
        by_contra! hall
        apply hx
        exact ⟨fun i => (abs_le.mp ((hall i).trans hra.le)).1,
          fun i => (abs_le.mp ((hall i).trans hra.le)).2⟩
    have hbox := lorentz_reciprocity_box_flux ω ε μ E₁ H₁ J₁ E₂ H₂ J₂ lo hi hle
      hε hμ he₁ hh₁ he₂ hh₂ hF₁ hA₁ hF₂ hA₂ hJ.integrableOn
    change (∫ x in Icc lo hi, S x) = _ at hbox
    rw [hwhole] at hbox
    have hpoint (x : R3) (hx : r ≤ ‖x‖) (i : Fin 3) :
        ‖flux x i‖ ≤ (6 * C * η r / ‖Z‖) / r ^ 2 := by
      let n : Fin 3 → ℂ := fun i => ((x i / ‖x‖ : ℝ) : ℂ)
      obtain ⟨hA, hL₁, hL₂⟩ := hout x hx
      have hb := reciprocity_outgoing_vector_bound n ((r : ℂ) • E₁ x) ((r : ℂ) • E₂ x)
        ((r : ℂ) • H₁ x) ((r : ℂ) • H₂ x) Z hZ C (η r) hC (hη₀ r)
        (fun i => (hA i).1) (fun i => (hA i).2.1) hL₁ hL₂
        (fun i => (hA i).2.2.1) (fun i => (hA i).2.2.2) i
      have he :
          (((r : ℂ) • E₁ x) ⨯₃ ((r : ℂ) • H₂ x) -
            ((r : ℂ) • E₂ x) ⨯₃ ((r : ℂ) • H₁ x)) i = (r : ℂ) ^ 2 * flux x i := by
        fin_cases i <;> simp [flux, reciprocityFlux, cross_apply, Pi.smul_apply, smul_eq_mul,
          Pi.sub_apply] <;> ring
      rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀.le] at hb
      exact (le_div_iff₀ (sq_pos_of_pos hr₀)).mpr (by simpa [mul_comm] using hb)
    have hFace (s : ℝ) (hs : |s| = r) (i : Fin 3) :
        ‖∫ y in Q, flux (WithLp.toLp 2 (i.insertNth s y)) i‖ ≤ 24 * C * η r / ‖Z‖ := by
      have hQfin : volume Q < ∞ := by simp [Q, Real.volume_Icc_pi, ENNReal.ofReal_lt_top]
      have hQreal : volume.real Q = (2 * r) ^ 2 := by
        rw [Measure.real, Real.volume_Icc_pi_toReal (fun j => by linarith)]
        simp [Q, Fin.prod_univ_two]
        ring
      let face (y : Fin 2 → ℝ) : R3 := WithLp.toLp 2 (i.insertNth s y)
      have hNorm (y : Fin 2 → ℝ) : r ≤ ‖face y‖ := by
        have h := PiLp.norm_apply_le (face y) i
        change ‖Fin.insertNth (α := fun _ => ℝ) i s y i‖ ≤ ‖face y‖ at h
        rw [Fin.insertNth_apply_same, Real.norm_eq_abs, hs] at h
        exact h
      have hh := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) (s := Q) hQfin
        (f := fun y => flux (face y) i)
        (Eventually.of_forall fun y => hpoint (face y) (hNorm y) i)
      rw [hQreal] at hh
      exact hh.trans_eq (by field_simp [hr₀.ne', norm_ne_zero_iff.mpr hZ] <;> ring)
    rw [hbox]
    change ‖∑ i : Fin 3, ((∫ y in Q, flux (WithLp.toLp 2 (i.insertNth r y)) i) -
      (∫ y in Q, flux (WithLp.toLp 2 (i.insertNth (-r) y)) i))‖ ≤ _
    apply (norm_sum_le _ _).trans
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      (norm_sub_le _ _).trans (add_le_add (hFace r (abs_of_pos hr₀) i)
        (hFace (-r) (by simp [abs_of_pos hr₀]) i))
    exact hsum.trans_eq (by simp; ring)
  have hlim : Tendsto (fun r => 144 * C * η r / ‖Z‖) atTop (𝓝 0) := by
    simpa using (hη.const_mul (144 * C)).div_const ‖Z‖
  exact norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hbound) (norm_nonneg _))

end Coelestis.Electromagnetism
