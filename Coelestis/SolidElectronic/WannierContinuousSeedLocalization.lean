import Coelestis.SolidElectronic.WannierFourierApproximation
import Coelestis.SolidElectronic.WannierSectionAnalyticNormalization
import Coelestis.SolidElectronic.WannierStripDecay

/-!
# BS-10 · Exponential localization from a continuous Bloch seed

Project entire Fourier approximants to a continuous nowhere-zero Bloch
section, normalize on a narrower strip, and shift the Fourier contours.
This gives a periodic normalized gauge with exponential coefficient
decay for a finite analytic projector, including models where no
single fixed orbital overlaps the band at every momentum. A continuous
section and an analytic projector are inputs.
-/

set_option autoImplicit false
open Set Complex Matrix
open scoped Matrix BigOperators

namespace Coelestis.SolidElectronic

theorem wannier_continuous_seed_exponential {ι : Type*} [Fintype ι]
    (P : ℂ → Matrix ι ι ℂ) (u : ι → C(UnitAddTorus Unit, ℂ)) (b B : ℝ)
    (hb : 0 < b) (hB : 0 < B)
    (hCont : ∀ i j, Continuous (fun z => P z i j))
    (hPer : Function.Periodic P (2 * Real.pi : ℂ))
    (hHol : ∀ i j z, |z.im| < b → DifferentiableAt ℂ (fun w => P w i j) z)
    (hIdem : ∀ x : ℝ, P x * P x = P x)
    (hBound : ∀ (x : ℝ) (v : ι → ℂ), ‖P x *ᵥ v‖ ≤ B * ‖v‖)
    (hUnit : ∀ x : ℝ, ‖fun i => u i (wannierAngularTorus (fun _ => x))‖ = 1)
    (hFix : ∀ x : ℝ, P x *ᵥ (fun i => u i (wannierAngularTorus (fun _ => x))) =
      (fun i => u i (wannierAngularTorus (fun _ => x)))) :
    ∃ g : ℂ → ι → ℂ, Function.Periodic g (2 * Real.pi : ℂ) ∧
      (∀ x : ℝ, P x *ᵥ g x = g x ∧ ∑ i, ‖g x i‖ ^ 2 = 1) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ i, ∃ M : ℝ, ∀ n : ℤ,
        ‖wannierStripCoeff (fun z => g z i) n‖ ≤ M * Real.exp (-d * |(n : ℝ)|) := by
  classical
  let ε := 1 / B
  have hε : 0 < ε := one_div_pos.mpr hB
  choose c hc using fun i => wannier_entire_fourier_approximation (u i) hε
  let a (z : ℂ) (i : ι) := wannierEntireFourier (c i) (fun _ => z)
  have haHol (i : ι) : Differentiable ℂ (fun z => a z i) :=
    (wannier_entire_fourier_differentiable (c i)).comp (differentiable_pi.mpr fun _ => differentiable_id)
  have haPer : Function.Periodic a (2 * Real.pi : ℂ) := by
    intro z
    funext i
    have he : Function.update (fun _ : Unit => z) () (z + 2 * Real.pi) =
        fun _ : Unit => z + 2 * Real.pi := by
      funext j
      cases j
      simp
    change wannierEntireFourier (c i) (fun _ : Unit => z + 2 * Real.pi) =
      wannierEntireFourier (c i) (fun _ : Unit => z)
    rw [← he]
    exact wannier_entire_fourier_periodic (c i) () (fun _ => z)
  let v (z : ℂ) := P z *ᵥ a z
  have hvCont (i : ι) : Continuous (fun z => v z i) := by
    change Continuous (fun z => ∑ j, P z i j * a z j)
    exact continuous_finsetSum _ fun j _ => (hCont i j).mul (haHol j).continuous
  have hvPer : Function.Periodic v (2 * Real.pi : ℂ) := by
    intro z
    simp only [v, hPer z, haPer z]
  have hvHol (i : ι) (z : ℂ) (hz : |z.im| < b) :
      DifferentiableAt ℂ (fun w => v w i) z := by
    change DifferentiableAt ℂ (fun w => ∑ j, P w i j * a w j) z
    apply DifferentiableAt.fun_sum
    intro j _
    exact (hHol i j z hz).mul (haHol j z)
  have hvNe (x : ℝ) : ∃ i, v x i ≠ 0 := by
    by_contra! hz
    let f : ι → ℂ := fun i => u i (wannierAngularTorus (fun _ => x))
    have hclose : ‖a x - f‖ < ε := (pi_norm_lt_iff hε).2 fun i => hc i (fun _ => x)
    have hv : P x *ᵥ a x = 0 := funext hz
    have h := hBound x (a x - f)
    have hf := hFix x
    change P x *ᵥ f = f at hf
    have hnf : ‖f‖ = 1 := hUnit x
    rw [Matrix.mulVec_sub, hv, hf, zero_sub, norm_neg, hnf] at h
    have ht := mul_lt_mul_of_pos_left hclose hB
    have he : B * ε = 1 := by dsimp [ε]; field_simp
    rw [he] at ht
    exact (not_le_of_gt ht) h
  obtain ⟨d, hd, _, hgp, hgHol, hgUnit⟩ :=
    wannier_normalized_section_strip v (2 * Real.pi) b (by positivity) hb hvCont
      (by push_cast; exact hvPer) hvHol hvNe
  let g := wannierSectionNormalized v
  have hgPer : Function.Periodic g (2 * Real.pi : ℂ) := by
    push_cast at hgp
    exact hgp
  refine ⟨g, hgPer, ?_, d, hd, ?_⟩
  · intro x
    have hvFix : P x *ᵥ v x = v x := by
      change P x *ᵥ (P x *ᵥ a x) = P x *ᵥ a x
      rw [Matrix.mulVec_mulVec, hIdem]
    exact ⟨wannier_normalized_section_in_range (P x) v x hvFix, hgUnit x⟩
  · intro i
    let f : ℂ → ℂ := fun z => g z i
    have hp : Function.Periodic f (2 * Real.pi : ℂ) := fun z => congrFun (hgPer z) i
    have hEdge (y : ℝ) (hy : |y| = d) : ∃ M : ℝ, ∀ x : ℝ, ‖f (x + y * I)‖ ≤ M := by
      let q : ℝ → ℂ := fun x => (x : ℂ) + y * I
      have hMap : ∀ x : ℝ, q x ∈ {z : ℂ | |z.im| ≤ d} := by
        intro x
        simpa [q, Complex.add_im, Complex.mul_im, hy]
      have hc : Continuous (f ∘ q) :=
        (hgHol i).continuousOn.comp_continuous (by fun_prop) hMap
      have hqp : Function.Periodic (f ∘ q) (2 * Real.pi) := by
        intro x
        change f (((x + 2 * Real.pi : ℝ) : ℂ) + y * I) = f ((x : ℂ) + y * I)
        rw [show (((x + 2 * Real.pi : ℝ) : ℂ) + y * I) =
          ((x : ℂ) + y * I) + 2 * Real.pi by push_cast; ring, hp]
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
        (hqp.isBounded_of_continuous (ne_of_gt (by positivity)) hc)
      exact ⟨M, fun x => hM (f (q x)) ⟨x, rfl⟩⟩
    obtain ⟨M₁, h₁⟩ := hEdge d (abs_of_pos hd)
    obtain ⟨M₂, h₂⟩ := hEdge (-d) (by rw [abs_neg, abs_of_pos hd])
    refine ⟨max M₁ M₂, norm_wannierStripCoeff_le f hd hp (hgHol i) ?_⟩
    intro x y hy
    rcases abs_choice y with hy' | hy'
    · rw [hy'] at hy
      rw [hy]
      exact (h₁ x).trans (le_max_left _ _)
    · have he : y = -d := by linarith
      rw [he]
      exact (h₂ x).trans (le_max_right _ _)

end Coelestis.SolidElectronic
