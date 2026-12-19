import Coelestis.CondensedMatter.LSMHeisenbergGroundSelection

/-!
# CD-09 · Finite variational Lieb–Schultz–Mattis dichotomy

The spin-half ring energy is a continuous quadratic form, so
a normalized minimizer exists in finite dimension. A
nonsimple ground ray gives a second ground vector. For a
simple ground ray, occupation decomposition, spin flip and
translation give the hypotheses of the explicit orthogonal
twist and its 2π²J/N energy bound. The result is stated via
the Rayleigh form and needs no assumed ground momentum or filling.
-/

set_option autoImplicit false
open Set Metric WithLp
open scoped BigOperators

namespace Coelestis.CondensedMatter

private theorem lsm_ring_real_scale {n : ℕ} (J a : ℝ) (ψ : LSMSiteConfig n → ℂ) :
    lsmHeisenbergRingEnergy J (fun σ => (a : ℂ) * ψ σ) =
      a ^ 2 * lsmHeisenbergRingEnergy J ψ := by
  have hN (σ : LSMSiteConfig n) : ‖(a : ℂ) * ψ σ‖ ^ 2 = a ^ 2 * ‖ψ σ‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hH (i : Fin (n + 1)) :
      lsmOrientedHopping (fun σ => (a : ℂ) * ψ σ) (lsmBondSwap i) (lsmBondDownUp i) =
      ((a ^ 2 : ℝ) : ℂ) * lsmOrientedHopping ψ (lsmBondSwap i) (lsmBondDownUp i) := by
    unfold lsmOrientedHopping
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [star_mul, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  unfold lsmHeisenbergRingEnergy
  simp only [hN, hH, Complex.re_ofReal_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem lsm_heisenberg_ring_ground_exists {n : ℕ} (J : ℝ) :
    ∃ ψ : LSMSiteConfig n → ℂ,
      (∑ σ, ‖ψ σ‖ ^ 2) = 1 ∧
      ∀ χ : LSMSiteConfig n → ℂ,
        lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHeisenbergRingEnergy J χ := by
  let E := EuclideanSpace ℂ (LSMSiteConfig n)
  let f (x : E) := lsmHeisenbergRingEnergy J (fun σ => x σ)
  let S := sphere (0 : E) 1
  have hf : Continuous f := by
    have heval (i : LSMSiteConfig n) : Continuous (fun x : E => x i) :=
      PiLp.continuous_apply 2 (fun _ : LSMSiteConfig n => ℂ) i
    unfold f lsmHeisenbergRingEnergy lsmOrientedHopping
    dsimp only [E] at heval ⊢
    fun_prop
  obtain ⟨x, hx⟩ : ∃ x : E, x ≠ 0 := exists_ne 0
  have hS : S.Nonempty := by
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_⟩
    have hp := norm_pos_iff.mpr hx
    simp [S, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  obtain ⟨y, hy, hymin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS hf.continuousOn
  have hyn : ‖y‖ = 1 := by simpa [S] using hy
  refine ⟨fun σ => y σ, ?_, ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq y, hyn, one_pow]
  · intro χ
    let z : E := toLp 2 χ
    by_cases hz : z = 0
    · have hχ : χ = fun _ => 0 := by
        funext σ
        exact congrArg (fun q : E => q σ) hz
      simp [hχ, lsmHeisenbergRingEnergy, lsmOrientedHopping]
    · have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hm : (((‖z‖⁻¹ : ℝ) : ℂ) • z : E) ∈ S := by
        simp [S, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
      have h := hymin hm
      change lsmHeisenbergRingEnergy J (fun σ => y σ) ≤
        lsmHeisenbergRingEnergy J (fun σ => ((‖z‖⁻¹ : ℝ) : ℂ) * χ σ) at h
      rw [lsm_ring_real_scale, inv_pow] at h
      have hp₂ := sq_pos_of_pos hp
      have hcancel : (‖z‖ ^ 2)⁻¹ * lsmHeisenbergRingEnergy J χ * ‖z‖ ^ 2 =
          lsmHeisenbergRingEnergy J χ := by field_simp [hp₂.ne'] <;> ring
      have hnorm : ‖z‖ ^ 2 = ∑ σ, ‖χ σ‖ ^ 2 := EuclideanSpace.norm_sq_eq z
      calc
        _ = lsmHeisenbergRingEnergy J (fun σ => y σ) * ‖z‖ ^ 2 := by rw [hnorm]
        _ ≤ _ := (mul_le_mul_of_nonneg_right h hp₂.le).trans_eq hcancel

theorem lsm_heisenberg_ring_dichotomy {n : ℕ} (hn : 0 < n) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ ψ : LSMSiteConfig n → ℂ, (∑ σ, ‖ψ σ‖ ^ 2) = 1 ∧
      (∀ χ : LSMSiteConfig n → ℂ, lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤
        lsmHeisenbergRingEnergy J χ) ∧
      ((∃ χ : LSMSiteConfig n → ℂ,
        lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ∧
        ∀ a : ℂ, χ ≠ a • ψ) ∨
       (∃ χ : LSMSiteConfig n → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
        (∑ σ, star (ψ σ) * χ σ) = 0 ∧
        lsmHeisenbergRingEnergy J χ - lsmHeisenbergRingEnergy J ψ ≤
          J * (2 * Real.pi ^ 2 / ((n + 1 : ℕ) : ℝ)))) := by
  classical
  obtain ⟨ψ, hp, hg⟩ := lsm_heisenberg_ring_ground_exists (n := n) J
  refine ⟨ψ, hp, hg, ?_⟩
  by_cases h : ∃ χ : LSMSiteConfig n → ℂ,
      lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ∧
      ∀ a : ℂ, χ ≠ a • ψ
  · exact Or.inl h
  · apply Or.inr
    apply lsm_heisenberg_simple_ground_excitation hn J hJ ψ hp hg
    intro χ hχ
    by_contra! hsimple
    exact h ⟨χ, hχ, hsimple⟩

end Coelestis.CondensedMatter
