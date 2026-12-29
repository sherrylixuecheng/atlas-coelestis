import Coelestis.CondensedMatter.LSMHigherSpinLadder

/-!
# CD-09 · Orthogonal variational state for a higher-spin ring

On the finite occupation-basis Heisenberg ring, take an odd `q = 2S` and a
normalized reference state supported at zero magnetization. Its probability
weights are invariant under one-site translation. The two fundamental
twists preserve the norm and magnetization support. Their overlaps with the
reference vanish by the translation phase of `LSMHigherSpinTwist` and complex
conjugation of the real-weighted sum. The lower-energy twist then obeys the
explicit inverse-length estimate of `LSMHigherSpinLadder`.

Selecting the reference state from the full Hamiltonian ground space and
taking a thermodynamic limit are separate steps.
-/

set_option autoImplicit false
open scoped BigOperators ComplexConjugate

namespace Coelestis.CondensedMatter

/-- A half-odd-integer ring admits a normalized orthogonal twist at the stated energy cost. -/
theorem lsm_higher_spin_heisenberg_ring_trial {n q : ℕ} (hn : 0 < n) (hq : Odd q) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) (hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (hProb : ∀ σ, ‖ψ (lsmSpinShift σ)‖ = ‖ψ σ‖)
    (hSector : ∀ σ, ψ σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) :
    ∃ φ : LSMHigherSpinConfig n q → ℂ,
      (∑ σ, ‖φ σ‖ ^ 2) = 1 ∧
      (∀ σ, φ σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) ∧
      (∑ σ, star (ψ σ) * φ σ) = 0 ∧
      lsmHigherSpinRingEnergy J φ - lsmHigherSpinRingEnergy J ψ ≤
        2 * Real.pi ^ 2 * (|J| * ((q : ℝ) + 1) ^ 2) / ((n + 1 : ℕ) : ℝ) := by
  let t : ℝ := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  let Z (θ : ℝ) := Complex.exp ((θ : ℂ) * Complex.I)
  let T (θ : ℝ) (σ : LSMHigherSpinConfig n q) := Z θ ^ lsmSpinTwistExponent σ * ψ σ
  let w (σ : LSMHigherSpinConfig n q) : ℂ := ((‖ψ σ‖ ^ 2 : ℝ) : ℂ)
  have hPlus : (∑ σ, w σ * Z t ^ lsmSpinTwistExponent σ) = 0 := by
    change (∑ σ, w σ * lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent σ) = 0
    apply lsm_higher_spin_twist_overlap hq w (fun σ => by simp [w, hProb σ])
    intro σ hw
    apply hSector σ
    intro hz
    simp [w, hz] at hw
  have hConjZ : conj (Z t) = Z (-t) := by
    simp only [Z, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, neg_mul, mul_neg]
  have hMinus : (∑ σ, w σ * Z (-t) ^ lsmSpinTwistExponent σ) = 0 := by
    have h := congrArg (starRingEnd ℂ) hPlus
    change conj (∑ σ, w σ * Z t ^ lsmSpinTwistExponent σ) = conj 0 at h
    simpa only [w, map_sum, map_mul, map_pow, map_zero, Complex.conj_ofReal, hConjZ] using h
  have hInner (θ : ℝ) :
      (∑ σ, star (ψ σ) * T θ σ) = ∑ σ, w σ * Z θ ^ lsmSpinTwistExponent σ := by
    apply Finset.sum_congr rfl
    intro σ _
    have hSelf : star (ψ σ) * ψ σ = w σ := by
      change star (ψ σ) * ψ σ = ((‖ψ σ‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      rfl
    change star (ψ σ) * (Z θ ^ lsmSpinTwistExponent σ * ψ σ) = _
    rw [mul_left_comm, hSelf, mul_comm]
  have hNormalized (θ : ℝ) : (∑ σ, ‖T θ σ‖ ^ 2) = 1 := by
    simpa only [T, Z, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul] using hNorm
  have hSupport (θ : ℝ) (σ : LSMHigherSpinConfig n q) (h : T θ σ ≠ 0) :
      2 * lsmSpinOccupation σ = q * (n + 1) := by
    apply hSector σ
    intro hz
    simp [T, hz] at h
  have hCost := lsm_higher_spin_heisenberg_twist_cost hn J ψ hNorm
  change min (lsmHigherSpinRingEnergy J (T t)) (lsmHigherSpinRingEnergy J (T (-t))) -
    lsmHigherSpinRingEnergy J ψ ≤ _ at hCost
  rcases le_total (lsmHigherSpinRingEnergy J (T t)) (lsmHigherSpinRingEnergy J (T (-t))) with hp | hm
  · exact ⟨T t, hNormalized t, hSupport t, (hInner t).trans hPlus,
      by simpa only [min_eq_left hp] using hCost⟩
  · exact ⟨T (-t), hNormalized (-t), hSupport (-t), (hInner (-t)).trans hMinus,
      by simpa only [min_eq_right hm] using hCost⟩

end Coelestis.CondensedMatter
