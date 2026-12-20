import Coelestis.CondensedMatter.LSMHigherSpinLadder

/-! CD-09 · Occupation-basis checks on a two-site spin-three-halves ring. -/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

private def source : LSMHigherSpinConfig 1 3 := fun i => if i.val = 0 then 1 else 2

/-- The wrap bond transfers from occupation 2 at site 1 to occupation 1 at site 0. -/
example : lsmLadderTransfer 1 source 0 = 2 ∧ lsmLadderTransfer 1 source 1 = 1 := by
  decide

/-- Both ladder factors on the wrap bond are 2, so its coefficient is 4J. -/
example (J : ℝ) : lsmHeisenbergLadderWeight J (source 1) (source 0) = 4 * J := by
  have hSqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [source, lsmHeisenbergLadderWeight, hSqrt]
  ring

/-- A configuration basis vector gives a normalized input at nonzero exchange. -/
example :
    ∃ ψ : LSMHigherSpinConfig 1 3 → ℂ, (∑ σ, ‖ψ σ‖ ^ 2) = 1 ∧
      let t := 2 * Real.pi / ((1 + 1 : ℕ) : ℝ)
      let T := fun θ : ℝ => fun σ : LSMHigherSpinConfig 1 3 =>
        (Complex.exp ((θ : ℂ) * Complex.I)) ^ lsmSpinTwistExponent σ * ψ σ
      min (lsmHigherSpinRingEnergy 1 (T t)) (lsmHigherSpinRingEnergy 1 (T (-t))) -
        lsmHigherSpinRingEnergy 1 ψ ≤
        2 * Real.pi ^ 2 * (|(1 : ℝ)| * ((3 : ℝ) + 1) ^ 2) / ((1 + 1 : ℕ) : ℝ) := by
  classical
  let ψ (σ : LSMHigherSpinConfig 1 3) : ℂ := if σ = source then 1 else 0
  have hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1 := by
    simp [ψ, apply_ite]
  exact ⟨ψ, hNorm, lsm_higher_spin_heisenberg_twist_cost (by decide) 1 ψ hNorm⟩

end Coelestis.CondensedMatter
