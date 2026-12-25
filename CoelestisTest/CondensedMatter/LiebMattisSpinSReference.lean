import Coelestis.CondensedMatter.LiebMattisSpinSReference

/-!
CD-22 · Checks of the spin-S highest-weight reference vectors.

Known answers on two spin-one sites (`d x = 3`), `A = {0}`:
* the top vector `Ω` has value `1` on the all-top configuration and `0` elsewhere;
* `S^z_A Ω = 1 · Ω` (one spin-one site in `A`), and `S⁺_A Ω = 0`;
* `T 1 0 = S_A⁻ Ω` is supported on one lowering in `A` and one in total.

Non-vacuity: `lm_reference_vector` applies to the sector `n = 2` (`2 ≤ 2 S_A = 2`,
`2 ≤ 2 S_B = 2`) and yields a nonzero highest-weight vector there; the su(2) ladder identity
gives `T 2 2 = (S_A⁻)² (S_B⁻)² Ω ≠ 0`, the bottom configuration `(2, 2)` being reached.
-/

set_option autoImplicit false
open Matrix Finset Coelestis.CondensedMatter

private abbrev d3 : Fin 2 → ℕ := fun _ => 3

/-- The configuration with lowering counts `a` on site `0` and `b` on site `1`. -/
private def cfg (a b : Fin 3) : LMCfg d3 := fun x => (![a, b] x : Fin 3)
private lemma hd3 : ∀ x, 1 ≤ d3 x := fun _ => by norm_num [d3]

-- Known answers: values of `Ω`.
example : lmOmega hd3 (cfg 0 0) = 1 := by
  simp only [lmOmega, lmTop]
  rw [if_pos (funext fun x => by fin_cases x <;> rfl)]

example : lmOmega hd3 (cfg 1 0) = 0 := by
  simp only [lmOmega]
  rw [if_neg (fun h => by
    have := congrArg Fin.val (congrFun h 0)
    simp [cfg, lmTop] at this)]

-- Known answer: `S^z_A Ω = Ω` and `S⁺_A Ω = 0` for the spin-one site `0`.
example : lmSubZ d3 ({0} : Finset (Fin 2)) *ᵥ lmOmega hd3 = (1 : ℝ) • lmOmega hd3 := by
  rw [lm_subZ_omega]
  norm_num

example : lmSubPlus d3 ({0} : Finset (Fin 2)) *ᵥ lmOmega hd3 = 0 := lm_subPlus_omega hd3 _

-- Known answer: support of `T 1 0`.
example : LMSupp ({0} : Finset (Fin 2)) 1 1 (lmT {0} hd3 1 0) := lm_T_supp _ hd3 1 0

-- Non-vacuity: the highest-weight reference vector of the `S^z = 0` sector.
example : ∃ w : LMCfg d3 → ℝ, lmTotPlus d3 *ᵥ w = 0 ∧
    (∀ c, w c ≠ 0 → ∑ x, (c x : ℕ) = 2) ∧
    (∀ c, 0 ≤ lmSign ({0} : Finset (Fin 2)) c * w c) ∧ w ≠ 0 :=
  lm_reference_vector {0} hd3 2 (by decide) (by decide)

-- Non-vacuity of the ladder bound: `(S_A⁻)² (S_B⁻)² Ω ≠ 0` for two spin-one sites.
example : lmT {0} hd3 2 2 ≠ 0 := lm_T_ne_zero {0} hd3 2 2 (by decide) (by decide)
