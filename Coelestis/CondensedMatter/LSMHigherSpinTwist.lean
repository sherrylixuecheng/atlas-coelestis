import Mathlib

/-!
# CD-09 · Twist orthogonality for a half-odd-integer spin chain

A spin (q/2) site has a local integer occupation in `Fin (q+1)`.
For odd `q` and zero total magnetization, translation reverses the sign
of the fundamental twist independently of the occupation of the wrapped site.
A translation-invariant probability distribution then gives zero twist overlap.
The higher-spin exchange-energy estimate and ground-sector selection are separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Occupation coordinates (S-S^z_j) at every site of the ring. -/
abbrev LSMHigherSpinConfig (n q : ℕ) := Fin (n + 1) → Fin (q + 1)

def lsmSpinShift {n q : ℕ} (σ : LSMHigherSpinConfig n q) : LSMHigherSpinConfig n q :=
  Fin.snoc (fun i : Fin n => σ i.succ) (σ 0)

def lsmSpinOccupation {n q : ℕ} (σ : LSMHigherSpinConfig n q) : ℕ := ∑ i, (σ i).val

def lsmSpinTwistExponent {n q : ℕ} (σ : LSMHigherSpinConfig n q) : ℕ :=
  ∑ i, i.val * (σ i).val

noncomputable def lsmSpinTwistRoot (N : ℕ) : ℂ :=
  Complex.exp ((((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) * Complex.I)

private theorem lsm_spin_twist_wrap {n q : ℕ} (σ : LSMHigherSpinConfig n q) :
    lsmSpinTwistExponent (lsmSpinShift σ) + lsmSpinOccupation σ =
      lsmSpinTwistExponent σ + (n + 1) * (σ 0).val := by
  unfold lsmSpinTwistExponent lsmSpinOccupation
  rw [Fin.sum_univ_castSucc]
  simp only [lsmSpinShift, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  rw [Fin.sum_univ_succ (fun i => (σ i).val),
    Fin.sum_univ_succ (fun i => i.val * (σ i).val)]
  simp only [Fin.val_zero, zero_mul, zero_add, Fin.val_succ, Nat.add_mul, one_mul,
    Finset.sum_add_distrib]
  ring

/-- At zero magnetization, the translated twist has the opposite phase. -/
theorem lsm_higher_spin_twist_sign {n q : ℕ} (hq : Odd q) (σ : LSMHigherSpinConfig n q)
    (hM : 2 * lsmSpinOccupation σ = q * (n + 1)) :
    lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent (lsmSpinShift σ) =
      -(lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent σ) := by
  let N := n + 1
  let t : ℝ := 2 * Real.pi / (N : ℝ)
  let z := lsmSpinTwistRoot N
  have hpow (k : ℕ) : z ^ k = Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    change Complex.exp ((t : ℂ) * Complex.I) ^ k = _
    rw [← Complex.exp_natCast_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  have hN : (N : ℝ) ≠ 0 := by
    dsimp [N]
    exact_mod_cast Nat.succ_ne_zero n
  have hfull : (N : ℝ) * t = 2 * Real.pi := by
    dsimp [t]
    field_simp [hN] <;> ring
  have hperiod : z ^ N = 1 := by
    rw [hpow, hfull]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hM' : 2 * (lsmSpinOccupation σ : ℝ) = (q : ℝ) * (N : ℝ) := by
    exact_mod_cast hM
  have hangle : (lsmSpinOccupation σ : ℝ) * t = (q : ℝ) * Real.pi := by
    calc
      _ = (2 * (lsmSpinOccupation σ : ℝ)) * t / 2 := by ring
      _ = ((q : ℝ) * (N : ℝ)) * t / 2 := by rw [hM']
      _ = (q : ℝ) * ((N : ℝ) * t) / 2 := by ring
      _ = _ := by rw [hfull]; ring
  have hminus : z ^ lsmSpinOccupation σ = -1 := by
    rw [hpow, hangle]
    push_cast
    rw [mul_assoc, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
    exact hq.neg_one_pow
  have hPhase := congrArg (fun k : ℕ => z ^ k) (lsm_spin_twist_wrap σ)
  change z ^ (lsmSpinTwistExponent (lsmSpinShift σ) + lsmSpinOccupation σ) =
    z ^ (lsmSpinTwistExponent σ + N * (σ 0).val) at hPhase
  rw [pow_add, pow_add, pow_mul, hperiod, one_pow, mul_one, hminus] at hPhase
  change z ^ lsmSpinTwistExponent (lsmSpinShift σ) = -(z ^ lsmSpinTwistExponent σ)
  linear_combination -hPhase

/-- Orthogonality obtained by translating the weighted overlap sum. -/
theorem lsm_higher_spin_twist_overlap {n q : ℕ} (hq : Odd q)
    (w : LSMHigherSpinConfig n q → ℂ) (hInv : ∀ σ, w (lsmSpinShift σ) = w σ)
    (hZero : ∀ σ, w σ ≠ 0 → 2 * lsmSpinOccupation σ = q * (n + 1)) :
    (∑ σ, w σ * lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent σ) = 0 := by
  classical
  have hb : Function.Bijective (lsmSpinShift (n := n) (q := q)) := by
    refine Finite.injective_iff_bijective.mp ?_
    intro σ τ h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [lsmSpinShift] using congrFun h (Fin.last n)
    · simpa [lsmSpinShift] using congrFun h j.castSucc
  let e := Equiv.ofBijective lsmSpinShift hb
  have hs := e.sum_comp
    (fun σ => w σ * lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent σ)
  change (∑ σ, w (lsmSpinShift σ) *
    lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent (lsmSpinShift σ)) = _ at hs
  have ht (σ : LSMHigherSpinConfig n q) :
      w (lsmSpinShift σ) * lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent (lsmSpinShift σ) =
        -(w σ * lsmSpinTwistRoot (n + 1) ^ lsmSpinTwistExponent σ) := by
    rw [hInv]
    by_cases hz : w σ = 0
    · simp [hz]
    · rw [lsm_higher_spin_twist_sign hq σ (hZero σ hz), mul_neg]
  simp_rw [ht, Finset.sum_neg_distrib] at hs
  linear_combination -hs / 2

end Coelestis.CondensedMatter
