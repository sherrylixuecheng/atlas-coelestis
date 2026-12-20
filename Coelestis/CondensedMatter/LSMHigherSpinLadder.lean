import Coelestis.CondensedMatter.LSMHigherSpinExchange

/-!
# CD-09 · Opposite-twist energy for the finite higher-spin Heisenberg ring

In the occupation basis `a = S - m_z` with `q = 2S`, one directed bond
transfer decreases the occupation `a` at the source and increases `b` at
its successor. Its ladder coefficient is
`J √(a (q-a+1)) √((q-b)(b+1))`. The real part of this directed hopping
includes the reverse hopping with the factor of one half in the
Heisenberg exchange. The diagonal term is the `Sᶻ Sᶻ` interaction.

For a normalized state on a periodic ring of at least two sites, the
physical transfers and their uniform coefficient bound give an
inverse-length energy bound for the better of the two fundamental
twists. The bound does not require zero magnetization or an initial
ground state. Ground-sector selection and the thermodynamic limit
are separate.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- The successor in the cyclic enumeration of the ring. -/
def lsmLadderNext {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val < n then ⟨i.val + 1, by omega⟩ else 0

/-- Move one occupation from a site to its successor. The energy uses only
sources with a positive occupation and a successor with space available. -/
def lsmLadderTransfer {n q : ℕ} (i : Fin (n + 1)) (σ : LSMHigherSpinConfig n q) :
    LSMHigherSpinConfig n q := fun k =>
  if k = i then ⟨(σ k).val - 1, by have := (σ k).isLt; omega⟩
  else if k = lsmLadderNext i then ⟨min ((σ k).val + 1) q, by omega⟩
  else σ k

/-- Directed bond coefficient before taking the real part of the hopping sum. -/
noncomputable def lsmHeisenbergLadderWeight {q : ℕ} (J : ℝ) (a b : Fin (q + 1)) : ℝ :=
  J * (Real.sqrt ((a.val : ℝ) * ((q : ℝ) - a.val + 1)) *
    Real.sqrt (((q : ℝ) - b.val) * ((b.val : ℝ) + 1)))

/-- Rayleigh energy in the occupation basis of the periodic higher-spin chain. -/
noncomputable def lsmHigherSpinRingEnergy {n q : ℕ} (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) : ℝ :=
  (∑ σ, (J * ∑ i, ((q : ℝ) / 2 - (σ i).val) *
    ((q : ℝ) / 2 - (σ (lsmLadderNext i)).val)) * ‖ψ σ‖ ^ 2) +
  ∑ i, (lsmWeightedLadderHop
    (Finset.univ.filter (fun σ : LSMHigherSpinConfig n q =>
      0 < (σ i).val ∧ (σ (lsmLadderNext i)).val < q))
    (lsmLadderTransfer i)
    (fun σ => lsmHeisenbergLadderWeight J (σ i) (σ (lsmLadderNext i))) ψ).re

/-- One of the fundamental twists increases the finite ring energy by at most
`2π² |J| (q+1)² / (n+1)`. -/
theorem lsm_higher_spin_heisenberg_twist_cost {n q : ℕ} (hLen : 0 < n) (J : ℝ)
    (ψ : LSMHigherSpinConfig n q → ℂ) (hNorm : (∑ σ, ‖ψ σ‖ ^ 2) = 1) :
    let t := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    let T := fun θ : ℝ => fun σ : LSMHigherSpinConfig n q =>
      (Complex.exp ((θ : ℂ) * Complex.I)) ^ lsmSpinTwistExponent σ * ψ σ
    min (lsmHigherSpinRingEnergy J (T t)) (lsmHigherSpinRingEnergy J (T (-t))) -
      lsmHigherSpinRingEnergy J ψ ≤
      2 * Real.pi ^ 2 * (|J| * ((q : ℝ) + 1) ^ 2) / ((n + 1 : ℕ) : ℝ) := by
  classical
  have hNext (i : Fin (n + 1)) :
      (lsmLadderNext i).val = i.val + 1 ∨ (i.val = n ∧ (lsmLadderNext i).val = 0) := by
    unfold lsmLadderNext
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨by have := i.isLt; omega, rfl⟩
  have hDistinct (i : Fin (n + 1)) : i ≠ lsmLadderNext i := by
    intro h
    have hVal := congrArg Fin.val h
    rcases hNext i with hStep | ⟨hLast, hFirst⟩ <;> omega
  let S (i : Fin (n + 1)) : Finset (LSMHigherSpinConfig n q) :=
    Finset.univ.filter (fun σ => 0 < (σ i).val ∧ (σ (lsmLadderNext i)).val < q)
  have hTransfer (i : Fin (n + 1)) (σ : LSMHigherSpinConfig n q) (hSource : σ ∈ S i) :
      ((lsmLadderTransfer i σ) i).val + 1 = (σ i).val ∧
      (σ (lsmLadderNext i)).val + 1 = ((lsmLadderTransfer i σ) (lsmLadderNext i)).val ∧
      ∀ k, k ≠ i → k ≠ lsmLadderNext i → lsmLadderTransfer i σ k = σ k := by
    obtain ⟨hFrom, hTo⟩ := (Finset.mem_filter.mp hSource).2
    refine ⟨?_, ?_, ?_⟩
    · simp [lsmLadderTransfer, Nat.sub_add_cancel hFrom]
    · simp only [lsmLadderTransfer, ite_eq_right (Ne.symm (hDistinct i)), ite_true]
      exact (min_eq_left (by omega)).symm
    · intro k hk hj
      simp [lsmLadderTransfer, hk, hj]
  have hWeight (a b : Fin (q + 1)) :
      |lsmHeisenbergLadderWeight J a b| ≤ |J| * ((q : ℝ) + 1) ^ 2 := by
    have hA₀ : 0 ≤ (a.val : ℝ) := by positivity
    have hA : (a.val : ℝ) ≤ q := by exact_mod_cast (show a.val ≤ q by omega)
    have hB : (b.val : ℝ) ≤ q := by exact_mod_cast (show b.val ≤ q by omega)
    have hSqrt (x y : ℝ) (hx : x ≤ (q : ℝ) + 1) (hy : y ≤ (q : ℝ) + 1)
        (hy₀ : 0 ≤ y) : Real.sqrt (x * y) ≤ (q : ℝ) + 1 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by
        rw [pow_two]
        exact mul_le_mul hx hy hy₀ (by positivity)⟩
    unfold lsmHeisenbergLadderWeight
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      pow_two]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg J)
    exact mul_le_mul (hSqrt _ _ (by linarith) (by linarith) (by linarith))
      (hSqrt _ _ (by linarith) (by linarith) (by positivity))
      (Real.sqrt_nonneg _) (by positivity)
  let D (σ : LSMHigherSpinConfig n q) :=
    J * ∑ i, ((q : ℝ) / 2 - (σ i).val) * ((q : ℝ) / 2 - (σ (lsmLadderNext i)).val)
  exact lsm_higher_spin_opposite_twist_cost ψ hNorm D S lsmLadderTransfer
    (fun i σ => lsmHeisenbergLadderWeight J (σ i) (σ (lsmLadderNext i)))
    (|J| * ((q : ℝ) + 1) ^ 2) (by positivity) lsmLadderNext hDistinct hNext
    hTransfer (fun i σ _ => hWeight (σ i) (σ (lsmLadderNext i)))

end Coelestis.CondensedMatter
