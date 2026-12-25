import Coelestis.QuantumFieldTheory.RootedTreeBRSTBridge

/-! # QF-27 · Rooted-tree slice and BRST bridge on small inputs

Witness (W): a one-link tree with one extra edge and the non-constant gauge-invariant
observable `φ (U₀⁻¹ X)` (the loop holonomy), together with a nonzero graded BRST
differential on `2 × 2` integer matrices: the parity is conjugation by `D = diag(1, -1)`,
the ghost is the nilpotent `Q = E₁₂`, and `s z = Q z - (D z D) Q` is the graded commutator
with `Q`. The generators `a = diag(0, 1)`, `b = E₂₁`, `c = E₂₁ - E₁₂` are nonzero and satisfy
the BRST laws `s a = -b - [c, a]`, `s b = -(b c + c b)`, `s c = -c²`.
The conditional bridge is witnessed by the different-looking sequences `(n + 2)/(n + 1)` and
`1 + 1/(n + 1)` converging to `1`.

Known answers (K): `s c = 1`, `s a = E₁₂` and `s (a c) = s a * c + a * s c` evaluated as
concrete matrices; the BRST square of the word `a c` vanishes although `s (a c) ≠ 0`.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

private abbrev BMat := Matrix (Fin 2) (Fin 2) ℤ

private def parD : BMat := !![1, 0; 0, -1]
private def ghostQ : BMat := !![0, 1; 0, 0]
private def genA : BMat := !![0, 0; 0, 1]
private def genB : BMat := !![0, 0; 1, 0]
private def genC : BMat := !![0, -1; 1, 0]

private theorem parD_sq : parD * parD = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parD, Matrix.mul_apply, Fin.sum_univ_two]

private theorem parD_ghost : parD * ghostQ * parD = -ghostQ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [parD, ghostQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Parity: `x ∈ brstGrade p` iff `D x D = ± x`. -/
private def brstGrade (p : Bool) : Set BMat :=
  {x | parD * x * parD = if p then -x else x}

/-- Graded commutator with the ghost `Q`. -/
private def brstS : BMat →+ BMat where
  toFun z := ghostQ * z - parD * z * parD * ghostQ
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]; abel

private theorem brstS_apply (z : BMat) :
    brstS z = ghostQ * z - parD * z * parD * ghostQ := rfl

private theorem par_mul (x y : BMat) :
    parD * (x * y) * parD = (parD * x * parD) * (parD * y * parD) := by
  calc parD * (x * y) * parD = parD * x * 1 * y * parD := by noncomm_ring
    _ = parD * x * (parD * parD) * y * parD := by rw [parD_sq]
    _ = _ := by noncomm_ring

private theorem par_ghost_mul (x : BMat) :
    parD * (ghostQ * x) * parD = -(ghostQ * (parD * x * parD)) := by
  rw [par_mul, parD_ghost, neg_mul]

private theorem par_mul_ghost (x : BMat) :
    parD * (x * ghostQ) * parD = -((parD * x * parD) * ghostQ) := by
  rw [par_mul, parD_ghost, mul_neg]

private theorem par_par (x : BMat) : parD * (parD * x * parD) * parD = x := by
  calc parD * (parD * x * parD) * parD = (parD * parD) * x * (parD * parD) := by noncomm_ring
    _ = x := by rw [parD_sq, one_mul, mul_one]

private theorem brst_degree (p : Bool) {x : BMat} (hx : x ∈ brstGrade p) :
    brstS x ∈ brstGrade (!p) := by
  simp only [brstGrade, Set.mem_ofPred_eq] at hx ⊢
  have hlin : parD * (brstS x) * parD =
      parD * (ghostQ * x) * parD - parD * ((parD * x * parD) * ghostQ) * parD := by
    rw [brstS_apply]; noncomm_ring
  rw [hlin, par_ghost_mul, par_mul_ghost, par_par, brstS_apply]
  cases p
  · have hx' : parD * x * parD = x := by simpa using hx
    simp only [Bool.not_false, ite_true]
    rw [hx']
    noncomm_ring
  · have hx' : parD * x * parD = -x := by simpa using hx
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [hx']
    noncomm_ring

private theorem brst_leibniz (p : Bool) {x : BMat} (hx : x ∈ brstGrade p) (y : BMat) :
    brstS (x * y) = if p then brstS x * y - x * brstS y else brstS x * y + x * brstS y := by
  simp only [brstGrade, Set.mem_ofPred_eq] at hx
  simp only [brstS_apply, par_mul, hx]
  cases p <;> simp <;> noncomm_ring

private theorem genA_even : genA ∈ brstGrade false := by
  simp only [brstGrade, Set.mem_ofPred_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [parD, genA, Matrix.mul_apply, Fin.sum_univ_two]

private theorem genB_odd : genB ∈ brstGrade true := by
  simp only [brstGrade, Set.mem_ofPred_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [parD, genB, Matrix.mul_apply, Fin.sum_univ_two]

private theorem genC_odd : genC ∈ brstGrade true := by
  simp only [brstGrade, Set.mem_ofPred_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [parD, genC, Matrix.mul_apply, Fin.sum_univ_two]

-- Known answer: `s c = 1`, the ghost law `s c = -c²` at this nonzero ghost.
example : brstS genC = 1 ∧ brstS genC = -(genC * genC) := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [brstS_apply, parD, ghostQ, genC, Matrix.mul_apply, Fin.sum_univ_two]

private theorem brst_A : brstS genA = -genB - (genC * genA - genA * genC) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [brstS_apply, parD, ghostQ, genA, genB, genC, Matrix.mul_apply, Fin.sum_univ_two]

private theorem brst_B : brstS genB = -(genB * genC + genC * genB) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [brstS_apply, parD, ghostQ, genB, genC, Matrix.mul_apply, Fin.sum_univ_two]

private theorem brst_C : brstS genC = -(genC * genC) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [brstS_apply, parD, ghostQ, genC, Matrix.mul_apply, Fin.sum_univ_two]

private theorem brst_one : brstS 1 = 0 := by
  rw [brstS_apply, mul_one, mul_one, parD_sq, one_mul, sub_self]

-- Known answer: `s a = E₁₂`, and the differential is nonzero on the word `a c`.
example : brstS genA = !![0, 1; 0, 0] ∧ brstS (genA * genC) = !![1, 0; 0, 1] := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [brstS_apply, parD, ghostQ, genA, genC, Matrix.mul_apply, Fin.sum_univ_two]

private theorem words_letters :
    ∀ i ∈ ({()} : Finset Unit), ∀ x ∈ ([genA, genC, genB] : List BMat),
      x = genA ∨ x = genB ∨ x = genC := by
  intro _ _ x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

-- Witness (W): non-constant invariant holonomy observable and a nonzero BRST differential.
example {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] (φ : G → ℝ) (hφ : Measurable φ) :
    (∫ p, φ ((p.1 0)⁻¹ * p.2 ())
        ∂((Measure.pi fun _ : Fin 1 => ν).prod (Measure.pi fun _ : Unit => ν))) =
      ∫ X, φ (((1 : Fin 1 → G) 0)⁻¹ * X ()) ∂(Measure.pi fun _ : Unit => ν) ∧
      brstS (brstS (∑ i ∈ ({()} : Finset Unit), (5 : ℤ) • ([genA, genC, genB] : List BMat).prod))
        = 0 :=
  rooted_tree_brst_slice_bridge ν (fun _ => 0) (fun _ => Nat.zero_le _)
    (fun _ : Unit => (1 : Fin 2)) (fun _ => 0) (fun p => φ ((p.1 0)⁻¹ * p.2 ()))
    (hφ.comp (((measurable_pi_apply 0).comp measurable_fst).inv.mul
      ((measurable_pi_apply ()).comp measurable_snd)))
    (fun U X g hg => by
      simp only [Fin.val_zero, zero_add, Fin.val_one, hg, inv_one, mul_one]
      congr 1
      group)
    brstS brstGrade brst_degree brst_leibniz {()} (fun _ => [genA, genC, genB]) (fun _ => 5)
    genA genB genC genA_even genB_odd genC_odd brst_A brst_B brst_C brst_one words_letters

-- Witness (W) of the conditional bridge: different finite sequences with the common limit `1`.
example :
    (1 : ℝ) = 1 ∧
      brstS (brstS (∑ i ∈ ({0} : Finset ℕ),
        (5 : ℤ) • ([genA, genC, genB] : List BMat).prod)) = 0 := by
  have hJac : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hFinite : ∀ n : ℕ, ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hSlice : Tendsto (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [hFinite] using hJac
  have h := finite_to_conditional_continuum_brst_bridge (R := BMat)
    (fun n : ℕ => ((n : ℝ) + 2) / ((n : ℝ) + 1)) (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) 1 1
    hFinite hSlice hJac brstS brstGrade brst_degree brst_leibniz
    ({0} : Finset ℕ) (fun _ => [genA, genC, genB]) (fun _ => 5)
    genA genB genC genA_even genB_odd genC_odd brst_A brst_B brst_C brst_one
    (by
      intro _ _ x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h))
  exact h

end Coelestis.QuantumFieldTheory
