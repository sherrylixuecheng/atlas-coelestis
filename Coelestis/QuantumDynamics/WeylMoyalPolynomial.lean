import Mathlib

/-!
# Weyl correspondence and Moyal evolution for polynomial symbols (QD-13)

Theory. Weyl quantization sends a phase-space function `f(x, p)` to an operator `Ŵ(f)`; the Moyal
star product `⋆` is the product of symbols that corresponds to the operator product, and the
Moyal bracket `{f, g}_M = (f ⋆ g - g ⋆ f) / (iħ)` corresponds to the commutator. A symbol whose
operator obeys the von Neumann equation therefore evolves by the Moyal bracket.

Version (algebraic, one degree of freedom, polynomial symbols).
* Symbols are complex polynomials in `x` (variable `0`) and `p` (variable `1`).
* Operators act on the polynomial wavefunctions `ℂ[x]`: `x̂ψ = xψ`, `p̂ψ = -iħ ψ'`, so
  `[x̂, p̂] = iħ` (`posOp_momOp_commutator`, proved, not assumed). `ħ` is a real parameter;
  results that divide by `iħ` assume `ħ ≠ 0`.
* `Ŵ(x^a p^b)` is the symmetric (Weyl) ordering in McCoy's form
  `2^{-a} ∑ₖ C(a,k) x̂ᵏ p̂ᵇ x̂^(a-k)`, extended linearly. `weylQuant_linear_pow` proves that this is
  Weyl ordering: `Ŵ((αx + βp)ⁿ) = (αx̂ + βp̂)ⁿ`.
* The star product is its explicit phase-space formula
  `f ⋆ g = ∑ₙ (iħ/2)ⁿ/n! ∑ₖ (-1)ᵏ C(n,k) (∂ₓ^(n-k) ∂ₚᵏ f)(∂ₓᵏ ∂ₚ^(n-k) g)`, a finite sum for
  polynomials (`moyalTerm_eq_zero_of_totalDegree_lt`).

Results.
* `weylQuant_moyalStar`: `Ŵ(f ⋆ g) = Ŵ(f) Ŵ(g)` for all polynomial symbols (the full
  homomorphism), with `weylQuant_one` and `weylQuant_injective` (for `ħ ≠ 0`): the Weyl map is an
  algebra isomorphism from the Moyal algebra onto its image. `moyalStar_assoc` follows.
* `weylQuant_moyalBracket`: the Moyal bracket is the symbol of `(iħ)⁻¹ [Ŵ f, Ŵ g]`.
* `moyalBracket_eq_poisson_add`: `{f, g}_M = {f, g} + ħ² R(f, g)` with an explicit polynomial
  remainder `moyalRemainder`; the remainder vanishes, so the Moyal bracket is exactly the Poisson
  bracket, when either argument has total degree at most two.
* `moyal_evolution`: if a path of symbols `ρ(t)` has coefficient-wise time derivative `ρdot(t)` and
  `iħ Ŵ(ρdot t) = [Ŵ H, Ŵ(ρ t)]` (the von Neumann equation in this algebra), then
  `∂ₜ ρ = {H, ρ}_M` coefficient by coefficient.

Proof sketch. The order-`n` Moyal terms satisfy a Pascal recurrence, which gives the Leibniz rule for
`∂ₓ, ∂ₚ` and the rules `(x f) ⋆ g = x (f ⋆ g) + (iħ/2) f ⋆ ∂ₚ g`, `(p f) ⋆ g = p (f ⋆ g) - (iħ/2) f ⋆ ∂ₓ g`.
On the operator side, binomial sums and `[x̂, p̂] = iħ` give `Ŵ(x h) = x̂ Ŵ(h) - (iħ/2) Ŵ(∂ₚ h)` and
`Ŵ(p h) = p̂ Ŵ(h) + (iħ/2) Ŵ(∂ₓ h)`. Induction over the monomials `xᵃ pᵇ` then proves the
homomorphism. Injectivity uses `[x̂, Ŵ f] = iħ Ŵ(∂ₚ f)`, `[p̂, Ŵ f] = -iħ Ŵ(∂ₓ f)` and induction on degree.

Not covered: Wigner functions of `L²` states, the integral (Groenewold) form of the star product,
non-polynomial or Schwartz symbols, several degrees of freedom, and time derivatives of operators
in an operator topology (the operator derivative is represented by `Ŵ(ρdot t)`).

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MvPolynomial Finset

/-- Polynomial phase-space symbols `f(x, p)`; variable `0` is `x`, variable `1` is `p`. -/
abbrev PhaseSym := MvPolynomial (Fin 2) ℂ

/-- The partial derivatives `∂ₓ` and `∂ₚ` as linear maps on symbols. -/
noncomputable def symDX : PhaseSym →ₗ[ℂ] PhaseSym :=
  (pderiv 0 : Derivation ℂ PhaseSym PhaseSym).toLinearMap
noncomputable def symDP : PhaseSym →ₗ[ℂ] PhaseSym :=
  (pderiv 1 : Derivation ℂ PhaseSym PhaseSym).toLinearMap

/-- Mixed partial derivative `∂ₓᵃ ∂ₚᵇ`. -/
noncomputable def iterPDeriv (a b : ℕ) : PhaseSym →ₗ[ℂ] PhaseSym := symDX ^ a * symDP ^ b

/-- Order-`n` bidifferential term of the Moyal product,
`∑ₖ (-1)ᵏ C(n,k) (∂ₓ^(n-k) ∂ₚᵏ f)(∂ₓᵏ ∂ₚ^(n-k) g)`. -/
noncomputable def moyalTerm (n : ℕ) (f g : PhaseSym) : PhaseSym :=
  ∑ k ∈ range (n + 1), ((-1 : ℂ) ^ k * (n.choose k : ℂ)) •
    (iterPDeriv (n - k) k f * iterPDeriv k (n - k) g)

/-- The Moyal series `∑_{n ≤ N} cⁿ / n! · moyalTerm n f g`, truncated at order `N`. -/
noncomputable def moyalStarN (c : ℂ) (N : ℕ) (f g : PhaseSym) : PhaseSym :=
  ∑ n ∈ range (N + 1), (c ^ n / (n.factorial : ℂ)) • moyalTerm n f g

/-- The Moyal star product `f ⋆ g = ∑ₙ (iħ/2)ⁿ / n! · moyalTerm n f g`. The series is cut at
`n = totalDegree f`; `moyalTerm_eq_zero_of_totalDegree_lt` shows that every later term vanishes,
so this is the full phase-space formula. -/
noncomputable def moyalStar (ħ : ℝ) (f g : PhaseSym) : PhaseSym :=
  moyalStarN (Complex.I * ħ / 2) f.totalDegree f g

private lemma symDX_apply (f : PhaseSym) : symDX f = pderiv 0 f := rfl
private lemma symDP_apply (f : PhaseSym) : symDP f = pderiv 1 f := rfl

private lemma symDX_comm_symDP : Commute symDX symDP := by
  refine LinearMap.ext fun f => ?_
  simp only [mul_apply_eq_comp, symDX_apply, symDP_apply]
  exact pderiv_comm 0 1 f

private lemma iterPDeriv_zero_zero (f : PhaseSym) : iterPDeriv 0 0 f = f := by
  simp [iterPDeriv]

private lemma iterPDeriv_succ_left (a b : ℕ) (f : PhaseSym) :
    iterPDeriv (a + 1) b f = iterPDeriv a b (pderiv 0 f) := by
  have hComm : symDX * symDP ^ b = symDP ^ b * symDX := (symDX_comm_symDP.pow_right b).eq
  simp only [iterPDeriv, pow_succ, ← symDX_apply]
  rw [mul_assoc, hComm, ← mul_assoc]; rfl

private lemma iterPDeriv_succ_right (a b : ℕ) (f : PhaseSym) :
    iterPDeriv a (b + 1) f = iterPDeriv a b (pderiv 1 f) := by
  simp only [iterPDeriv, pow_succ, ← symDP_apply]
  rw [← mul_assoc]; rfl

/-- Pascal's rule inside a sum. -/
private lemma sum_range_choose_succ {M : Type*} [AddCommMonoid M] (u : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), (n + 1).choose k • u k =
      ∑ k ∈ range (n + 1), n.choose k • u k + ∑ k ∈ range (n + 1), n.choose k • u (k + 1) := by
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_succ_succ, add_smul, sum_add_distrib, Nat.choose_zero_right, one_smul]
  rw [sum_range_succ' (fun k => n.choose k • u k) n, sum_range_succ (fun k => n.choose (k + 1) • u (k + 1)) n]
  simp only [Nat.choose_succ_self, zero_smul, add_zero, Nat.choose_zero_right, one_smul]
  abel

private lemma moyalTerm_zero (f g : PhaseSym) : moyalTerm 0 f g = f * g := by
  simp [moyalTerm, iterPDeriv]

private lemma natCast_smul_sym (m : ℕ) (x : PhaseSym) : ((m : ℂ)) • x = m • x :=
  Nat.cast_smul_eq_nsmul ℂ m x

private noncomputable def moyalSummand (n : ℕ) (f g : PhaseSym) (k : ℕ) : PhaseSym :=
  ((-1 : ℂ) ^ k) • (iterPDeriv (n - k) k f * iterPDeriv k (n - k) g)

private lemma moyalTerm_eq_summand (n : ℕ) (f g : PhaseSym) :
    moyalTerm n f g = ∑ k ∈ range (n + 1), n.choose k • moyalSummand n f g k := by
  unfold moyalTerm moyalSummand
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul, natCast_smul_sym, smul_comm]

private lemma moyalTerm_succ (n : ℕ) (f g : PhaseSym) :
    moyalTerm (n + 1) f g =
      moyalTerm n (pderiv 0 f) (pderiv 1 g) - moyalTerm n (pderiv 1 f) (pderiv 0 g) := by
  have hA : ∑ k ∈ range (n + 1), n.choose k • moyalSummand (n + 1) f g k =
      moyalTerm n (pderiv 0 f) (pderiv 1 g) := by
    rw [moyalTerm_eq_summand]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hSub : n + 1 - k = (n - k) + 1 := by omega
    unfold moyalSummand
    rw [hSub, iterPDeriv_succ_left, iterPDeriv_succ_right]
  have hB : ∑ k ∈ range (n + 1), n.choose k • moyalSummand (n + 1) f g (k + 1) =
      -moyalTerm n (pderiv 1 f) (pderiv 0 g) := by
    rw [moyalTerm_eq_summand, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hSub : n + 1 - (k + 1) = n - k := by omega
    unfold moyalSummand
    rw [hSub, iterPDeriv_succ_right, iterPDeriv_succ_left, pow_succ,
      mul_neg_one, neg_smul, smul_neg]
  rw [moyalTerm_eq_summand, sum_range_choose_succ, hA, hB, sub_eq_add_neg]

private lemma moyalTerm_add_left (n : ℕ) (f f' g : PhaseSym) :
    moyalTerm n (f + f') g = moyalTerm n f g + moyalTerm n f' g := by
  simp only [moyalTerm, map_add, add_mul, smul_add, sum_add_distrib]

private lemma moyalTerm_smul_left (n : ℕ) (r : ℂ) (f g : PhaseSym) :
    moyalTerm n (r • f) g = r • moyalTerm n f g := by
  simp only [moyalTerm, map_smul, smul_mul_assoc, smul_sum]
  exact sum_congr rfl fun k _ => smul_comm _ _ _

private lemma moyalTerm_zero_left (n : ℕ) (g : PhaseSym) : moyalTerm n 0 g = 0 := by
  simp [moyalTerm]

private lemma moyalTerm_swap (n : ℕ) (f g : PhaseSym) :
    moyalTerm n g f = ((-1 : ℂ) ^ n) • moyalTerm n f g := by
  induction n generalizing f g with
  | zero => simp [moyalTerm_zero, mul_comm]
  | succ n ih =>
    rw [moyalTerm_succ, moyalTerm_succ, ih (pderiv 1 f) (pderiv 0 g), ih (pderiv 0 f) (pderiv 1 g),
      pow_succ, mul_neg_one, neg_smul, smul_sub]
    abel

private lemma totalDegree_pderiv_le (i : Fin 2) (f : PhaseSym) (d : ℕ) (hDeg : f.totalDegree ≤ d + 1) :
    (pderiv i f).totalDegree ≤ d := by
  classical
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_pderiv] at hm
  have hMem : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff]; intro h0; exact hm (by rw [h0, zero_mul])
  have hLe := le_totalDegree hMem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hLe
  omega

theorem moyalTerm_eq_zero_of_totalDegree_lt (n : ℕ) (f g : PhaseSym) (hDeg : f.totalDegree < n) :
    moyalTerm n f g = 0 := by
  induction n generalizing f g with
  | zero => omega
  | succ n ih =>
    rw [moyalTerm_succ]
    rcases n with _ | m
    · have hC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      rw [hC, pderiv_C, pderiv_C, moyalTerm_zero_left, moyalTerm_zero_left, sub_zero]
    · rw [ih _ _ (lt_of_le_of_lt (totalDegree_pderiv_le 0 f m (by omega)) (by omega)),
        ih _ _ (lt_of_le_of_lt (totalDegree_pderiv_le 1 f m (by omega)) (by omega)), sub_zero]

private lemma moyalStarN_add_steps (c : ℂ) (N k : ℕ) (f g : PhaseSym) (hDeg : f.totalDegree ≤ N) :
    moyalStarN c (N + k) f g = moyalStarN c N f g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold moyalStarN at ih ⊢
    rw [show N + (k + 1) + 1 = (N + k + 1) + 1 by omega, sum_range_succ,
      moyalTerm_eq_zero_of_totalDegree_lt _ _ _ (by omega), smul_zero, add_zero, ih]

theorem moyalStar_eq_moyalStarN (ħ : ℝ) (N : ℕ) (f g : PhaseSym) (hDeg : f.totalDegree ≤ N) :
    moyalStar ħ f g = moyalStarN (Complex.I * ħ / 2) N f g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hDeg
  rw [moyalStarN_add_steps _ _ _ _ _ le_rfl]; rfl

private lemma moyalStarN_add_left (c : ℂ) (N : ℕ) (f f' g : PhaseSym) :
    moyalStarN c N (f + f') g = moyalStarN c N f g + moyalStarN c N f' g := by
  simp only [moyalStarN, moyalTerm_add_left, smul_add, sum_add_distrib]

private lemma moyalStarN_smul_left (c : ℂ) (N : ℕ) (r : ℂ) (f g : PhaseSym) :
    moyalStarN c N (r • f) g = r • moyalStarN c N f g := by
  simp only [moyalStarN, moyalTerm_smul_left, smul_sum]
  exact sum_congr rfl fun k _ => smul_comm _ _ _

private lemma moyalStar_add_left (ħ : ℝ) (f f' g : PhaseSym) :
    moyalStar ħ (f + f') g = moyalStar ħ f g + moyalStar ħ f' g := by
  have hDeg := totalDegree_add f f'
  rw [moyalStar_eq_moyalStarN ħ (f.totalDegree + f'.totalDegree) _ _ (by omega),
    moyalStar_eq_moyalStarN ħ (f.totalDegree + f'.totalDegree) f _ (by omega),
    moyalStar_eq_moyalStarN ħ (f.totalDegree + f'.totalDegree) f' _ (by omega),
    moyalStarN_add_left]

private lemma moyalStar_smul_left (ħ : ℝ) (r : ℂ) (f g : PhaseSym) :
    moyalStar ħ (r • f) g = r • moyalStar ħ f g := by
  rw [moyalStar_eq_moyalStarN ħ f.totalDegree _ _ (totalDegree_smul_le r f),
    moyalStar_eq_moyalStarN ħ f.totalDegree f _ le_rfl, moyalStarN_smul_left]

private lemma one_moyalStar (ħ : ℝ) (g : PhaseSym) : moyalStar ħ 1 g = g := by
  simp [moyalStar, moyalStarN, totalDegree_one, moyalTerm_zero]

private lemma pderiv_moyalTerm (i : Fin 2) (n : ℕ) (f g : PhaseSym) :
    pderiv i (moyalTerm n f g) = moyalTerm n (pderiv i f) g + moyalTerm n f (pderiv i g) := by
  induction n generalizing f g with
  | zero => simp only [moyalTerm_zero, pderiv_mul]
  | succ n ih =>
    simp only [moyalTerm_succ, map_sub, ih, pderiv_comm i 0, pderiv_comm i 1]
    abel

private lemma pderiv_moyalStar (ħ : ℝ) (i : Fin 2) (f g : PhaseSym) :
    pderiv i (moyalStar ħ f g) = moyalStar ħ (pderiv i f) g + moyalStar ħ f (pderiv i g) := by
  have hDeg := totalDegree_pderiv_le i f f.totalDegree (by omega)
  rw [moyalStar_eq_moyalStarN ħ f.totalDegree (pderiv i f) g (by omega),
    moyalStar_eq_moyalStarN ħ f.totalDegree f g le_rfl,
    moyalStar_eq_moyalStarN ħ f.totalDegree f (pderiv i g) le_rfl]
  simp only [moyalStarN, map_sum, Derivation.map_smul, pderiv_moyalTerm, smul_add, sum_add_distrib]

private lemma pderiv0_X0_mul (f : PhaseSym) : pderiv 0 (X 0 * f) = f + X 0 * pderiv 0 f := by
  simp; ring

private lemma pderiv1_X0_mul (f : PhaseSym) : pderiv 1 (X 0 * f) = X 0 * pderiv 1 f := by simp

private lemma pderiv0_X1_mul (f : PhaseSym) : pderiv 0 (X 1 * f) = X 1 * pderiv 0 f := by simp

private lemma pderiv1_X1_mul (f : PhaseSym) : pderiv 1 (X 1 * f) = f + X 1 * pderiv 1 f := by
  simp; ring

private lemma moyalTerm_X0_mul (n : ℕ) (f g : PhaseSym) :
    moyalTerm (n + 1) (X 0 * f) g =
      X 0 * moyalTerm (n + 1) f g + ((n : ℂ) + 1) • moyalTerm n f (pderiv 1 g) := by
  induction n generalizing f g with
  | zero =>
    simp only [moyalTerm_succ, moyalTerm_zero, pderiv0_X0_mul, pderiv1_X0_mul]
    simp; ring
  | succ n ih =>
    rw [moyalTerm_succ (n + 1) (X 0 * f) g, pderiv0_X0_mul, pderiv1_X0_mul, moyalTerm_add_left,
      ih, ih, moyalTerm_succ (n + 1) f g, moyalTerm_succ n f (pderiv 1 g), pderiv_comm 0 1 g]
    push_cast
    rw [mul_sub]
    module

private lemma moyalTerm_X1_mul (n : ℕ) (f g : PhaseSym) :
    moyalTerm (n + 1) (X 1 * f) g =
      X 1 * moyalTerm (n + 1) f g - ((n : ℂ) + 1) • moyalTerm n f (pderiv 0 g) := by
  induction n generalizing f g with
  | zero =>
    simp only [moyalTerm_succ, moyalTerm_zero, pderiv0_X1_mul, pderiv1_X1_mul]
    simp; ring
  | succ n ih =>
    rw [moyalTerm_succ (n + 1) (X 1 * f) g, pderiv0_X1_mul, pderiv1_X1_mul, moyalTerm_add_left,
      ih, ih, moyalTerm_succ (n + 1) f g, moyalTerm_succ n f (pderiv 0 g), pderiv_comm 0 1 g]
    push_cast
    rw [mul_sub]
    module

private lemma factorial_coeff (c : ℂ) (n : ℕ) :
    c ^ (n + 1) / ((n + 1).factorial : ℂ) * ((n : ℂ) + 1) = c * (c ^ n / (n.factorial : ℂ)) := by
  rw [Nat.factorial_succ]; push_cast
  have hFact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hSucc : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp; ring

private lemma moyalStarN_X0_mul (c : ℂ) (N : ℕ) (f g : PhaseSym) :
    moyalStarN c (N + 1) (X 0 * f) g =
      X 0 * moyalStarN c (N + 1) f g + c • moyalStarN c N f (pderiv 1 g) := by
  unfold moyalStarN
  rw [sum_range_succ' _ (N + 1), sum_range_succ' (fun n => (c ^ n / (n.factorial : ℂ)) • moyalTerm n f g) (N + 1)]
  have hTerm : ∀ i ∈ range (N + 1), (c ^ (i + 1) / ((i + 1).factorial : ℂ)) • moyalTerm (i + 1) (X 0 * f) g =
      X 0 * ((c ^ (i + 1) / ((i + 1).factorial : ℂ)) • moyalTerm (i + 1) f g) +
        c • ((c ^ i / (i.factorial : ℂ)) • moyalTerm i f (pderiv 1 g)) := by
    intro i _
    rw [moyalTerm_X0_mul, smul_add, smul_smul, factorial_coeff, mul_smul_comm, smul_smul]
  rw [sum_congr rfl hTerm, sum_add_distrib, ← mul_sum, ← smul_sum, moyalTerm_zero, moyalTerm_zero,
    mul_add, mul_smul_comm, mul_assoc]
  abel

private lemma moyalStarN_X1_mul (c : ℂ) (N : ℕ) (f g : PhaseSym) :
    moyalStarN c (N + 1) (X 1 * f) g =
      X 1 * moyalStarN c (N + 1) f g - c • moyalStarN c N f (pderiv 0 g) := by
  unfold moyalStarN
  rw [sum_range_succ' _ (N + 1), sum_range_succ' (fun n => (c ^ n / (n.factorial : ℂ)) • moyalTerm n f g) (N + 1)]
  have hTerm : ∀ i ∈ range (N + 1), (c ^ (i + 1) / ((i + 1).factorial : ℂ)) • moyalTerm (i + 1) (X 1 * f) g =
      X 1 * ((c ^ (i + 1) / ((i + 1).factorial : ℂ)) • moyalTerm (i + 1) f g) -
        c • ((c ^ i / (i.factorial : ℂ)) • moyalTerm i f (pderiv 0 g)) := by
    intro i _
    rw [moyalTerm_X1_mul, smul_sub, smul_smul, factorial_coeff, mul_smul_comm, smul_smul]
  rw [sum_congr rfl hTerm, sum_sub_distrib, ← mul_sum, ← smul_sum, moyalTerm_zero, moyalTerm_zero,
    mul_add, mul_smul_comm, mul_assoc]
  abel

private lemma totalDegree_X_mul_le (i : Fin 2) (f : PhaseSym) :
    (X i * f : PhaseSym).totalDegree ≤ f.totalDegree + 1 := by
  have hMul := totalDegree_mul (X i : PhaseSym) f
  rw [totalDegree_X] at hMul; omega

/-- Left multiplication of a symbol by `x` inside the Moyal product. -/
private lemma moyalStar_X0_mul (ħ : ℝ) (f g : PhaseSym) :
    moyalStar ħ (X 0 * f) g =
      X 0 * moyalStar ħ f g + (Complex.I * ħ / 2) • moyalStar ħ f (pderiv 1 g) := by
  rw [moyalStar_eq_moyalStarN ħ (f.totalDegree + 1) _ _ (totalDegree_X_mul_le 0 f),
    moyalStar_eq_moyalStarN ħ (f.totalDegree + 1) f g (by omega),
    moyalStar_eq_moyalStarN ħ f.totalDegree f _ le_rfl, moyalStarN_X0_mul]

/-- Left multiplication of a symbol by `p` inside the Moyal product. -/
private lemma moyalStar_X1_mul (ħ : ℝ) (f g : PhaseSym) :
    moyalStar ħ (X 1 * f) g =
      X 1 * moyalStar ħ f g - (Complex.I * ħ / 2) • moyalStar ħ f (pderiv 0 g) := by
  rw [moyalStar_eq_moyalStarN ħ (f.totalDegree + 1) _ _ (totalDegree_X_mul_le 1 f),
    moyalStar_eq_moyalStarN ħ (f.totalDegree + 1) f g (by omega),
    moyalStar_eq_moyalStarN ħ f.totalDegree f _ le_rfl, moyalStarN_X1_mul]

/-- Exchanging the factors of the Moyal product is the same as reversing the sign of `ħ`. -/
private lemma moyalStar_swap (ħ : ℝ) (f g : PhaseSym) :
    moyalStar ħ g f = moyalStar (-ħ) f g := by
  rw [moyalStar_eq_moyalStarN ħ (f.totalDegree + g.totalDegree) g f (by omega),
    moyalStar_eq_moyalStarN (-ħ) (f.totalDegree + g.totalDegree) f g (by omega)]
  unfold moyalStarN
  refine sum_congr rfl fun n _ => ?_
  rw [moyalTerm_swap, smul_smul]
  congr 1
  push_cast
  rw [show Complex.I * -(ħ : ℂ) / 2 = (-1) * (Complex.I * ħ / 2) by ring, mul_pow]
  ring

/-- Linear operators on the polynomial wavefunctions `ℂ[x]`. -/
abbrev PolyOp := Module.End ℂ (Polynomial ℂ)

/-- Position operator `x̂ ψ = x ψ`. -/
noncomputable def posOp : PolyOp := LinearMap.mulLeft ℂ (Polynomial.X : Polynomial ℂ)

/-- Momentum operator `p̂ ψ = -iħ ψ'`. -/
noncomputable def momOp (ħ : ℝ) : PolyOp := (-(Complex.I * ħ)) • Polynomial.derivative

private lemma posOp_apply (ψ : Polynomial ℂ) : posOp ψ = Polynomial.X * ψ := rfl

private lemma momOp_apply (ħ : ℝ) (ψ : Polynomial ℂ) :
    momOp ħ ψ = (-(Complex.I * ħ)) • Polynomial.derivative ψ := rfl

theorem posOp_momOp_commutator (ħ : ℝ) :
    posOp * momOp ħ - momOp ħ * posOp = (Complex.I * ħ) • (1 : PolyOp) := by
  refine LinearMap.ext fun ψ => ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, posOp_apply, momOp_apply, LinearMap.smul_apply,
    one_apply_eq_self, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, mul_smul_comm,
    smul_add]
  module

private lemma momOp_posOp (ħ : ℝ) :
    momOp ħ * posOp = posOp * momOp ħ - (Complex.I * ħ) • (1 : PolyOp) := by
  rw [← posOp_momOp_commutator]; abel

private lemma ring_sandwich {R : Type*} [Ring R] (x y P z : R) (hy : Commute x y) (hz : Commute x z) :
    x * (y * P * z) - y * P * z * x = y * (x * P - P * x) * z := by
  simp only [mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc x y, hy.eq, ← hz.eq]
  simp only [mul_assoc]

private lemma posOp_momOp_pow_commutator (ħ : ℝ) (b : ℕ) :
    posOp * momOp ħ ^ (b + 1) - momOp ħ ^ (b + 1) * posOp =
      (((b : ℂ) + 1) * (Complex.I * ħ)) • momOp ħ ^ b := by
  induction b with
  | zero => simp [posOp_momOp_commutator]
  | succ b ih =>
    have hSplit : posOp * momOp ħ ^ (b + 1 + 1) - momOp ħ ^ (b + 1 + 1) * posOp =
        (posOp * momOp ħ ^ (b + 1) - momOp ħ ^ (b + 1) * posOp) * momOp ħ +
          momOp ħ ^ (b + 1) * (posOp * momOp ħ - momOp ħ * posOp) := by
      simp only [pow_succ, mul_sub, sub_mul, mul_assoc]; abel
    rw [hSplit, ih, posOp_momOp_commutator, smul_mul_assoc, mul_smul_comm, mul_one, ← pow_succ]
    push_cast
    module

private lemma momOp_posOp_pow (ħ : ℝ) (k : ℕ) :
    momOp ħ * posOp ^ (k + 1) =
      posOp ^ (k + 1) * momOp ħ - (((k : ℂ) + 1) * (Complex.I * ħ)) • posOp ^ k := by
  induction k with
  | zero => simpa using momOp_posOp ħ
  | succ k ih =>
    have hSplit : momOp ħ * posOp ^ (k + 1 + 1) = momOp ħ * posOp ^ (k + 1) * posOp := by
      rw [mul_assoc, ← pow_succ]
    have hShift : posOp ^ (k + 1) * (momOp ħ * posOp) =
        posOp ^ (k + 1 + 1) * momOp ħ - (Complex.I * ħ) • posOp ^ (k + 1) := by
      rw [momOp_posOp, mul_sub, mul_smul_comm, mul_one, ← mul_assoc, ← pow_succ]
    rw [hSplit, ih, sub_mul, smul_mul_assoc, mul_assoc, hShift, ← pow_succ]
    push_cast
    module

/-- Pascal's rule inside a sum, with complex binomial weights. -/
private lemma sum_range_choose_succ_complex {M : Type*} [AddCommGroup M] [Module ℂ M] (u : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℂ) • u k =
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) • u k +
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) • u (k + 1) := by
  simp only [Nat.cast_smul_eq_nsmul]
  exact sum_range_choose_succ u n

/-- Unnormalised McCoy sum `∑ₖ C(a,k) x̂ᵏ p̂ᵇ x̂^(a-k)`. -/
noncomputable def weylSum (ħ : ℝ) (a b : ℕ) : PolyOp :=
  ∑ k ∈ range (a + 1), (a.choose k : ℂ) • (posOp ^ k * momOp ħ ^ b * posOp ^ (a - k))

/-- Weyl (symmetric) ordering of the monomial `x^a p^b`, in McCoy's form
`2^{-a} ∑ₖ C(a,k) x̂ᵏ p̂ᵇ x̂^(a-k)`. -/
noncomputable def weylMonoOp (ħ : ℝ) (a b : ℕ) : PolyOp :=
  ((2 : ℂ) ^ a)⁻¹ • weylSum ħ a b

private lemma weylSum_succ_left (ħ : ℝ) (a b : ℕ) :
    weylSum ħ (a + 1) b = weylSum ħ a b * posOp + posOp * weylSum ħ a b := by
  unfold weylSum
  rw [sum_range_choose_succ_complex (fun k => posOp ^ k * momOp ħ ^ b * posOp ^ (a + 1 - k)) a,
    sum_mul, mul_sum]
  have hA : ∀ k ∈ range (a + 1),
      (a.choose k : ℂ) • (posOp ^ k * momOp ħ ^ b * posOp ^ (a + 1 - k)) =
      (a.choose k : ℂ) • (posOp ^ k * momOp ħ ^ b * posOp ^ (a - k)) * posOp := by
    intro k hk
    have hk' : k ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show a + 1 - k = a - k + 1 by omega, pow_succ]
    simp only [smul_mul_assoc, mul_assoc]
  have hB : ∀ k ∈ range (a + 1),
      (a.choose k : ℂ) • (posOp ^ (k + 1) * momOp ħ ^ b * posOp ^ (a + 1 - (k + 1))) =
      posOp * (a.choose k : ℂ) • (posOp ^ k * momOp ħ ^ b * posOp ^ (a - k)) := by
    intro k _
    rw [show a + 1 - (k + 1) = a - k by omega, pow_succ']
    simp only [mul_smul_comm, mul_assoc]
  rw [sum_congr rfl hA, sum_congr rfl hB]

private lemma posOp_commutator_weylSum (ħ : ℝ) (a b : ℕ) :
    posOp * weylSum ħ a (b + 1) - weylSum ħ a (b + 1) * posOp =
      (((b : ℂ) + 1) * (Complex.I * ħ)) • weylSum ħ a b := by
  unfold weylSum
  rw [mul_sum, sum_mul, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hS := ring_sandwich posOp (posOp ^ k) (momOp ħ ^ (b + 1)) (posOp ^ (a - k))
    (Commute.self_pow posOp k) (Commute.self_pow posOp (a - k))
  rw [posOp_momOp_pow_commutator, mul_smul_comm, smul_mul_assoc] at hS
  rw [mul_smul_comm, smul_mul_assoc, smul_comm _ ((a.choose k : ℕ) : ℂ), ← hS]
  module

private lemma weylMonoOp_zero_right (ħ : ℝ) (a : ℕ) : weylMonoOp ħ a 0 = posOp ^ a := by
  unfold weylMonoOp weylSum
  have hTerm : ∀ k ∈ range (a + 1), (a.choose k : ℂ) • (posOp ^ k * momOp ħ ^ 0 * posOp ^ (a - k)) =
      (a.choose k : ℂ) • posOp ^ a := by
    intro k hk
    have hk' : k ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [pow_zero, mul_one, ← pow_add, Nat.add_sub_cancel' hk']
  have hSum : ∑ k ∈ range (a + 1), (a.choose k : ℂ) = 2 ^ a := by
    exact_mod_cast Nat.sum_range_choose a
  rw [sum_congr rfl hTerm, ← sum_smul, hSum, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

private lemma weylMonoOp_zero_left (ħ : ℝ) (b : ℕ) : weylMonoOp ħ 0 b = momOp ħ ^ b := by
  simp [weylMonoOp, weylSum]

private lemma weylMonoOp_succ_left (ħ : ℝ) (a b : ℕ) :
    weylMonoOp ħ (a + 1) b =
      posOp * weylMonoOp ħ a b - (Complex.I * ħ / 2 * b) • weylMonoOp ħ a (b - 1) := by
  rcases b with _ | b
  · rw [weylMonoOp_zero_right, weylMonoOp_zero_right, pow_succ']; simp
  · unfold weylMonoOp
    rw [weylSum_succ_left]
    have hc := posOp_commutator_weylSum ħ a b
    have hSx : weylSum ħ a (b + 1) * posOp =
        posOp * weylSum ħ a (b + 1) - (((b : ℂ) + 1) * (Complex.I * ħ)) • weylSum ħ a b := by
      rw [← hc]; abel
    rw [hSx, Nat.add_sub_cancel, mul_smul_comm, pow_succ]
    push_cast
    module

private lemma momOp_mul_weylSum (ħ : ℝ) (a b : ℕ) :
    momOp ħ * weylSum ħ (a + 1) b =
      weylSum ħ (a + 1) (b + 1) - (((a : ℂ) + 1) * (Complex.I * ħ)) • weylSum ħ a b := by
  unfold weylSum
  rw [mul_sum, sum_range_succ' (fun k => momOp ħ * (((a + 1).choose k : ℂ) •
      (posOp ^ k * momOp ħ ^ b * posOp ^ (a + 1 - k)))),
    sum_range_succ' (fun k => (((a + 1).choose k : ℂ) •
      (posOp ^ k * momOp ħ ^ (b + 1) * posOp ^ (a + 1 - k))))]
  have hTerm : ∀ j ∈ range (a + 1),
      momOp ħ * (((a + 1).choose (j + 1) : ℂ) •
        (posOp ^ (j + 1) * momOp ħ ^ b * posOp ^ (a + 1 - (j + 1)))) =
        ((a + 1).choose (j + 1) : ℂ) •
          (posOp ^ (j + 1) * momOp ħ ^ (b + 1) * posOp ^ (a + 1 - (j + 1))) -
          (((a : ℂ) + 1) * (Complex.I * ħ)) •
            ((a.choose j : ℂ) • (posOp ^ j * momOp ħ ^ b * posOp ^ (a - j))) := by
    intro j _
    have hChoose : ((a + 1).choose (j + 1) : ℂ) * (((j : ℂ) + 1) * (Complex.I * ħ)) =
        ((a : ℂ) + 1) * (Complex.I * ħ) * (a.choose j : ℂ) := by
      have hC : ((a : ℂ) + 1) * (a.choose j : ℂ) = ((a + 1).choose (j + 1) : ℂ) * ((j : ℂ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq a j
      linear_combination -(Complex.I * ħ) * hC
    rw [show a + 1 - (j + 1) = a - j by omega, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      momOp_posOp_pow, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (posOp ^ (j + 1)) (momOp ħ), ← pow_succ']
    simp only [smul_sub, smul_smul, hChoose]
  have hZero : momOp ħ * (((a + 1).choose 0 : ℂ) • (posOp ^ 0 * momOp ħ ^ b * posOp ^ (a + 1 - 0))) =
      ((a + 1).choose 0 : ℂ) • (posOp ^ 0 * momOp ħ ^ (b + 1) * posOp ^ (a + 1 - 0)) := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero, one_mul, Nat.sub_zero]
    rw [← mul_assoc, ← pow_succ']
  rw [sum_congr rfl hTerm, sum_sub_distrib, ← smul_sum, hZero]
  abel

private lemma weylMonoOp_succ_right (ħ : ℝ) (a b : ℕ) :
    weylMonoOp ħ a (b + 1) =
      momOp ħ * weylMonoOp ħ a b + (Complex.I * ħ / 2 * a) • weylMonoOp ħ (a - 1) b := by
  rcases a with _ | a
  · rw [weylMonoOp_zero_left, weylMonoOp_zero_left, pow_succ']; simp
  · unfold weylMonoOp
    rw [mul_smul_comm, momOp_mul_weylSum, Nat.add_sub_cancel, pow_succ]
    push_cast
    module

/-- Weyl quantization of polynomial phase-space symbols: the linear map sending the monomial
`x^a p^b` to its symmetric (Weyl) ordering `weylMonoOp ħ a b`. -/
noncomputable def weylQuant (ħ : ℝ) : PhaseSym →ₗ[ℂ] PolyOp :=
  (basisMonomials (Fin 2) ℂ).constr ℂ fun s => weylMonoOp ħ (s 0) (s 1)

private lemma weylQuant_monomial (ħ : ℝ) (s : Fin 2 →₀ ℕ) (r : ℂ) :
    weylQuant ħ (monomial s r) = r • weylMonoOp ħ (s 0) (s 1) := by
  have hBasis : basisMonomials (Fin 2) ℂ s = monomial s 1 := by simp
  have hMono : (monomial s r : PhaseSym) = r • basisMonomials (Fin 2) ℂ s := by
    rw [hBasis, smul_monomial, smul_eq_mul, mul_one]
  rw [hMono, map_smul, weylQuant, Module.Basis.constr_basis]

theorem weylQuant_one (ħ : ℝ) : weylQuant ħ 1 = 1 := by
  rw [← C_1, C_apply, weylQuant_monomial, one_smul]
  simp [weylMonoOp_zero_right]

private lemma weylQuant_X0_mul (ħ : ℝ) (h : PhaseSym) :
    weylQuant ħ (X 0 * h) =
      posOp * weylQuant ħ h - (Complex.I * ħ / 2) • weylQuant ħ (pderiv 1 h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial s r =>
    have hMul : (X 0 * monomial s r : PhaseSym) = monomial (s + Finsupp.single 0 1) r := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    have e1 : ((s + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) = s 0 + 1 := by simp
    have e2 : ((s + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = s 1 := by simp
    have e3 : ((s - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) = s 0 := by simp
    have e4 : ((s - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = s 1 - 1 := by simp
    rw [hMul, pderiv_monomial, weylQuant_monomial, weylQuant_monomial, weylQuant_monomial,
      e1, e2, e3, e4, weylMonoOp_succ_left, mul_smul_comm]
    module
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, hp, hq, map_add, map_add, mul_add]
    module

private lemma weylQuant_X1_mul (ħ : ℝ) (h : PhaseSym) :
    weylQuant ħ (X 1 * h) =
      momOp ħ * weylQuant ħ h + (Complex.I * ħ / 2) • weylQuant ħ (pderiv 0 h) := by
  induction h using MvPolynomial.induction_on' with
  | monomial s r =>
    have hMul : (X 1 * monomial s r : PhaseSym) = monomial (s + Finsupp.single 1 1) r := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    have e1 : ((s + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) = s 0 := by simp
    have e2 : ((s + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = s 1 + 1 := by simp
    have e3 : ((s - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0) = s 0 - 1 := by simp
    have e4 : ((s - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1) = s 1 := by simp
    rw [hMul, pderiv_monomial, weylQuant_monomial, weylQuant_monomial, weylQuant_monomial,
      e1, e2, e3, e4, weylMonoOp_succ_right, mul_smul_comm]
    module
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, hp, hq, map_add, map_add, mul_add]
    module

theorem weylQuant_X0 (ħ : ℝ) : weylQuant ħ (X 0) = posOp := by
  simpa [weylQuant_one] using weylQuant_X0_mul ħ 1

theorem weylQuant_X1 (ħ : ℝ) : weylQuant ħ (X 1) = momOp ħ := by
  simpa [weylQuant_one] using weylQuant_X1_mul ħ 1

private def WeylMult (ħ : ℝ) (f : PhaseSym) : Prop :=
  ∀ g, weylQuant ħ (moyalStar ħ f g) = weylQuant ħ f * weylQuant ħ g

private lemma weylMult_one (ħ : ℝ) : WeylMult ħ 1 := fun g => by
  rw [one_moyalStar, weylQuant_one, one_mul]

private lemma weylMult_add (ħ : ℝ) {f f' : PhaseSym} (hf : WeylMult ħ f) (hf' : WeylMult ħ f') :
    WeylMult ħ (f + f') := fun g => by
  rw [moyalStar_add_left, map_add, map_add, hf g, hf' g, add_mul]

private lemma weylMult_smul (ħ : ℝ) (r : ℂ) {f : PhaseSym} (hf : WeylMult ħ f) :
    WeylMult ħ (r • f) := fun g => by
  rw [moyalStar_smul_left, map_smul, map_smul, hf g, smul_mul_assoc]

private lemma weylMult_zero (ħ : ℝ) : WeylMult ħ 0 := by
  simpa using weylMult_smul ħ 0 (weylMult_one ħ)

private lemma weylMult_X0_mul (ħ : ℝ) {f : PhaseSym} (hf : WeylMult ħ f)
    (hDf : WeylMult ħ (pderiv 1 f)) : WeylMult ħ (X 0 * f) := fun g => by
  rw [moyalStar_X0_mul, map_add, map_smul, weylQuant_X0_mul ħ (moyalStar ħ f g), hf g,
    pderiv_moyalStar, map_add, hDf g, hf (pderiv 1 g), weylQuant_X0_mul ħ f, sub_mul,
    smul_mul_assoc, mul_assoc]
  module

private lemma weylMult_X1_mul (ħ : ℝ) {f : PhaseSym} (hf : WeylMult ħ f)
    (hDf : WeylMult ħ (pderiv 0 f)) : WeylMult ħ (X 1 * f) := fun g => by
  rw [moyalStar_X1_mul, map_sub, map_smul, weylQuant_X1_mul ħ (moyalStar ħ f g), hf g,
    pderiv_moyalStar, map_add, hDf g, hf (pderiv 0 g), weylQuant_X1_mul ħ f, add_mul,
    smul_mul_assoc, mul_assoc]
  module

private lemma weylMult_monomial (ħ : ℝ) (a b : ℕ) : WeylMult ħ (X 0 ^ a * X 1 ^ b) := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simpa using weylMult_one ħ
    | succ b ih =>
      have hEq : (X 0 ^ 0 * X 1 ^ (b + 1) : PhaseSym) = X 1 * (X 0 ^ 0 * X 1 ^ b) := by ring
      have hD : pderiv 0 (X 0 ^ 0 * X 1 ^ b : PhaseSym) = 0 := by simp
      rw [hEq]
      exact weylMult_X1_mul ħ ih (by rw [hD]; exact weylMult_zero ħ)
  | succ a ih =>
    have hEq : (X 0 ^ (a + 1) * X 1 ^ b : PhaseSym) = X 0 * (X 0 ^ a * X 1 ^ b) := by ring
    have hD : pderiv 1 (X 0 ^ a * X 1 ^ b : PhaseSym) = (b : ℂ) • (X 0 ^ a * X 1 ^ (b - 1)) := by
      rw [pderiv_mul, pderiv_pow, pderiv_pow, pderiv_X_of_ne (by decide), pderiv_X_self,
        Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      ring
    rw [hEq]
    exact weylMult_X0_mul ħ (ih b) (by rw [hD]; exact weylMult_smul ħ _ (ih (b - 1)))

private lemma monomial_eq_smul_X_pow (s : Fin 2 →₀ ℕ) (r : ℂ) :
    (monomial s r : PhaseSym) = r • (X 0 ^ s 0 * X 1 ^ s 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, C_mul']

/-- **Weyl correspondence.** Weyl quantization turns the Moyal star product, given by its
explicit bidifferential formula, into the operator product. -/
theorem weylQuant_moyalStar (ħ : ℝ) (f g : PhaseSym) :
    weylQuant ħ (moyalStar ħ f g) = weylQuant ħ f * weylQuant ħ g := by
  have hAll : ∀ f, WeylMult ħ f := by
    intro f
    induction f using MvPolynomial.induction_on' with
    | monomial s r =>
      rw [monomial_eq_smul_X_pow]; exact weylMult_smul ħ r (weylMult_monomial ħ _ _)
    | add p q hp hq => exact weylMult_add ħ hp hq
  exact hAll f g

theorem moyalStar_X0_left (ħ : ℝ) (f : PhaseSym) :
    moyalStar ħ (X 0) f = X 0 * f + (Complex.I * ħ / 2) • pderiv 1 f := by
  simpa [one_moyalStar] using moyalStar_X0_mul ħ 1 f

theorem moyalStar_X1_left (ħ : ℝ) (f : PhaseSym) :
    moyalStar ħ (X 1) f = X 1 * f - (Complex.I * ħ / 2) • pderiv 0 f := by
  simpa [one_moyalStar] using moyalStar_X1_mul ħ 1 f

theorem moyalStar_X0_right (ħ : ℝ) (f : PhaseSym) :
    moyalStar ħ f (X 0) = X 0 * f - (Complex.I * ħ / 2) • pderiv 1 f := by
  rw [moyalStar_swap, moyalStar_X0_left,
    show Complex.I * ((-ħ : ℝ) : ℂ) / 2 = -(Complex.I * ħ / 2) by push_cast; ring, neg_smul,
    sub_eq_add_neg]

theorem moyalStar_X1_right (ħ : ℝ) (f : PhaseSym) :
    moyalStar ħ f (X 1) = X 1 * f + (Complex.I * ħ / 2) • pderiv 0 f := by
  rw [moyalStar_swap, moyalStar_X1_left,
    show Complex.I * ((-ħ : ℝ) : ℂ) / 2 = -(Complex.I * ħ / 2) by push_cast; ring, neg_smul,
    sub_neg_eq_add]

private lemma posOp_commutator_weylQuant (ħ : ℝ) (f : PhaseSym) :
    posOp * weylQuant ħ f - weylQuant ħ f * posOp = (Complex.I * ħ) • weylQuant ħ (pderiv 1 f) := by
  rw [← weylQuant_X0, ← weylQuant_moyalStar, ← weylQuant_moyalStar, ← map_sub, moyalStar_X0_left,
    moyalStar_X0_right, ← map_smul (weylQuant ħ)]
  congr 1
  module

private lemma momOp_commutator_weylQuant (ħ : ℝ) (f : PhaseSym) :
    momOp ħ * weylQuant ħ f - weylQuant ħ f * momOp ħ =
      (-(Complex.I * ħ)) • weylQuant ħ (pderiv 0 f) := by
  rw [← weylQuant_X1, ← weylQuant_moyalStar, ← weylQuant_moyalStar, ← map_sub, moyalStar_X1_left,
    moyalStar_X1_right, ← map_smul (weylQuant ħ)]
  congr 1
  module

private lemma eq_C_of_pderiv_eq_zero (f : PhaseSym) (hDx : pderiv 0 f = 0) (hDp : pderiv 1 f = 0) :
    f = C (f.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · have hEx : ∃ i, m i ≠ 0 := by
      by_contra hCon
      exact hm (Finsupp.ext fun i => by
        have hi : m i = 0 := by_contra fun h => hCon ⟨i, h⟩
        simp [hi])
    obtain ⟨i, hi⟩ := hEx
    have hDecomp : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with hij
      · subst hij; omega
      · omega
    have hCoeff := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
    have hZero : pderiv i f = 0 := by fin_cases i; exacts [hDx, hDp]
    have hCoeffZero : (0 : PhaseSym).coeff (m - Finsupp.single i 1) = 0 := by simp
    rw [hZero, hCoeffZero, hDecomp] at hCoeff
    have hNe : (((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℂ) + 1 ≠ 0 :=
      Nat.cast_add_one_ne_zero _
    exact (mul_eq_zero.mp hCoeff.symm).resolve_right hNe

private lemma weylQuant_C (ħ : ℝ) (r : ℂ) : weylQuant ħ (C r) = r • (1 : PolyOp) := by
  rw [C_eq_smul_one, map_smul, weylQuant_one]

private lemma eq_zero_of_weylQuant_C (ħ : ℝ) (r : ℂ) (hW : weylQuant ħ (C r) = 0) : r = 0 := by
  rw [weylQuant_C] at hW
  have hApply := congrArg (fun A : PolyOp => A 1) hW
  simpa using hApply

/-- Weyl quantization is injective for `ħ ≠ 0`, so it is an algebra isomorphism from the
Moyal algebra of polynomial symbols onto its image. -/
theorem weylQuant_injective (ħ : ℝ) (hħ : ħ ≠ 0) : Function.Injective (weylQuant ħ) := by
  have hc : Complex.I * (ħ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hħ)
  have key : ∀ (d : ℕ) (f : PhaseSym), f.totalDegree ≤ d → weylQuant ħ f = 0 → f = 0 := by
    intro d
    induction d with
    | zero =>
      intro f hDeg hW
      have hC : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      rw [hC] at hW ⊢
      rw [eq_zero_of_weylQuant_C ħ _ hW, C_0]
    | succ d ih =>
      intro f hDeg hW
      have hDp : pderiv 1 f = 0 := by
        refine ih _ (totalDegree_pderiv_le 1 f d hDeg) ?_
        have hComm := posOp_commutator_weylQuant ħ f
        rw [hW, mul_zero, zero_mul, sub_zero] at hComm
        exact (smul_eq_zero.mp hComm.symm).resolve_left hc
      have hDx : pderiv 0 f = 0 := by
        refine ih _ (totalDegree_pderiv_le 0 f d hDeg) ?_
        have hComm := momOp_commutator_weylQuant ħ f
        rw [hW, mul_zero, zero_mul, sub_zero] at hComm
        exact (smul_eq_zero.mp hComm.symm).resolve_left (neg_ne_zero.mpr hc)
      have hC := eq_C_of_pderiv_eq_zero f hDx hDp
      rw [hC] at hW ⊢
      rw [eq_zero_of_weylQuant_C ħ _ hW, C_0]
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun f hW => key _ f le_rfl hW

/-- The Moyal product is associative (for `ħ ≠ 0`), as a consequence of the Weyl correspondence. -/
theorem moyalStar_assoc (ħ : ℝ) (hħ : ħ ≠ 0) (f g h : PhaseSym) :
    moyalStar ħ (moyalStar ħ f g) h = moyalStar ħ f (moyalStar ħ g h) :=
  weylQuant_injective ħ hħ (by simp only [weylQuant_moyalStar, mul_assoc])

/-- The quantization is the symmetric (Weyl) ordering: the `n`-th power of a linear symbol
`α x + β p` goes to the `n`-th power of `α x̂ + β p̂`. -/
theorem weylQuant_linear_pow (ħ : ℝ) (α β : ℂ) (n : ℕ) :
    weylQuant ħ ((C α * X 0 + C β * X 1) ^ n) = (α • posOp + β • momOp ħ) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, weylQuant_one]
  | succ n ih =>
    have hD1 : pderiv 1 ((C α * X 0 + C β * X 1 : PhaseSym) ^ n) =
        ((n : ℂ) * β) • (C α * X 0 + C β * X 1) ^ (n - 1) := by
      rw [pderiv_pow, smul_eq_C_mul, map_mul, map_natCast]
      simp only [map_add, pderiv_C_mul, pderiv_X_self, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      ring
    have hD0 : pderiv 0 ((C α * X 0 + C β * X 1 : PhaseSym) ^ n) =
        ((n : ℂ) * α) • (C α * X 0 + C β * X 1) ^ (n - 1) := by
      rw [pderiv_pow, smul_eq_C_mul, map_mul, map_natCast]
      simp only [map_add, pderiv_C_mul, pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      ring
    have hSplit : (C α * X 0 + C β * X 1 : PhaseSym) ^ (n + 1) =
        α • (X 0 * (C α * X 0 + C β * X 1) ^ n) + β • (X 1 * (C α * X 0 + C β * X 1) ^ n) := by
      rw [pow_succ', ← C_mul', ← C_mul']; ring
    rw [hSplit, map_add, map_smul, map_smul, weylQuant_X0_mul, weylQuant_X1_mul, hD0, hD1,
      map_smul, map_smul, ih, pow_succ' (α • posOp + β • momOp ħ), add_mul, smul_mul_assoc,
      smul_mul_assoc]
    module

/-- Moyal bracket `{f, g}_M = (f ⋆ g - g ⋆ f) / (iħ)`. -/
noncomputable def moyalBracket (ħ : ℝ) (f g : PhaseSym) : PhaseSym :=
  (Complex.I * ħ)⁻¹ • (moyalStar ħ f g - moyalStar ħ g f)

/-- Poisson bracket `{f, g} = ∂ₓf ∂ₚg - ∂ₚf ∂ₓg`. -/
noncomputable def poissonBracket (f g : PhaseSym) : PhaseSym :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- The `O(ħ²)` part of the Moyal bracket, written out: the odd orders `n + 3` of the
bidifferential expansion with coefficient `-(c^n (1 + (-1)^n)) / (8 (n+3)!)`, `c = iħ/2`. -/
noncomputable def moyalRemainder (ħ : ℝ) (f g : PhaseSym) : PhaseSym :=
  ∑ n ∈ range (f.totalDegree + 1),
    (-((Complex.I * ħ / 2) ^ n * (1 + (-1) ^ n)) / (8 * ((n + 3).factorial : ℂ))) •
      moyalTerm (n + 3) f g

/-- The Moyal bracket is the symbol of the commutator divided by `iħ`. -/
theorem weylQuant_moyalBracket (ħ : ℝ) (f g : PhaseSym) :
    weylQuant ħ (moyalBracket ħ f g) =
      (Complex.I * ħ)⁻¹ • (weylQuant ħ f * weylQuant ħ g - weylQuant ħ g * weylQuant ħ f) := by
  rw [moyalBracket, map_smul, map_sub, weylQuant_moyalStar, weylQuant_moyalStar]

private lemma sum_range_eq_of_vanish {M : Type*} [AddCommMonoid M] (u : ℕ → M) (K L : ℕ)
    (hKL : K ≤ L) (hVan : ∀ n, K ≤ n → u n = 0) :
    ∑ n ∈ range L, u n = ∑ n ∈ range K, u n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hKL
  rw [sum_range_add, sum_eq_zero (fun k _ => hVan _ (Nat.le_add_right _ _)), add_zero]

/-- **Moyal bracket = Poisson bracket + O(ħ²).** -/
theorem moyalBracket_eq_poisson_add (ħ : ℝ) (hħ : ħ ≠ 0) (f g : PhaseSym) :
    moyalBracket ħ f g = poissonBracket f g + ((ħ : ℂ) ^ 2) • moyalRemainder ħ f g := by
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hIħ : Complex.I * (ħ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hħc
  set N := f.totalDegree + g.totalDegree + 1 with hN
  have hDiff : moyalStar ħ f g - moyalStar ħ g f =
      ∑ n ∈ range (N + 1 + 1 + 1), ((Complex.I * ħ / 2) ^ n / (n.factorial : ℂ) * (1 - (-1) ^ n)) •
        moyalTerm n f g := by
    rw [moyalStar_eq_moyalStarN ħ (N + 1 + 1) f g (by omega),
      moyalStar_eq_moyalStarN ħ (N + 1 + 1) g f (by omega)]
    unfold moyalStarN
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [moyalTerm_swap n f g, smul_smul, ← sub_smul, mul_sub, mul_one]
  have hScalar : ∀ n : ℕ, (Complex.I * ħ / 2) ^ (n + 1 + 1 + 1) / ((n + 1 + 1 + 1).factorial : ℂ) *
      (1 - (-1) ^ (n + 1 + 1 + 1)) = (Complex.I * ħ) * ((ħ : ℂ) ^ 2 *
        (-((Complex.I * ħ / 2) ^ n * (1 + (-1) ^ n)) / (8 * ((n + 3).factorial : ℂ)))) := by
    intro n
    have hF : ((n + 3).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [show n + 1 + 1 + 1 = n + 3 by omega, pow_add, show (-1 : ℂ) ^ (n + 3) = -(-1) ^ n by ring]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hTail : ∑ n ∈ range N, ((Complex.I * ħ / 2) ^ (n + 1 + 1 + 1) /
      ((n + 1 + 1 + 1).factorial : ℂ) * (1 - (-1) ^ (n + 1 + 1 + 1))) • moyalTerm (n + 1 + 1 + 1) f g =
      (Complex.I * ħ) • ((ħ : ℂ) ^ 2 • moyalRemainder ħ f g) := by
    unfold moyalRemainder
    rw [sum_range_eq_of_vanish _ (f.totalDegree + 1) N (by omega)
      (fun n hn => by rw [moyalTerm_eq_zero_of_totalDegree_lt _ _ _ (by omega), smul_zero]),
      smul_sum, smul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [smul_smul, smul_smul, hScalar, ← mul_assoc, show n + 1 + 1 + 1 = n + 3 by omega]
  unfold moyalBracket
  have hU0 : (Complex.I * ħ / 2) ^ 0 / ((Nat.factorial 0 : ℕ) : ℂ) * (1 - (-1) ^ 0) = 0 := by simp
  have hU1 : (Complex.I * ħ / 2) ^ (0 + 1) / ((Nat.factorial (0 + 1) : ℕ) : ℂ) *
      (1 - (-1) ^ (0 + 1)) = Complex.I * ħ := by norm_num
  have hU2 : (Complex.I * ħ / 2) ^ (0 + 1 + 1) / ((Nat.factorial (0 + 1 + 1) : ℕ) : ℂ) *
      (1 - (-1) ^ (0 + 1 + 1)) = 0 := by norm_num
  rw [hDiff, sum_range_succ', sum_range_succ', sum_range_succ', hTail, hU0, hU1, hU2,
    moyalTerm_succ 0 f g]
  rw [zero_smul, zero_smul, add_zero, add_zero, smul_add, inv_smul_smul₀ hIħ, inv_smul_smul₀ hIħ,
    moyalTerm_zero, moyalTerm_zero, poissonBracket, add_comm]

/-- **Exact Poisson reduction.** If the first argument has total degree at most two, the Moyal
bracket equals the Poisson bracket exactly. -/
theorem moyalBracket_eq_poisson_of_left_degree_le_two (ħ : ℝ) (hħ : ħ ≠ 0) (f g : PhaseSym)
    (hDeg : f.totalDegree ≤ 2) : moyalBracket ħ f g = poissonBracket f g := by
  rw [moyalBracket_eq_poisson_add ħ hħ, moyalRemainder,
    sum_eq_zero (fun n _ => by rw [moyalTerm_eq_zero_of_totalDegree_lt _ _ _ (by omega), smul_zero]),
    smul_zero, add_zero]

/-- **Exact Poisson reduction**, second argument of degree at most two. -/
theorem moyalBracket_eq_poisson_of_right_degree_le_two (ħ : ℝ) (hħ : ħ ≠ 0) (f g : PhaseSym)
    (hDeg : g.totalDegree ≤ 2) : moyalBracket ħ f g = poissonBracket f g := by
  rw [moyalBracket_eq_poisson_add ħ hħ, moyalRemainder,
    sum_eq_zero (fun n _ => by
      rw [moyalTerm_swap (n + 3) g f, moyalTerm_eq_zero_of_totalDegree_lt _ _ _ (by omega), smul_zero, smul_zero]),
    smul_zero, add_zero]

/-- The symbol of a von Neumann generator is the Moyal bracket: if `iħ Ŵ(A) = [Ŵ(H), Ŵ(ρ)]`
then `A = {H, ρ}_M`. -/
theorem symbol_eq_moyalBracket_of_vonNeumann (ħ : ℝ) (hħ : ħ ≠ 0) (H ρ A : PhaseSym)
    (hVonNeumann : (Complex.I * ħ) • weylQuant ħ A =
      weylQuant ħ H * weylQuant ħ ρ - weylQuant ħ ρ * weylQuant ħ H) :
    A = moyalBracket ħ H ρ := by
  have hIħ : Complex.I * (ħ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hħ)
  apply weylQuant_injective ħ hħ
  rw [weylQuant_moyalBracket, ← hVonNeumann, smul_smul, inv_mul_cancel₀ hIħ, one_smul]

/-- **Moyal evolution equation.** Let `ρ(t)` be a path of polynomial symbols whose coefficients
have time derivatives given by `ρdot(t)`, and suppose the Weyl-quantized path obeys the von
Neumann equation `iħ Ŵ(ρdot t) = [Ĥ, Ŵ(ρ t)]` with `Ĥ = Ŵ(H)`. Then every coefficient of the
symbol evolves by the Moyal bracket: `∂ₜ ρ = {H, ρ}_M`. -/
theorem moyal_evolution (ħ : ℝ) (hħ : ħ ≠ 0) (H : PhaseSym) (ρ ρdot : ℝ → PhaseSym)
    (hDeriv : ∀ (t : ℝ) (s : Fin 2 →₀ ℕ), HasDerivAt (fun τ => (ρ τ).coeff s) ((ρdot t).coeff s) t)
    (hVonNeumann : ∀ t : ℝ, (Complex.I * ħ) • weylQuant ħ (ρdot t) =
      weylQuant ħ H * weylQuant ħ (ρ t) - weylQuant ħ (ρ t) * weylQuant ħ H)
    (t : ℝ) (s : Fin 2 →₀ ℕ) :
    HasDerivAt (fun τ => (ρ τ).coeff s) ((moyalBracket ħ H (ρ t)).coeff s) t := by
  rw [← symbol_eq_moyalBracket_of_vonNeumann ħ hħ H (ρ t) (ρdot t) (hVonNeumann t)]
  exact hDeriv t s

end Coelestis.QuantumDynamics
