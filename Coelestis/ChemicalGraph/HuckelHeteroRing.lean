import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Hückel spectrum of an alternating heteroatom ring (CG-02)

Setting. A ring of `2n` sites labelled by `ZMod (2n)`, with `n ≥ 1`. Sites of even label carry the
Coulomb integral `α_A`, sites of odd label `α_B` (the pattern ABAB…, consistent around the ring
because `2n` is even). Nearest neighbours `x` and `x ± 1` are coupled by the resonance integral
`β`. The Hückel matrix `heteroRingHuckel n α_A α_B β` is written over `ℂ` with real entries as
the sum of the on-site diagonal and the two shifts; for `n ≥ 2` this is exactly the ring's Hückel
matrix, and for `n = 1` the two shifts coincide, so the off-diagonal entry is `2β` (the two-site
ring counted with both bonds).

Results.
* `heteroRingHuckel_mulVec`: the action
  `(H ψ)(x) = α(x) ψ(x) + β ψ(x+1) + β ψ(x−1)`.
* `heteroRingHuckel_bloch_eigen`: for every `ω` with `ω^(2n) = 1` and amplitudes `(u, v)` solving
  the 2×2 Bloch problem `[[α_A, β(ω + ω⁻¹)], [β(ω + ω⁻¹), α_B]] (u, v) = E (u, v)`, the Bloch
  vector `ψ(x) = (u or v by parity of x) · ω^x` satisfies `H ψ = E ψ`.
* `heteroRingHuckel_spectrum`: for every natural number `j` (in particular `j = 0, …, n−1`)
  both values `E = (α_A+α_B)/2 ± √(((α_A−α_B)/2)² + 4β² cos²(πj/n))` are eigenvalues, with an
  explicit nonzero Bloch eigenvector (`ω = exp(iπj/n)`, so `ω + ω⁻¹ = 2 cos(πj/n)`).

The parameters are arbitrary reals; `β ≠ 0` is not needed for these statements.

Proof sketch. The matrix-vector product collapses to three terms by `Σ_y [y = z] f(y) = f(z)`.
Shifting `x ↦ x + 1` flips the parity and multiplies `ω^x` by `ω` because `ω^(2n) = 1`. The 2×2
problem has a nonzero solution for the two roots of `(E − α_A)(E − α_B) = t²`, `t = 2β cos(πj/n)`.

Not covered: that these `2n` values exhaust the spectrum with the right multiplicities (an
eigenbasis), electron filling and total π energy, non-alternating heteroatom patterns, and
heteroatom-dependent resonance integrals.

Catalogue id: extension of CG-02. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open Matrix

/-- A ring of `2n` sites with `n ≠ 0` has a nonzero number of sites. -/
instance heteroRingNeZero (n : ℕ) [NeZero n] : NeZero (2 * n) :=
  ⟨by have hn := NeZero.ne n; omega⟩

/-- On-site Coulomb integral: `α_A` on even sites, `α_B` on odd sites. -/
def heteroSublatticeEnergy (n : ℕ) (αA αB : ℝ) (x : ZMod (2 * n)) : ℝ :=
  if x.val % 2 = 0 then αA else αB

/-- Hückel matrix of the alternating ring: on-site energies plus `β` on both ring shifts. -/
noncomputable def heteroRingHuckel (n : ℕ) (αA αB β : ℝ) :
    Matrix (ZMod (2 * n)) (ZMod (2 * n)) ℂ :=
  Matrix.of fun x y =>
    (if y = x then ((heteroSublatticeEnergy n αA αB x : ℝ) : ℂ) else 0) +
      (if y = x + 1 then (β : ℂ) else 0) + (if y = x - 1 then (β : ℂ) else 0)

/-- Bloch vector with sublattice amplitudes `u` (even sites) and `v` (odd sites), phase `ω^x`. -/
noncomputable def heteroRingBloch (n : ℕ) (u v ω : ℂ) (x : ZMod (2 * n)) : ℂ :=
  (if x.val % 2 = 0 then u else v) * ω ^ x.val

/-- The Hückel action on the alternating ring. -/
theorem heteroRingHuckel_mulVec (n : ℕ) [NeZero n] (αA αB β : ℝ) (ψ : ZMod (2 * n) → ℂ)
    (x : ZMod (2 * n)) :
    (heteroRingHuckel n αA αB β *ᵥ ψ) x =
      ((heteroSublatticeEnergy n αA αB x : ℝ) : ℂ) * ψ x + (β : ℂ) * ψ (x + 1) +
        (β : ℂ) * ψ (x - 1) := by
  simp only [heteroRingHuckel, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma val_add_one_eq (n : ℕ) [NeZero n] (z : ZMod (2 * n)) :
    (z + 1).val = (z.val + 1) % (2 * n) := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

private lemma pow_mod_of_pow_eq_one (ω : ℂ) (N k : ℕ) (hRoot : ω ^ N = 1) :
    ω ^ (k % N) = ω ^ k := by
  calc ω ^ (k % N) = (ω ^ N) ^ (k / N) * ω ^ (k % N) := by rw [hRoot, one_pow, one_mul]
    _ = ω ^ (N * (k / N) + k % N) := by rw [pow_add, pow_mul]
    _ = ω ^ k := by rw [Nat.div_add_mod]

private lemma pow_val_add_one (n : ℕ) [NeZero n] (ω : ℂ) (hRoot : ω ^ (2 * n) = 1)
    (z : ZMod (2 * n)) : ω ^ (z + 1).val = ω ^ z.val * ω := by
  rw [val_add_one_eq n z, pow_mod_of_pow_eq_one ω (2 * n) (z.val + 1) hRoot, pow_succ]

private lemma val_add_one_parity (n : ℕ) [NeZero n] (z : ZMod (2 * n)) :
    (z + 1).val % 2 = 0 ↔ ¬ z.val % 2 = 0 := by
  rw [val_add_one_eq n z, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  constructor <;> intro h <;> omega

/-- Bloch vectors built from a solution of the 2×2 Bloch problem are eigenvectors of the ring. -/
theorem heteroRingHuckel_bloch_eigen (n : ℕ) [NeZero n] (αA αB β : ℝ) (u v ω E : ℂ)
    (hRoot : ω ^ (2 * n) = 1)
    (hA : (αA : ℂ) * u + (β : ℂ) * (ω + ω⁻¹) * v = E * u)
    (hB : (β : ℂ) * (ω + ω⁻¹) * u + (αB : ℂ) * v = E * v) :
    heteroRingHuckel n αA αB β *ᵥ heteroRingBloch n u v ω = E • heteroRingBloch n u v ω := by
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by have hn := NeZero.ne n; omega)] at hRoot
    exact zero_ne_one hRoot
  funext x
  rw [heteroRingHuckel_mulVec, Pi.smul_apply, smul_eq_mul]
  have hPowPlus : ω ^ (x + 1).val = ω ^ x.val * ω := pow_val_add_one n ω hRoot x
  have hPowMinus : ω ^ (x - 1).val = ω ^ x.val * ω⁻¹ := by
    have h := pow_val_add_one n ω hRoot (x - 1)
    rw [sub_add_cancel] at h
    rw [h, mul_assoc, mul_inv_cancel₀ hω0, mul_one]
  have hParPlus : (x + 1).val % 2 = 0 ↔ ¬ x.val % 2 = 0 := val_add_one_parity n x
  have hParMinus : (x - 1).val % 2 = 0 ↔ ¬ x.val % 2 = 0 := by
    have h := val_add_one_parity n (x - 1)
    rw [sub_add_cancel] at h
    tauto
  simp only [heteroRingBloch, heteroSublatticeEnergy, hPowPlus, hPowMinus]
  by_cases hx : x.val % 2 = 0
  · have hP : ¬ (x + 1).val % 2 = 0 := fun h => (hParPlus.mp h) hx
    have hM : ¬ (x - 1).val % 2 = 0 := fun h => (hParMinus.mp h) hx
    simp only [if_pos hx, if_neg hP, if_neg hM]
    linear_combination (ω ^ x.val) * hA
  · have hP : (x + 1).val % 2 = 0 := hParPlus.mpr hx
    have hM : (x - 1).val % 2 = 0 := hParMinus.mpr hx
    simp only [if_neg hx, if_pos hP, if_pos hM]
    linear_combination (ω ^ x.val) * hB

/-- The 2×2 Bloch problem has a nonzero solution at each root of its secular equation. -/
private lemma bloch_kernel (a b t E : ℝ)
    (hE : (E - (a + b) / 2) ^ 2 = ((a - b) / 2) ^ 2 + t ^ 2) :
    ∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ a * u + t * v = E * u ∧ t * u + b * v = E * v := by
  by_cases ht : t = 0
  · have hProd : (E - a) * (E - b) = 0 := by
      rw [ht] at hE
      linear_combination hE
    rcases mul_eq_zero.mp hProd with h | h
    · exact ⟨1, 0, Or.inl one_ne_zero, by linear_combination (-1 : ℝ) * h,
        by linear_combination ht⟩
    · exact ⟨0, 1, Or.inr one_ne_zero, by linear_combination ht,
        by linear_combination (-1 : ℝ) * h⟩
  · exact ⟨t, E - a, Or.inl ht, by ring, by linear_combination (-1 : ℝ) * hE⟩

/-- A `2n`-th root of unity whose real part is `cos(πj/n)`. -/
private lemma bloch_phase (n : ℕ) [NeZero n] (j : ℕ) :
    ∃ ω : ℂ, ω ^ (2 * n) = 1 ∧
      ω + ω⁻¹ = ((2 * Real.cos (Real.pi * j / n) : ℝ) : ℂ) := by
  refine ⟨Complex.exp (((Real.pi * j / n : ℝ) : ℂ) * Complex.I), ?_, ?_⟩
  · have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    calc Complex.exp (((Real.pi * j / n : ℝ) : ℂ) * Complex.I) ^ (2 * n)
        = Complex.exp (((2 * n : ℕ) : ℂ) * (((Real.pi * j / n : ℝ) : ℂ) * Complex.I)) :=
          (Complex.exp_natCast_mul (2 * n) _).symm
      _ = Complex.exp ((j : ℂ) * (2 * Real.pi * Complex.I)) := by
          congr 1
          push_cast
          linear_combination (2 * (Real.pi : ℂ) * (j : ℂ) * Complex.I) * mul_inv_cancel₀ hn
      _ = 1 := Complex.exp_nat_mul_two_pi_mul_I j
  · rw [← Complex.exp_neg]
    push_cast
    rw [Complex.two_cos]
    simp only [neg_mul]

/-- Every level `(α_A+α_B)/2 ± √(((α_A−α_B)/2)² + 4β² cos²(πj/n))` of the alternating ring is an
eigenvalue of its Hückel matrix, with a nonzero Bloch eigenvector. -/
theorem heteroRingHuckel_spectrum (n : ℕ) [NeZero n] (αA αB β : ℝ) (j : ℕ) (E : ℝ)
    (hLevel : E = (αA + αB) / 2 +
        Real.sqrt (((αA - αB) / 2) ^ 2 + 4 * β ^ 2 * Real.cos (Real.pi * j / n) ^ 2) ∨
      E = (αA + αB) / 2 -
        Real.sqrt (((αA - αB) / 2) ^ 2 + 4 * β ^ 2 * Real.cos (Real.pi * j / n) ^ 2)) :
    ∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ heteroRingHuckel n αA αB β *ᵥ ψ = (E : ℂ) • ψ := by
  have hNonneg : 0 ≤ ((αA - αB) / 2) ^ 2 + 4 * β ^ 2 * Real.cos (Real.pi * j / n) ^ 2 := by
    positivity
  have hSq := Real.sq_sqrt hNonneg
  have hE : (E - (αA + αB) / 2) ^ 2 =
      ((αA - αB) / 2) ^ 2 + (2 * β * Real.cos (Real.pi * j / n)) ^ 2 := by
    rcases hLevel with h | h <;> rw [h] <;> linear_combination hSq
  obtain ⟨u, v, hne, h1, h2⟩ := bloch_kernel αA αB (2 * β * Real.cos (Real.pi * j / n)) E hE
  obtain ⟨ω, hRoot, hSum⟩ := bloch_phase n j
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by have hn := NeZero.ne n; omega)] at hRoot
    exact zero_ne_one hRoot
  refine ⟨heteroRingBloch n u v ω, ?_,
    heteroRingHuckel_bloch_eigen n αA αB β u v ω E hRoot ?_ ?_⟩
  · intro h0
    rcases hne with hu | hv
    · have h00 := congrFun h0 0
      rw [Pi.zero_apply] at h00
      have hVal : heteroRingBloch n (u : ℂ) (v : ℂ) ω 0 = (u : ℂ) := by
        rw [heteroRingBloch, ZMod.val_zero]
        norm_num
      rw [hVal] at h00
      exact hu (Complex.ofReal_eq_zero.mp h00)
    · have hOne : (1 : ZMod (2 * n)).val = 1 := by
        rw [ZMod.val_one_eq_one_mod]
        exact Nat.mod_eq_of_lt (by have hn := NeZero.ne n; omega)
      have h11 := congrFun h0 1
      rw [Pi.zero_apply] at h11
      have hVal : heteroRingBloch n (u : ℂ) (v : ℂ) ω 1 = (v : ℂ) * ω := by
        rw [heteroRingBloch, hOne]
        norm_num
      rw [hVal] at h11
      rcases mul_eq_zero.mp h11 with h | h
      · exact hv (Complex.ofReal_eq_zero.mp h)
      · exact hω0 h
  · rw [hSum]
    have h := congrArg Complex.ofReal h1
    push_cast at h ⊢
    linear_combination h
  · rw [hSum]
    have h := congrArg Complex.ofReal h2
    push_cast at h ⊢
    linear_combination h

end Coelestis.ChemicalGraph
