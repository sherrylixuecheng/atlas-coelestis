import ChemPaperLib.MaterialsAndSolidState.BandTheory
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

/-! ## Bond-alternating (SSH) ring

The same `2n`-site ring with zero on-site energy and alternating resonance (hopping) integrals:
the bond `(x, x + 1)` carries `t1` when `x` is even (inside a two-site cell) and `t2` when `x` is
odd (between cells). This is the Su–Schrieffer–Heeger ring of `n` cells of length `a`. For
`n = 1` the two bonds join the same pair and add, so the off-diagonal entry is `t1 + t2`. -/

/-- Hopping on the bond `(x, x + 1)`: `t1` for even `x`, `t2` for odd `x`. -/
def sshBondHopping (n : ℕ) (t1 t2 : ℝ) (x : ZMod (2 * n)) : ℝ :=
  if x.val % 2 = 0 then t1 else t2

/-- Hamiltonian of the SSH ring of `n` cells: `H x (x+1) = H (x+1) x = sshBondHopping x`. -/
noncomputable def sshRing (n : ℕ) (t1 t2 : ℝ) : Matrix (ZMod (2 * n)) (ZMod (2 * n)) ℂ :=
  Matrix.of fun x y =>
    (if y = x + 1 then ((sshBondHopping n t1 t2 x : ℝ) : ℂ) else 0) +
      (if y = x - 1 then ((sshBondHopping n t1 t2 (x - 1) : ℝ) : ℂ) else 0)

/-- The action of the SSH ring: `(H ψ)(x) = t(x) ψ(x+1) + t(x−1) ψ(x−1)`. -/
theorem sshRing_mulVec (n : ℕ) [NeZero n] (t1 t2 : ℝ) (ψ : ZMod (2 * n) → ℂ)
    (x : ZMod (2 * n)) :
    (sshRing n t1 t2 *ᵥ ψ) x =
      ((sshBondHopping n t1 t2 x : ℝ) : ℂ) * ψ (x + 1) +
        ((sshBondHopping n t1 t2 (x - 1) : ℝ) : ℂ) * ψ (x - 1) := by
  simp only [sshRing, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Bloch vectors whose sublattice amplitudes solve the off-diagonal 2×2 Bloch problem
`[[0, t1 ω + t2 ω⁻¹], [t1 ω⁻¹ + t2 ω, 0]] (u, v) = E (u, v)` are eigenvectors of the SSH ring. -/
theorem sshRing_bloch_eigen (n : ℕ) [NeZero n] (t1 t2 : ℝ) (u v ω E : ℂ)
    (hRoot : ω ^ (2 * n) = 1)
    (hA : ((t1 : ℂ) * ω + (t2 : ℂ) * ω⁻¹) * v = E * u)
    (hB : ((t1 : ℂ) * ω⁻¹ + (t2 : ℂ) * ω) * u = E * v) :
    sshRing n t1 t2 *ᵥ heteroRingBloch n u v ω = E • heteroRingBloch n u v ω := by
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by have hn := NeZero.ne n; omega)] at hRoot
    exact zero_ne_one hRoot
  funext x
  rw [sshRing_mulVec, Pi.smul_apply, smul_eq_mul]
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
  simp only [heteroRingBloch, sshBondHopping, hPowPlus, hPowMinus]
  by_cases hx : x.val % 2 = 0
  · have hP : ¬ (x + 1).val % 2 = 0 := fun h => (hParPlus.mp h) hx
    have hM : ¬ (x - 1).val % 2 = 0 := fun h => (hParMinus.mp h) hx
    simp only [hx, hP, hM, ↓reduceIte]
    linear_combination (ω ^ x.val) * hA
  · have hP : (x + 1).val % 2 = 0 := hParPlus.mpr hx
    have hM : (x - 1).val % 2 = 0 := hParMinus.mpr hx
    simp only [hx, hP, hM, ↓reduceIte]
    linear_combination (ω ^ x.val) * hB

/-- SSH dispersion from the Hamiltonian: at every allowed wave vector `k = 2πj/(n a)` of the
ring with cell length `a ≠ 0`, both `±√(t1² + t2² + 2 t1 t2 cos(k a))` (FormalChem's
`sshBranchSq`) are eigenvalues of the SSH ring with a nonzero eigenvector. -/
theorem sshRing_spectrum (n : ℕ) [NeZero n] (t1 t2 a : ℝ) (hLattice : a ≠ 0) (j : ℕ) (E : ℝ)
    (hLevel : E = Real.sqrt (ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq t1 t2 a
        (2 * Real.pi * j / (n * a))) ∨
      E = -Real.sqrt (ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq t1 t2 a
        (2 * Real.pi * j / (n * a)))) :
    ∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = (E : ℂ) • ψ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hka : 2 * Real.pi * j / (n * a) * a = 2 * (Real.pi * j / n) := by
    field_simp
  have hr := ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq_nonneg t1 t2 a
    (2 * Real.pi * j / (n * a))
  have hE2 : E ^ 2 = t1 ^ 2 + t2 ^ 2 + 2 * t1 * t2 *
      (2 * Real.cos (Real.pi * j / n) ^ 2 - 1) := by
    have hSq : E ^ 2 = ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq t1 t2 a
        (2 * Real.pi * j / (n * a)) := by
      rcases hLevel with h | h <;> rw [h]
      · exact Real.sq_sqrt hr
      · rw [neg_sq]; exact Real.sq_sqrt hr
    rw [hSq, ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq, hka, Real.cos_two_mul]
  obtain ⟨ω, hRoot, hSum⟩ := bloch_phase n j
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by have hn := NeZero.ne n; omega)] at hRoot
    exact zero_ne_one hRoot
  have hInv : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω0
  have hE2c : (E : ℂ) ^ 2 = (t1 : ℂ) ^ 2 + (t2 : ℂ) ^ 2 + 2 * (t1 : ℂ) * (t2 : ℂ) *
      (2 * ((Real.cos (Real.pi * j / n) : ℝ) : ℂ) ^ 2 - 1) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hE2
    push_cast at h ⊢
    exact h
  have hSum' : ω + ω⁻¹ = 2 * ((Real.cos (Real.pi * j / n) : ℝ) : ℂ) := by
    rw [hSum]; push_cast; ring
  have hProd : ((t1 : ℂ) * ω + (t2 : ℂ) * ω⁻¹) * ((t1 : ℂ) * ω⁻¹ + (t2 : ℂ) * ω) =
      (E : ℂ) ^ 2 := by
    linear_combination ((t1 : ℂ) ^ 2 + (t2 : ℂ) ^ 2 - 2 * (t1 : ℂ) * (t2 : ℂ)) * hInv +
      (t1 : ℂ) * (t2 : ℂ) * (ω + ω⁻¹ + 2 * ((Real.cos (Real.pi * j / n) : ℝ) : ℂ)) * hSum' -
      hE2c
  have hOne : (1 : ZMod (2 * n)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt (by have hn := NeZero.ne n; omega)
  by_cases hc : (t1 : ℂ) * ω + (t2 : ℂ) * ω⁻¹ = 0
  · have hE0 : (E : ℂ) = 0 := by
      rw [hc, zero_mul] at hProd
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hProd.symm
    refine ⟨heteroRingBloch n 0 1 ω, ?_,
      sshRing_bloch_eigen n t1 t2 0 1 ω E hRoot ?_ ?_⟩
    · intro h0
      have h11 := congrFun h0 1
      rw [Pi.zero_apply, heteroRingBloch, hOne] at h11
      norm_num at h11
      exact hω0 h11
    · rw [hc, hE0]; ring
    · rw [hE0]; ring
  · refine ⟨heteroRingBloch n ((t1 : ℂ) * ω + (t2 : ℂ) * ω⁻¹) E ω, ?_,
      sshRing_bloch_eigen n t1 t2 _ _ ω E hRoot ?_ ?_⟩
    · intro h0
      have h00 := congrFun h0 0
      rw [Pi.zero_apply, heteroRingBloch, ZMod.val_zero] at h00
      norm_num at h00
      exact hc h00
    · ring
    · linear_combination hProd

/-- No level of the SSH ring lies inside the gap: every eigenvalue satisfies
`||t1| − |t2|| ≤ |E|`, for all real hoppings and every ring size. -/
theorem sshRing_gap (n : ℕ) [NeZero n] (t1 t2 E : ℝ) (ψ : ZMod (2 * n) → ℂ)
    (hNonzero : ψ ≠ 0) (hEigen : sshRing n t1 t2 *ᵥ ψ = (E : ℂ) • ψ) :
    |(|t1| - |t2|)| ≤ |E| := by
  have hParMinus : ∀ x : ZMod (2 * n), (x - 1).val % 2 = 0 ↔ ¬ x.val % 2 = 0 := by
    intro x
    have h := val_add_one_parity n (x - 1)
    rw [sub_add_cancel] at h
    tauto
  have hPair : ∀ x : ZMod (2 * n),
      |sshBondHopping n t1 t2 x| * |sshBondHopping n t1 t2 (x - 1)| = |t1| * |t2| ∧
        sshBondHopping n t1 t2 (x - 1) ^ 2 + sshBondHopping n t1 t2 x ^ 2 = t1 ^ 2 + t2 ^ 2 := by
    intro x
    by_cases hx : x.val % 2 = 0
    · have hM : ¬ (x - 1).val % 2 = 0 := fun h => ((hParMinus x).mp h) hx
      refine ⟨?_, ?_⟩ <;> simp only [sshBondHopping, hx, hM, ↓reduceIte, mul_comm, add_comm]
    · have hM : (x - 1).val % 2 = 0 := (hParMinus x).mpr hx
      refine ⟨?_, ?_⟩ <;> simp only [sshBondHopping, hx, hM, ↓reduceIte, mul_comm, add_comm]
  have hPoint : ∀ x : ZMod (2 * n),
      sshBondHopping n t1 t2 x ^ 2 * ‖ψ (x + 1)‖ ^ 2 +
          sshBondHopping n t1 t2 (x - 1) ^ 2 * ‖ψ (x - 1)‖ ^ 2 -
        |t1| * |t2| * (‖ψ (x + 1)‖ ^ 2 + ‖ψ (x - 1)‖ ^ 2) ≤ E ^ 2 * ‖ψ x‖ ^ 2 := by
    intro x
    have hx := congrFun hEigen x
    rw [sshRing_mulVec, Pi.smul_apply, smul_eq_mul] at hx
    set A := |sshBondHopping n t1 t2 x|
    set B := |sshBondHopping n t1 t2 (x - 1)|
    set P := ‖ψ (x + 1)‖
    set Q := ‖ψ (x - 1)‖
    set a : ℂ := ((sshBondHopping n t1 t2 x : ℝ) : ℂ) * ψ (x + 1)
    set b : ℂ := ((sshBondHopping n t1 t2 (x - 1) : ℝ) : ℂ) * ψ (x - 1)
    have hNa : ‖a‖ = A * P := by simp only [a, A, P, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hNb : ‖b‖ = B * Q := by simp only [b, B, Q, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hNab : ‖a + b‖ = |E| * ‖ψ x‖ := by
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
      calc ‖a‖ = ‖(a + b) - b‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖a + b‖ + ‖b‖ := norm_sub_le _ _
    have h2 : ‖b‖ ≤ ‖a + b‖ + ‖a‖ := by
      calc ‖b‖ = ‖(a + b) - a‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖a + b‖ + ‖a‖ := norm_sub_le _ _
    have hSqLe : (A * P - B * Q) ^ 2 ≤ (|E| * ‖ψ x‖) ^ 2 := by
      rw [← hNa, ← hNb, ← hNab]
      exact sq_le_sq' (by linarith) (by linarith)
    have hAB : A * B = |t1| * |t2| := (hPair x).1
    have hA2 : sshBondHopping n t1 t2 x ^ 2 = A ^ 2 := (sq_abs _).symm
    have hB2 : sshBondHopping n t1 t2 (x - 1) ^ 2 = B ^ 2 := (sq_abs _).symm
    have hE2 : E ^ 2 = |E| ^ 2 := (sq_abs _).symm
    have hAM : 2 * P * Q ≤ P ^ 2 + Q ^ 2 := by nlinarith [sq_nonneg (P - Q)]
    have hABnn : 0 ≤ A * B := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hCross := mul_le_mul_of_nonneg_left hAM hABnn
    rw [hA2, hB2, hE2, ← hAB]
    nlinarith [hSqLe, hCross]
  set p : ZMod (2 * n) → ℝ := fun y => ‖ψ y‖ ^ 2 with hp
  have hS1 : ∑ x, sshBondHopping n t1 t2 x ^ 2 * ‖ψ (x + 1)‖ ^ 2 =
      ∑ y, sshBondHopping n t1 t2 (y - 1) ^ 2 * p y := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * n)))
      (fun y => sshBondHopping n t1 t2 (y - 1) ^ 2 * p y)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right, hp]
  have hS2 : ∑ x, sshBondHopping n t1 t2 (x - 1) ^ 2 * ‖ψ (x - 1)‖ ^ 2 =
      ∑ y, sshBondHopping n t1 t2 y ^ 2 * p y :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod (2 * n)))
      (fun y => sshBondHopping n t1 t2 y ^ 2 * p y)
  have hS3 : ∑ x, ‖ψ (x + 1)‖ ^ 2 = ∑ y, p y :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * n))) p
  have hS4 : ∑ x, ‖ψ (x - 1)‖ ^ 2 = ∑ y, p y :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod (2 * n))) p
  have hS5 : ∑ y, sshBondHopping n t1 t2 (y - 1) ^ 2 * p y +
      ∑ y, sshBondHopping n t1 t2 y ^ 2 * p y = (t1 ^ 2 + t2 ^ 2) * ∑ y, p y := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← add_mul, (hPair y).2]
  have hTotal := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hPoint x
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, hS1, hS2, hS3, hS4] at hTotal
  have hPos : 0 < ∑ y, p y := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hNonzero
    refine Finset.sum_pos' (fun y _ => by positivity) ⟨x, Finset.mem_univ x, ?_⟩
    have := norm_pos_iff.mpr hx
    simp only [hp]
    positivity
  have hIneq : (|t1| - |t2|) ^ 2 * ∑ y, p y ≤ E ^ 2 * ∑ y, p y := by
    have hT1 : t1 ^ 2 = |t1| ^ 2 := (sq_abs _).symm
    have hT2 : t2 ^ 2 = |t2| ^ 2 := (sq_abs _).symm
    rw [hT1, hT2] at hS5
    nlinarith [hTotal, hS5]
  exact sq_le_sq.mp (le_of_mul_le_mul_right hIneq hPos)

/-- For an even number of cells both `±|t1 − t2|` are levels of the SSH ring (wave vector
`k = π/a`). With `t1 t2 ≥ 0` this attains the bound of `sshRing_gap`, so the one-particle gap
of the ring is `2|t1 − t2|`. -/
theorem sshRing_gap_attained (n : ℕ) [NeZero n] (hEven : Even n) (t1 t2 : ℝ) :
    (∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = ((|t1 - t2| : ℝ) : ℂ) • ψ) ∧
      ∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = ((-|t1 - t2| : ℝ) : ℂ) • ψ := by
  obtain ⟨m, hm⟩ := hEven
  have hm0 : (m : ℝ) ≠ 0 := by
    have hn := NeZero.ne n
    intro h
    have : m = 0 := by exact_mod_cast h
    omega
  have hk : 2 * Real.pi * (m : ℝ) / ((n : ℝ) * 1) * 1 = Real.pi := by
    rw [hm]
    push_cast
    field_simp
    ring
  have hRoot : Real.sqrt (ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq t1 t2 1
      (2 * Real.pi * (m : ℝ) / ((n : ℝ) * 1))) = |t1 - t2| := by
    rw [ChemPaperLib.MaterialsAndSolidState.BandTheory.sshBranchSq, hk, Real.cos_pi,
      show t1 ^ 2 + t2 ^ 2 + 2 * t1 * t2 * (-1) = (t1 - t2) ^ 2 by ring]
    exact Real.sqrt_sq_eq_abs _
  exact ⟨sshRing_spectrum n t1 t2 1 one_ne_zero m _ (Or.inl hRoot.symm),
    sshRing_spectrum n t1 t2 1 one_ne_zero m _ (Or.inr (by rw [hRoot]))⟩

end Coelestis.ChemicalGraph
