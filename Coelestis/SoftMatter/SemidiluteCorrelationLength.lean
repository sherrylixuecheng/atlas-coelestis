import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# PS-67 · Semidilute polymer solutions: correlation length ξ ~ R_g (c/c*)^{−ν/(3ν−1)}

**Theory.** A chain of `N` monomers of size `a` has radius of gyration `R_g = a N^ν` (Flory
exponent `ν`). Chains start to overlap at the monomer concentration
`c* = N / R_g³` (one chain per volume `R_g³`). The des Cloizeaux–de Gennes scaling argument (Daoud
et al. 1975) seeks the correlation length of the semidilute solution in the power-law form

  `ξ = A R_g (c / c*)^m`,

and imposes two conditions: `ξ = R_g` at the overlap concentration, and `ξ` must not depend on
`N` for `c > c*` (the mesh does not know the chain length). The first forces `A = 1`
(`correlationLength_overlap_iff`); the second holds iff `m = −ν / (3ν − 1)`
(`correlationLength_indep_iff`). For the Flory value `ν = 3/5` the exponent is `−3/4`, and then
`ξ = a (c a³)^{−3/4}` (`correlationLength_flory`).

**Setting and assumptions.** Pure power laws: `R_g = a N^ν` exactly, `c* = N / R_g³` without
numerical prefactor, and the power-law form of `ξ` is an ansatz. `a, c > 0`, `A ≠ 0` and
`3ν ≠ 1` are explicit hypotheses; `N` ranges over positive integers.

**Version.** Scaling (blob) argument in a good solvent; exponent `−ν/(3ν − 1)` for general `ν`,
specialised to Flory's `3/5`.

**Not covered.** The existence of a scaling function beyond the power-law ansatz, the exact
three-dimensional exponent `ν ≈ 0.588` (`m ≈ −0.77`), osmotic pressure `Π ~ c^{9/4}`,
theta-solvent and concentrated regimes, and any derivation of `R_g ~ N^ν` (see PS-22).

**Proof sketch.** `ξ = A a (c a³)^m N^{ν + (3ν − 1) m}`; a power `N^e` is constant on positive
integers iff `e = 0` (compare `N = 1` and `N = 2`).

Catalogue id: unassigned (new). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Radius of gyration `R_g = a N^ν`. -/
noncomputable def gyrationRadius (a ν : ℝ) (N : ℕ) : ℝ := a * (N : ℝ) ^ ν

/-- Overlap concentration `c* = N / R_g³`. -/
noncomputable def overlapConcentration (a ν : ℝ) (N : ℕ) : ℝ := N / gyrationRadius a ν N ^ 3

/-- Power-law correlation length `ξ = A R_g (c / c*)^m`. -/
noncomputable def correlationLength (A a ν m c : ℝ) (N : ℕ) : ℝ :=
  A * gyrationRadius a ν N * (c / overlapConcentration a ν N) ^ m

/-- Closed form `ξ = A a (c a³)^m N^{ν + (3ν − 1) m}`. -/
theorem correlationLength_eq {A a ν m c : ℝ} (ha : 0 < a) (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    correlationLength A a ν m c N =
      A * a * (c * a ^ 3) ^ m * (N : ℝ) ^ (ν + (3 * ν - 1) * m) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hratio : c / overlapConcentration a ν N = c * a ^ 3 * (N : ℝ) ^ (3 * ν - 1) := by
    have hp : ((N : ℝ) ^ ν) ^ 3 = (N : ℝ) ^ (3 * ν) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le]; ring_nf
    rw [overlapConcentration, gyrationRadius, Real.rpow_sub hN', Real.rpow_one, mul_pow, hp]
    field_simp
  rw [correlationLength, hratio, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hN'.le, gyrationRadius, add_comm ν, Real.rpow_add hN']
  ring

/-- At the overlap concentration `ξ = A R_g`. -/
theorem correlationLength_at_overlap {A a ν m : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    correlationLength A a ν m (overlapConcentration a ν N) N = A * gyrationRadius a ν N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have : overlapConcentration a ν N ≠ 0 := by
    unfold overlapConcentration gyrationRadius; positivity
  rw [correlationLength, div_self this, Real.one_rpow, mul_one]

/-- **Matching at overlap.** `ξ(c*) = R_g` iff the amplitude is `A = 1`. -/
theorem correlationLength_overlap_iff {A a ν m : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) :
    correlationLength A a ν m (overlapConcentration a ν N) N = gyrationRadius a ν N ↔ A = 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hR : gyrationRadius a ν N ≠ 0 := by unfold gyrationRadius; positivity
  rw [correlationLength_at_overlap ha hN]
  constructor
  · intro h; exact (mul_eq_right₀ hR).mp h
  · rintro rfl; ring

/-- **Chain-length independence.** For `A ≠ 0`, `ξ` takes the same value for every chain length
`N ≥ 1` iff `m = −ν / (3ν − 1)`. -/
theorem correlationLength_indep_iff {A a ν m c : ℝ} (hA : A ≠ 0) (ha : 0 < a) (hc : 0 < c)
    (hν : 3 * ν ≠ 1) :
    (∀ N : ℕ, 1 ≤ N → correlationLength A a ν m c N = correlationLength A a ν m c 1) ↔
      m = -ν / (3 * ν - 1) := by
  have hden : 3 * ν - 1 ≠ 0 := sub_ne_zero.mpr hν
  have hexp : m = -ν / (3 * ν - 1) ↔ ν + (3 * ν - 1) * m = 0 := by
    rw [eq_div_iff hden]; constructor <;> intro h <;> linarith
  rw [hexp]
  have hC : A * a * (c * a ^ 3) ^ m ≠ 0 := by
    have : 0 < (c * a ^ 3) ^ m := Real.rpow_pos_of_pos (by positivity) m
    exact mul_ne_zero (mul_ne_zero hA ha.ne') this.ne'
  simp only [correlationLength_eq ha hc (le_refl 1)]
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    rw [correlationLength_eq ha hc (by norm_num), Nat.cast_one, Real.one_rpow, mul_one] at h2
    have h3 : (2 : ℝ) ^ (ν + (3 * ν - 1) * m) = 1 := by
      have := (mul_right_inj' hC).mp (h2.trans (mul_one _).symm)
      exact_mod_cast this
    rcases lt_trichotomy (ν + (3 * ν - 1) * m) 0 with hlt | heq | hgt
    · have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hlt
      linarith
    · exact heq
    · have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hgt
      linarith
  · intro he N hN
    rw [correlationLength_eq ha hc hN, he, Real.rpow_zero, Nat.cast_one, Real.one_rpow]

/-- **Flory exponent.** For `ν = 3/5` the matching exponent is `m = −3/4`, and the
chain-length-independent correlation length is `ξ = a (c a³)^{−3/4}`. -/
theorem correlationLength_flory {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    -(3 / 5 : ℝ) / (3 * (3 / 5) - 1) = -3 / 4 ∧
      correlationLength 1 a (3 / 5) (-3 / 4) c N = a * (c * a ^ 3) ^ (-3 / 4 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  rw [correlationLength_eq ha hc hN]
  norm_num

end Coelestis.SoftMatter
