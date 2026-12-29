import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.Real.Irrational
import WeylMagicFrontier.Pillar1_SICRefutation

/-!
# QI-112 · Complex Weyl overlap magnitudes of the qutrit integer witness

Interpret the encoded (3,4,5) fiducial as the complex vector (0,5,−3−4i).
Using an explicit primitive cube root and cyclic shifts, verify directly that
its squared norm is 50 and all eight nonidentity Weyl overlaps have squared
magnitude 625. Dividing by its squared norm in the inner product yields 1/4
for the normalized state's squared overlap. This bridges the encoded
fiducial to physical complex overlap data, without classifying Clifford
stabilizers.
-/

namespace Coelestis.QuantumInformation

open scoped ComplexConjugate

/-- A primitive cube root for the clock phases. -/
noncomputable def qutritCubeRoot : ℂ := (-1 / 2 : ℝ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- The rational-circle complex witness before normalization. -/
def qutritComplexWitness : Fin 3 → ℂ := ![0, 5, -3 - 4 * Complex.I]

/-- The overlap of the unnormalized witness with a cyclic Weyl displacement. -/
noncomputable def qutritWeylOverlap (p q : Fin 3) : ℂ :=
  ∑ j : Fin 3, conj (qutritComplexWitness j) *
    (qutritCubeRoot ^ (q.val * j.val) * qutritComplexWitness (j + p))

/-- The eight nontrivial complex Weyl overlaps of the normalized witness have square 1/4. -/
theorem qutrit_complex_weyl_witness :
    (∑ i : Fin 3, Complex.normSq (qutritComplexWitness i)) = 50 ∧
      ∀ p q : Fin 3, p ≠ 0 ∨ q ≠ 0 →
        Complex.normSq (qutritWeylOverlap p q / 50) = 1 / 4 := by
  let ω := qutritCubeRoot
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hωsq : Complex.normSq ω = 1 := by
    norm_num [ω, qutritCubeRoot, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    nlinarith
  have hωsum : ω ^ 2 + ω = -1 := by
    apply Complex.ext
    · norm_num [ω, qutritCubeRoot, pow_two, Complex.mul_re, Complex.mul_im]
      nlinarith
    · norm_num [ω, qutritCubeRoot, pow_two, Complex.mul_re, Complex.mul_im]
      ring
  have hω4 : ω ^ 4 = ω := by
    have h3 : ω ^ 3 = 1 := by
      linear_combination (ω - 1) * hωsum
    rw [show 4 = 3 + 1 by decide, pow_add, h3, one_mul, pow_one]
  have hEntry : Complex.normSq (-3 - 4 * Complex.I) = 25 := by
    norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have hEntryConj : Complex.normSq (-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I) = 25 := by
    norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  have hFive : conj (5 : ℂ) = 5 := by
    apply Complex.ext <;> norm_num
  have hProd : (-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I) * (-3 - 4 * Complex.I) = 25 := by
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]
  have hRoot : Complex.normSq qutritCubeRoot = 1 := hωsq
  have hOv : ∀ p q : Fin 3, p ≠ 0 ∨ q ≠ 0 → Complex.normSq (qutritWeylOverlap p q) = 625 := by
    intro p q h
    fin_cases p <;> fin_cases q <;>
      simp [qutritWeylOverlap, qutritComplexWitness, Fin.sum_univ_succ] at h ⊢
    all_goals try norm_num [hEntry, hEntryConj, hRoot]
    · have hh : (conj (5 : ℂ)) * (qutritCubeRoot * 5) +
          (-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I) *
            (qutritCubeRoot ^ 2 * (-3 - 4 * Complex.I)) = -25 := by
        calc
          _ = 25 * (ω + ω ^ 2) := by
            change _ = 25 * (qutritCubeRoot + qutritCubeRoot ^ 2)
            rw [mul_left_comm ((-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I)),
              hProd, hFive]
            ring
          _ = _ := by linear_combination (25 : ℂ) * hωsum
      rw [hh]
      norm_num [Complex.normSq_apply]
    · have hh : (conj (5 : ℂ)) * (qutritCubeRoot ^ 2 * 5) +
          (-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I) *
            (qutritCubeRoot ^ 4 * (-3 - 4 * Complex.I)) = -25 := by
        rw [show qutritCubeRoot ^ 4 = qutritCubeRoot from hω4]
        calc
          _ = 25 * (ω ^ 2 + ω) := by
            change _ = 25 * (qutritCubeRoot ^ 2 + qutritCubeRoot)
            rw [mul_left_comm ((-(conj (3 : ℂ)) + conj (4 : ℂ) * Complex.I)),
              hProd, hFive]
            ring
          _ = _ := by rw [hωsum]; norm_num
      rw [hh]
      norm_num [Complex.normSq_apply]
  refine ⟨?_, fun p q h => ?_⟩
  · norm_num [qutritComplexWitness, Fin.sum_univ_succ, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  · rw [Complex.normSq_div, hOv p q h]
    norm_num [Complex.normSq_apply]

end Coelestis.QuantumInformation

-- ==== appended: R-QI56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
# QI-56 · The full complex qutrit Clifford group and the stabilizer of the (3,4,5) witness

Appended by Claude Opus 5.5 medium (R-QI56, 2026-12-25) to the QI-112 host. The vendored file
`WeylMagicFrontier.Pillar1_SICRefutation` computes over the exact cyclotomic ring `Zeta12` with an
enumeration `allPCliff3` of 216 encoded elements `(p, q, F)`, `F ∈ SL(2, 𝔽₃)`. Here it is identified
with the complex Clifford group.

Setting: `ℂ³`, the cyclic Weyl operators `W(p,q) = XᵖZ^q` with `ω = e^{2πi/3}`. The complex Clifford
group `IsQutritClifford` consists of the unitaries `U` with `U W U* ∈ ℂ · {W(p',q')}` for every
Weyl operator `W`. Unitary only; antiunitary (extended Clifford) elements are not covered.

Results: a ring map `zeta12ToComplex : Zeta12 → ℂ` (injective, since √3 is irrational) transfers the
vendored exact checks; every enumerated element is a Clifford unitary up to scale (soundness); every
Clifford unitary is a scalar multiple of an enumerated element (completeness); distinct enumerated
elements are distinct modulo phases, so the projective group has 216 elements; and the full complex
Clifford stabilizer of `(0, 5, −3 − 4i)` is, modulo phases, the three diagonal phase elements.

Proof sketch of completeness: `U X U* = c₁W(a,c)` and `U Z U* = c₂W(b,d)`; conjugating `ZX = ωXZ`
gives `ad − bc ≡ 1`, so `F = (a b; c d) ∈ SL(2, 𝔽₃)`. The vendored covariance of the metaplectic
matrix `M_F` makes `V = M_F* U` commute with `X` and `Z` up to cube roots of unity; a Weyl operator
removes those phases and Schur's lemma (a matrix commuting with `X` and `Z` is scalar) gives
`V ∝ W(r,t)`. Moving `W(r,t)` through `M_F` yields `U ∝ W(p,q) M_F`.

Catalogue: QI-56 (extension propositions hosted under QI-112).
-/

namespace Coelestis.QuantumInformation

open scoped ComplexConjugate
open WeylMagicFrontier WeylMagicFrontier.Pillar1

/-- The ring map `ℤ[i, ω] → ℂ` sending the vendored integral basis `(1, i, ω, iω)` to complex
numbers, with `ω = qutritCubeRoot = e^{2πi/3}`. -/
noncomputable def zeta12ToComplex (x : Zeta12) : ℂ :=
  (x.a : ℂ) + (x.b : ℂ) * Complex.I + (x.c : ℂ) * qutritCubeRoot +
    (x.d : ℂ) * Complex.I * qutritCubeRoot

/-- The complex vector of an encoded qutrit vector. -/
noncomputable def vec3ToComplex (v : Vec3) : Fin 3 → ℂ :=
  ![zeta12ToComplex v.v0, zeta12ToComplex v.v1, zeta12ToComplex v.v2]

/-- The Weyl–Heisenberg displacement `W(p,q) = XᵖZ^q` on `ℂ³`: `(W(p,q))_{y,x} = ω^{q x}` when
`y = x + p (mod 3)` and `0` otherwise, matching the vendored `Vec3.actWH`. -/
noncomputable def qutritWeyl (p q : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun y x => if y = x + p then qutritCubeRoot ^ (q.val * x.val) else 0

/-- The complex image of the vendored scaled metaplectic matrix of `F` (`metaEntry`); it is
`√(metaScale F)` times a unitary. -/
noncomputable def qutritMetaplectic (F : SL2F3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun y x => zeta12ToComplex (metaEntry F y.val x.val)

/-- The complex matrix `W(p,q)·M_F` of an encoded element `(p, q, F)` of the enumeration
`allPCliff3`, the matrix of the vendored action `actPCliff3`. -/
noncomputable def pcliff3Matrix (g : PCliff3) : Matrix (Fin 3) (Fin 3) ℂ :=
  qutritWeyl ⟨g.p % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨g.q % 3, Nat.mod_lt _ (by norm_num)⟩ *
    qutritMetaplectic g.F

/-- The complex qutrit Clifford group: unitaries `U ∈ U(3)` that map every Weyl operator, under
conjugation, to a complex multiple of a Weyl operator. Unitary only: antiunitary (extended
Clifford) elements are not included. -/
def IsQutritClifford (U : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧
    ∀ p q : Fin 3, ∃ (p' q' : Fin 3) (c : ℂ), U * qutritWeyl p q * star U = c • qutritWeyl p' q'

/-! ### M1: the cube root and the ring map -/

private lemma cubeRoot_sq_add : qutritCubeRoot ^ 2 + qutritCubeRoot + 1 = 0 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · norm_num [qutritCubeRoot, pow_two, Complex.mul_re, Complex.mul_im]
    nlinarith
  · norm_num [qutritCubeRoot, pow_two, Complex.mul_re, Complex.mul_im]
    ring

private lemma cubeRoot_cube : qutritCubeRoot ^ 3 = 1 := by
  linear_combination (qutritCubeRoot - 1) * cubeRoot_sq_add

private lemma cubeRoot_ne_zero : qutritCubeRoot ≠ 0 := by
  intro h; have := cubeRoot_cube; rw [h] at this; norm_num at this

private lemma cubeRoot_pow_mod (n : ℕ) : qutritCubeRoot ^ n = qutritCubeRoot ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, cubeRoot_cube, one_pow, one_mul]

private lemma cubeRoot_pow_congr {a b : ℕ} (h : a % 3 = b % 3) :
    qutritCubeRoot ^ a = qutritCubeRoot ^ b := by
  rw [cubeRoot_pow_mod a, cubeRoot_pow_mod b, h]

private lemma cubeRoot_re : qutritCubeRoot.re = -1 / 2 := by norm_num [qutritCubeRoot]
private lemma cubeRoot_im : qutritCubeRoot.im = Real.sqrt 3 / 2 := by norm_num [qutritCubeRoot]

private lemma cubeRoot_conj : conj qutritCubeRoot = -1 - qutritCubeRoot := by
  apply Complex.ext
  · rw [Complex.conj_re, Complex.sub_re, cubeRoot_re]; norm_num
  · rw [Complex.conj_im, Complex.sub_im, cubeRoot_im]; norm_num

private lemma z_zero : zeta12ToComplex Zeta12.zero = 0 := by
  simp [zeta12ToComplex, Zeta12.zero]

private lemma z_one : zeta12ToComplex Zeta12.one = 1 := by
  simp [zeta12ToComplex, Zeta12.one]

private lemma z_ofInt (n : ℤ) : zeta12ToComplex (Zeta12.ofInt n) = n := by
  simp [zeta12ToComplex, Zeta12.ofInt]

private lemma z_add (x y : Zeta12) :
    zeta12ToComplex (Zeta12.add x y) = zeta12ToComplex x + zeta12ToComplex y := by
  simp only [zeta12ToComplex, Zeta12.add]; push_cast; ring

private lemma z_sub (x y : Zeta12) :
    zeta12ToComplex (Zeta12.sub x y) = zeta12ToComplex x - zeta12ToComplex y := by
  simp only [zeta12ToComplex, Zeta12.sub]; push_cast; ring

private lemma z_mul (x y : Zeta12) :
    zeta12ToComplex (Zeta12.mul x y) = zeta12ToComplex x * zeta12ToComplex y := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hω := cubeRoot_sq_add
  simp only [zeta12ToComplex, Zeta12.mul, GaussInt.mul, GaussInt.sub, GaussInt.add]
  push_cast
  linear_combination
    (-(((x.c : ℂ) + x.d * Complex.I) * ((y.c : ℂ) + y.d * Complex.I))) * hω +
      (-(x.b : ℂ) * y.b + x.d * y.d +
        (-(x.b : ℂ) * y.d - x.d * y.b + x.d * y.d) * qutritCubeRoot) * hI

private lemma z_conj (x : Zeta12) : zeta12ToComplex (Zeta12.conj x) = conj (zeta12ToComplex x) := by
  simp only [zeta12ToComplex, Zeta12.conj, map_add, map_mul, map_intCast, Complex.conj_I,
    cubeRoot_conj]
  push_cast; ring

private lemma z_powOmega (k : ℕ) : zeta12ToComplex (Zeta12.powOmega k) = qutritCubeRoot ^ k := by
  rw [cubeRoot_pow_mod k]
  unfold Zeta12.powOmega
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> rw [h]
  · simp [zeta12ToComplex]
  · simp [zeta12ToComplex]
  · simp [zeta12ToComplex]; linear_combination -cubeRoot_sq_add

private lemma z_eq_zero {x : Zeta12} (h : zeta12ToComplex x = 0) : x = Zeta12.zero := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [zeta12ToComplex, Complex.mul_re, Complex.mul_im, cubeRoot_re, cubeRoot_im] at hre him
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using Nat.prime_three.irrational_sqrt
  have hd : x.d = 0 := by
    by_contra hd
    have hdR : ((x.d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hd
    apply (irrational_iff_ne_rational _).1 hirr (2 * x.a - x.c) x.d hd
    field_simp
    push_cast
    linarith
  rw [hd] at hre him
  have hc : x.c = 0 := by
    by_contra hc
    have hcR : ((x.c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
    apply (irrational_iff_ne_rational _).1 hirr (-2 * x.b) x.c hc
    field_simp
    push_cast
    linarith
  rw [hc] at hre him
  have ha : x.a = 0 := by exact_mod_cast (by linarith : (x.a : ℝ) = 0)
  have hb : x.b = 0 := by exact_mod_cast (by linarith : (x.b : ℝ) = 0)
  cases x; simp_all [Zeta12.zero]

private lemma z_injective {x y : Zeta12} (h : zeta12ToComplex x = zeta12ToComplex y) : x = y := by
  have h0 : Zeta12.sub x y = Zeta12.zero := z_eq_zero (by rw [z_sub, h, sub_self])
  have := congrArg Zeta12.a h0; have := congrArg Zeta12.b h0
  have := congrArg Zeta12.c h0; have := congrArg Zeta12.d h0
  simp [Zeta12.sub, Zeta12.zero] at *
  ext <;> omega

/-! ### M1: transfer of the vendored vector operations -/

private lemma vec3_beq_iff (u v : Vec3) : Vec3.beq u v = true ↔ u = v := by
  cases u; cases v
  simp [Vec3.beq, Zeta12.beq_iff_eq, Bool.and_eq_true, and_assoc]

private lemma vec_actMeta (F : SL2F3) (v : Vec3) :
    vec3ToComplex (actMeta F v) = (qutritMetaplectic F).mulVec (vec3ToComplex v) := by
  funext y
  fin_cases y <;>
    simp [vec3ToComplex, actMeta, qutritMetaplectic, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, z_add, z_mul]

private lemma vec_actWH (p q : Fin 3) (v : Vec3) :
    vec3ToComplex (Vec3.actWH p.val q.val v) = (qutritWeyl p q).mulVec (vec3ToComplex v) := by
  funext y
  fin_cases p <;> fin_cases q <;> fin_cases y <;>
    simp [Vec3.actWH, vec3ToComplex, qutritWeyl, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, z_mul, z_powOmega]

private lemma vec_actWH' (p q : ℕ) (hp : p < 3) (hq : q < 3) (v : Vec3) :
    vec3ToComplex (Vec3.actWH p q v) = (qutritWeyl ⟨p, hp⟩ ⟨q, hq⟩).mulVec (vec3ToComplex v) :=
  vec_actWH ⟨p, hp⟩ ⟨q, hq⟩ v

private lemma vec_scale (s : Zeta12) (v : Vec3) :
    vec3ToComplex (Vec3.scale s v) = zeta12ToComplex s • vec3ToComplex v := by
  funext y; fin_cases y <;> simp [vec3ToComplex, Vec3.scale, z_mul]

private lemma matrix_eq_of_vec3 {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ∀ e ∈ [Vec3.e0, Vec3.e1, Vec3.e2],
      A.mulVec (vec3ToComplex e) = B.mulVec (vec3ToComplex e)) : A = B := by
  have h0 := h Vec3.e0 (by simp)
  have h1 := h Vec3.e1 (by simp)
  have h2 := h Vec3.e2 (by simp)
  ext i j
  fin_cases j
  · have := congrFun h0 i
    simpa [vec3ToComplex, Vec3.e0, z_one, z_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] using this
  · have := congrFun h1 i
    simpa [vec3ToComplex, Vec3.e1, z_one, z_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] using this
  · have := congrFun h2 i
    simpa [vec3ToComplex, Vec3.e2, z_one, z_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] using this

/-! ### M2: Weyl algebra over ℂ -/

private lemma weyl_exp_key : ∀ v u' v' x : Fin 3,
    (v.val * (x + u').val + v'.val * x.val) % 3 = (v.val * u'.val + (v + v').val * x.val) % 3 := by
  decide

private lemma weyl_mul (u v u' v' : Fin 3) :
    qutritWeyl u v * qutritWeyl u' v' =
      qutritCubeRoot ^ (v.val * u'.val) • qutritWeyl (u + u') (v + v') := by
  ext y x
  simp only [Matrix.mul_apply, qutritWeyl, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (x + u')]
  · rw [ite_eq_left rfl]
    by_cases hy : y = x + u' + u
    · rw [ite_eq_left hy, ite_eq_left (by rw [hy, add_assoc, add_comm u' u])]
      rw [← pow_add, ← pow_add]
      exact cubeRoot_pow_congr (weyl_exp_key v u' v' x)
    · rw [ite_eq_right hy, ite_eq_right (by rw [← add_assoc, add_right_comm]; exact hy)]
      simp
  · intro z _ hz; rw [ite_eq_right hz, mul_zero]
  · simp

private lemma weyl_zero : qutritWeyl 0 0 = 1 := by
  ext y x; simp [qutritWeyl, Matrix.one_apply]

private lemma cubeRoot_normSq_pow (n : ℕ) : conj (qutritCubeRoot ^ n) * qutritCubeRoot ^ n = 1 := by
  have : ‖qutritCubeRoot‖ = 1 := by
    have h3 : ‖qutritCubeRoot‖ ^ 3 = 1 := by rw [← norm_pow, cubeRoot_cube, norm_one]
    have hn : 0 ≤ ‖qutritCubeRoot‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖qutritCubeRoot‖ - 1), sq_nonneg (‖qutritCubeRoot‖ + 1)]
  rw [Complex.conj_mul', norm_pow, this]; simp

private lemma weyl_unitary (p q : Fin 3) : star (qutritWeyl p q) * qutritWeyl p q = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.star_apply, qutritWeyl, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x + p)]
  · rw [ite_eq_left rfl]
    by_cases hx : x = x'
    · subst hx; rw [ite_eq_left rfl, ite_eq_left rfl, Complex.star_def, cubeRoot_normSq_pow]
    · rw [ite_eq_right (by intro h; exact hx (add_right_cancel h)), ite_eq_right hx, mul_zero]
  · intro z _ hz; rw [ite_eq_right hz, star_zero, zero_mul]
  · simp

private lemma cubeRoot_ne_one : qutritCubeRoot ≠ 1 := by
  intro h; have := congrArg Complex.re h; rw [cubeRoot_re] at this; norm_num at this

private lemma cubeRoot_sq_ne_one : qutritCubeRoot ^ 2 ≠ 1 := by
  intro h
  have : qutritCubeRoot = 1 := by
    have h3 := cubeRoot_cube
    rw [pow_succ, h, one_mul] at h3; exact h3
  exact cubeRoot_ne_one this

private lemma cubeRoot_ne_sq : qutritCubeRoot ≠ qutritCubeRoot ^ 2 := by
  intro h
  apply cubeRoot_ne_one
  have h0 := cubeRoot_ne_zero
  have : qutritCubeRoot * 1 = qutritCubeRoot * qutritCubeRoot := by rw [mul_one, ← pow_two]; exact h
  exact (mul_left_cancel₀ h0 this).symm

/-- `ω^a = ω^b` only when `a ≡ b (mod 3)`. -/
private lemma cubeRoot_pow_inj {a b : ℕ} (h : qutritCubeRoot ^ a = qutritCubeRoot ^ b) : a % 3 = b % 3 := by
  rw [cubeRoot_pow_mod a, cubeRoot_pow_mod b] at h
  have ha : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hb : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (a % 3) <;> interval_cases (b % 3) <;> simp only [pow_zero, pow_one] at h
  all_goals first
    | rfl
    | exact absurd h.symm cubeRoot_ne_one
    | exact absurd h cubeRoot_ne_one
    | exact absurd h.symm cubeRoot_sq_ne_one
    | exact absurd h cubeRoot_sq_ne_one
    | exact absurd h.symm cubeRoot_ne_sq
    | exact absurd h cubeRoot_ne_sq

/-- Schur's lemma for the qutrit Weyl pair. -/
private lemma weyl_schur (S : Matrix (Fin 3) (Fin 3) ℂ) (hX : S * qutritWeyl 1 0 = qutritWeyl 1 0 * S)
    (hZ : S * qutritWeyl 0 1 = qutritWeyl 0 1 * S) : S = S 0 0 • 1 := by
  have hZe : ∀ i j : Fin 3, S i j * qutritCubeRoot ^ j.val = qutritCubeRoot ^ i.val * S i j := by
    intro i j
    have := congrFun (congrFun hZ i) j
    simpa [Matrix.mul_apply, qutritWeyl, Fin.sum_univ_three] using this
  have off : ∀ i j : Fin 3, i ≠ j → S i j = 0 := by
    intro i j hij
    have h := hZe i j
    have hne : qutritCubeRoot ^ j.val ≠ qutritCubeRoot ^ i.val := by
      intro he; apply hij; have := cubeRoot_pow_inj he
      exact (Fin.ext (by rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at this; omega))
    have : S i j * (qutritCubeRoot ^ j.val - qutritCubeRoot ^ i.val) = 0 := by
      rw [mul_sub, h]; ring
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.1 h0) hne
  have hXe : ∀ i j : Fin 3, (S * qutritWeyl 1 0) i j = (qutritWeyl 1 0 * S) i j :=
    fun i j => congrFun (congrFun hX i) j
  have d1 := hXe 1 0
  have d2 := hXe 2 1
  simp [Matrix.mul_apply, qutritWeyl, Fin.sum_univ_three] at d1 d2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [off, d1, d2]

/-! ### M3: phased Weyl operators and the metaplectic transfer -/

/-- A scalar multiple of a Weyl operator. -/
private def IsPhasedWeyl (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ (c : ℂ) (p q : Fin 3), A = c • qutritWeyl p q

private lemma phased_mul {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : IsPhasedWeyl A) (hB : IsPhasedWeyl B) :
    IsPhasedWeyl (A * B) := by
  obtain ⟨c, p, q, rfl⟩ := hA
  obtain ⟨d, p', q', rfl⟩ := hB
  refine ⟨c * d * qutritCubeRoot ^ (q.val * p'.val), p + p', q + q', ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, weyl_mul, smul_smul, smul_smul]

private lemma phased_one : IsPhasedWeyl 1 := ⟨1, 0, 0, by rw [weyl_zero, one_smul]⟩

private lemma phased_smul (c : ℂ) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : IsPhasedWeyl A) :
    IsPhasedWeyl (c • A) := by
  obtain ⟨d, p, q, rfl⟩ := hA
  exact ⟨c * d, p, q, by rw [smul_smul]⟩

private lemma phased_pow {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : IsPhasedWeyl A) (n : ℕ) :
    IsPhasedWeyl (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact phased_one
  | succ n ih => rw [pow_succ]; exact phased_mul ih hA

private lemma weyl_neg_mul (p q : Fin 3) :
    qutritWeyl (-p) (-q) * qutritWeyl p q = qutritCubeRoot ^ ((-q).val * p.val) • 1 := by
  rw [weyl_mul, neg_add_cancel, neg_add_cancel, weyl_zero]

private lemma weyl_mul_neg (p q : Fin 3) :
    qutritWeyl p q * qutritWeyl (-p) (-q) = qutritCubeRoot ^ (q.val * (-p).val) • 1 := by
  rw [weyl_mul, add_neg_cancel, add_neg_cancel, weyl_zero]

private lemma phased_star (p q : Fin 3) : IsPhasedWeyl (star (qutritWeyl p q)) := by
  set μ := qutritCubeRoot ^ (q.val * (-p).val)
  have hμ : μ ≠ 0 := pow_ne_zero _ cubeRoot_ne_zero
  refine ⟨μ⁻¹, -p, -q, ?_⟩
  calc star (qutritWeyl p q)
      = μ⁻¹ • (star (qutritWeyl p q) * (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ))) := by
        rw [Matrix.mul_smul, mul_one, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    _ = μ⁻¹ • qutritWeyl (-p) (-q) := by
        rw [← weyl_mul_neg, ← mul_assoc, weyl_unitary, one_mul]

private lemma conj_pow {M X A : Matrix (Fin 3) (Fin 3) ℂ} (h : M * X = A * M) (n : ℕ) :
    M * X ^ n = A ^ n * M := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]

private lemma twist_pow {V X : Matrix (Fin 3) (Fin 3) ℂ} {α : ℂ} (h : V * X = α • (X * V)) (n : ℕ) :
    V * X ^ n = α ^ n • (X ^ n * V) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, Matrix.smul_mul, mul_assoc, h, Matrix.mul_smul, smul_smul,
      ← mul_assoc, ← pow_succ, pow_succ α]

private lemma weyl_eq_XZ (r t : Fin 3) :
    qutritWeyl r t = qutritWeyl 1 0 ^ r.val * qutritWeyl 0 1 ^ t.val := by
  fin_cases r <;> fin_cases t <;> simp [pow_succ, weyl_mul, weyl_zero]

private lemma X_cube : qutritWeyl 1 0 ^ 3 = 1 := by simp [pow_succ, weyl_mul, weyl_zero]
private lemma Z_cube : qutritWeyl 0 1 ^ 3 = 1 := by simp [pow_succ, weyl_mul, weyl_zero]

private lemma weyl_X_comm (u v : Fin 3) :
    qutritWeyl u v * qutritWeyl 1 0 = qutritCubeRoot ^ v.val • (qutritWeyl 1 0 * qutritWeyl u v) := by
  rw [weyl_mul, weyl_mul, add_comm u 1, add_comm v 0]; simp

private lemma weyl_Z_comm (u v : Fin 3) :
    qutritCubeRoot ^ u.val • (qutritWeyl u v * qutritWeyl 0 1) = qutritWeyl 0 1 * qutritWeyl u v := by
  rw [weyl_mul, weyl_mul, add_comm u 0, add_comm v 1]; simp

private lemma weyl_smul_inj {α β : ℂ} {p q : Fin 3} (h : α • qutritWeyl p q = β • qutritWeyl p q) :
    α = β := by
  have := congrFun (congrFun h (0 + p)) 0
  simpa [qutritWeyl] using this

private lemma cube_root_cases {α : ℂ} (h : α ^ 3 = 1) : ∃ j : Fin 3, α = qutritCubeRoot ^ j.val := by
  have hω := cubeRoot_sq_add
  have h3 := cubeRoot_cube
  have hprod : (α - 1) * (α - qutritCubeRoot) * (α - qutritCubeRoot ^ 2) = 0 := by
    linear_combination h + (α - α ^ 2) * hω + (α - 1) * h3
  rcases mul_eq_zero.1 hprod with h12 | h2
  · rcases mul_eq_zero.1 h12 with h1 | h1
    · exact ⟨0, by simpa [sub_eq_zero] using h1⟩
    · exact ⟨1, by simpa [sub_eq_zero] using h1⟩
  · exact ⟨2, by simpa [sub_eq_zero] using h2⟩

private lemma sl_mem_decomp : ∀ F ∈ allSL2F3, F.a < 3 ∧ F.b < 3 ∧ F.c < 3 ∧ F.d < 3 := by decide

private lemma meta_cov (a b c d : Fin 3) (hdet : (a.val * d.val + 2 * (b.val * c.val)) % 3 = 1) :
    (∃ k : ℕ, qutritMetaplectic ⟨a.val, b.val, c.val, d.val⟩ * qutritWeyl 1 0 =
      qutritCubeRoot ^ k • (qutritWeyl a c * qutritMetaplectic ⟨a.val, b.val, c.val, d.val⟩)) ∧
    (∃ k : ℕ, qutritMetaplectic ⟨a.val, b.val, c.val, d.val⟩ * qutritWeyl 0 1 =
      qutritCubeRoot ^ k • (qutritWeyl b d * qutritMetaplectic ⟨a.val, b.val, c.val, d.val⟩)) := by
  have hmem := (mem_allSL2F3_iff a b c d).1 hdet
  have hall := List.all_eq_true.1 allSL2F3_symplectic_covariant _ hmem
  simp only [checkMetaSymplecticCov, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    vec3_beq_iff] at hall
  obtain ⟨⟨k₁, -, h₁⟩, ⟨k₂, -, h₂⟩⟩ := hall
  refine ⟨⟨k₁, ?_⟩, ⟨k₂, ?_⟩⟩
  · apply matrix_eq_of_vec3
    intro e he
    have hX : (qutritWeyl 1 0).mulVec (vec3ToComplex e) = vec3ToComplex (Vec3.actWH 1 0 e) :=
      (vec_actWH 1 0 e).symm
    have hW : ∀ w, (qutritWeyl a c).mulVec (vec3ToComplex w) =
        vec3ToComplex (Vec3.actWH a.val c.val w) := fun w => (vec_actWH a c w).symm
    rw [← Matrix.mulVec_mulVec, hX, ← vec_actMeta, h₁ e he, vec_scale, z_powOmega,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hW, vec_actMeta]
  · apply matrix_eq_of_vec3
    intro e he
    have hZ : (qutritWeyl 0 1).mulVec (vec3ToComplex e) = vec3ToComplex (Vec3.actWH 0 1 e) :=
      (vec_actWH 0 1 e).symm
    have hW : ∀ w, (qutritWeyl b d).mulVec (vec3ToComplex w) =
        vec3ToComplex (Vec3.actWH b.val d.val w) := fun w => (vec_actWH b d w).symm
    rw [← Matrix.mulVec_mulVec, hZ, ← vec_actMeta, h₂ e he, vec_scale, z_powOmega,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hW, vec_actMeta]

private lemma meta_unitary (F : SL2F3) (hF : F ∈ allSL2F3) :
    star (qutritMetaplectic F) * qutritMetaplectic F = ((metaScale F : ℤ) : ℂ) • 1 := by
  have hall := List.all_eq_true.1 allSL2F3_meta_unitary F hF
  unfold checkMetaUnitary at hall
  rw [List.all_eq_true] at hall
  ext x1 x2
  have h1 := hall x1.val (by fin_cases x1 <;> simp)
  rw [List.all_eq_true] at h1
  have h2 := h1 x2.val (by fin_cases x2 <;> simp)
  simp only [Zeta12.beq_iff_eq] at h2
  have h3 := congrArg zeta12ToComplex h2
  simp only [z_add, z_mul, z_conj] at h3
  simp only [Matrix.mul_apply, Matrix.star_apply, qutritMetaplectic, Matrix.of_apply,
    Fin.sum_univ_three, Complex.star_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h3 ⊢
  rw [h3]
  by_cases hx : x1 = x2
  · subst hx; simp [z_ofInt]
  · have : (x1.val == x2.val) = false := by simpa [Fin.val_inj] using hx
    simp [this, hx, z_zero]

private lemma metaScale_ne_zero (F : SL2F3) : ((metaScale F : ℤ) : ℂ) ≠ 0 := by
  unfold metaScale; split_ifs <;> norm_num

private lemma meta_unitary' (F : SL2F3) (hF : F ∈ allSL2F3) :
    qutritMetaplectic F * star (qutritMetaplectic F) = ((metaScale F : ℤ) : ℂ) • 1 := by
  set s : ℂ := ((metaScale F : ℤ) : ℂ)
  have hs : s ≠ 0 := metaScale_ne_zero F
  have h1 : (s⁻¹ • star (qutritMetaplectic F)) * qutritMetaplectic F = 1 := by
    rw [Matrix.smul_mul, meta_unitary F hF, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h2 := mul_eq_one_comm.1 h1
  rw [Matrix.mul_smul] at h2
  calc qutritMetaplectic F * star (qutritMetaplectic F)
      = s • (s⁻¹ • (qutritMetaplectic F * star (qutritMetaplectic F))) := by
        rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
    _ = s • 1 := by rw [h2]

private lemma meta_weyl (a b c d : Fin 3) (hdet : (a.val * d.val + 2 * (b.val * c.val)) % 3 = 1)
    (r t : Fin 3) : ∃ A, IsPhasedWeyl A ∧
      qutritMetaplectic ⟨a.val, b.val, c.val, d.val⟩ * qutritWeyl r t =
        A * qutritMetaplectic ⟨a.val, b.val, c.val, d.val⟩ := by
  obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ := meta_cov a b c d hdet
  rw [← Matrix.smul_mul] at h₁ h₂
  have hA := phased_smul (qutritCubeRoot ^ k₁) ⟨1, a, c, (one_smul _ _).symm⟩
  have hB := phased_smul (qutritCubeRoot ^ k₂) ⟨1, b, d, (one_smul _ _).symm⟩
  refine ⟨(qutritCubeRoot ^ k₁ • qutritWeyl a c) ^ r.val *
    (qutritCubeRoot ^ k₂ • qutritWeyl b d) ^ t.val,
    phased_mul (phased_pow hA _) (phased_pow hB _), ?_⟩
  rw [weyl_eq_XZ, ← mul_assoc, conj_pow h₁, mul_assoc, conj_pow h₂, ← mul_assoc]

/-! ### M4: completeness -/

private lemma conj_mul_conj (U A B : Matrix (Fin 3) (Fin 3) ℂ) (hUU : star U * U = 1) :
    U * (A * B) * star U = (U * A * star U) * (U * B * star U) := by
  simp only [mul_assoc]
  rw [← mul_assoc (star U) U (B * star U), hUU, one_mul]

private lemma conj_mul_right {U A : Matrix (Fin 3) (Fin 3) ℂ} (hUU : star U * U = 1) :
    U * A = (U * A * star U) * U := by
  rw [mul_assoc, hUU, mul_one]

private lemma det_of_comm : ∀ a b c d : Fin 3,
    (d.val * a.val) % 3 = (1 + c.val * b.val) % 3 → (a.val * d.val + 2 * (b.val * c.val)) % 3 = 1 := by
  decide

private lemma neg_cancel_exp : ∀ j : Fin 3, (j.val + (-j).val) % 3 = 0 % 3 := by decide

/-- **Completeness (QI-56).** Every complex qutrit Clifford unitary is, up to a complex scalar,
the matrix of an element of the vendored enumeration `allPCliff3`. -/
theorem qutrit_clifford_complete (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : IsQutritClifford U) :
    ∃ g ∈ allPCliff3, ∃ κ : ℂ, U = κ • pcliff3Matrix g := by
  obtain ⟨hUnit, hCl⟩ := hU
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hUnit
  have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hUnit
  obtain ⟨a, c, c₁, h₁⟩ := hCl 1 0
  obtain ⟨b, d, c₂, h₂⟩ := hCl 0 1
  have hU0 : U ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hUU'
    have := congrFun (congrFun hUU' 0) 0; simp at this
  -- the conjugated generators are nonzero multiples of Weyl operators
  have hcne : ∀ {p q p' q' : Fin 3} {c' : ℂ},
      U * qutritWeyl p q * star U = c' • qutritWeyl p' q' → c' ≠ 0 := by
    intro p q p' q' c' h hc
    rw [hc, zero_smul] at h
    have h0 : qutritWeyl p q = 0 := by
      calc qutritWeyl p q = star U * (U * qutritWeyl p q * star U) * U := by
            simp only [← mul_assoc, hUU, one_mul]; rw [mul_assoc, hUU, mul_one]
        _ = 0 := by rw [h]; simp
    have := congrFun (congrFun h0 (0 + p)) 0
    simp [qutritWeyl] at this
  have hc₁ := hcne h₁
  have hc₂ := hcne h₂
  -- symplectic condition from Z X = ω X Z
  have hZX : qutritWeyl 0 1 * qutritWeyl 1 0 = qutritCubeRoot • (qutritWeyl 1 0 * qutritWeyl 0 1) := by
    rw [weyl_mul, weyl_mul]; simp
  have hcomm := congrArg (fun T => U * T * star U) hZX
  rw [conj_mul_conj U _ _ hUU, Matrix.mul_smul, Matrix.smul_mul, conj_mul_conj U _ _ hUU,
    h₁, h₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, weyl_mul, weyl_mul,
    smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, add_comm b a, add_comm d c] at hcomm
  have hexp := weyl_smul_inj hcomm
  have hexp' : qutritCubeRoot ^ (d.val * a.val) = qutritCubeRoot ^ (1 + c.val * b.val) := by
    rw [pow_add, pow_one]
    have hcc : c₂ * c₁ ≠ 0 := mul_ne_zero hc₂ hc₁
    apply mul_left_cancel₀ hcc
    linear_combination hexp
  have hdet := det_of_comm a b c d (cubeRoot_pow_inj hexp')
  -- the metaplectic matrix of F = (a b; c d)
  set F : SL2F3 := ⟨a.val, b.val, c.val, d.val⟩ with hFdef
  have hFmem : F ∈ allSL2F3 := (mem_allSL2F3_iff a b c d).1 hdet
  set M := qutritMetaplectic F with hMdef
  set s : ℂ := ((metaScale F : ℤ) : ℂ)
  have hs : s ≠ 0 := metaScale_ne_zero F
  have hMM : star M * M = s • 1 := meta_unitary F hFmem
  have hMM' : M * star M = s • 1 := meta_unitary' F hFmem
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := meta_cov a b c d hdet
  -- X M* = ω^k (M* W₁), from M X = ω^k W₁ M
  have hXM : ∀ {k : ℕ} {Y W : Matrix (Fin 3) (Fin 3) ℂ}, M * Y = qutritCubeRoot ^ k • (W * M) →
      Y * star M = qutritCubeRoot ^ k • (star M * W) := by
    intro k Y W h
    have e1 : star M * (M * Y) * star M = s • (Y * star M) := by
      rw [← mul_assoc, hMM, Matrix.smul_mul, Matrix.smul_mul, one_mul]
    have e2 : star M * (qutritCubeRoot ^ k • (W * M)) * star M =
        s • (qutritCubeRoot ^ k • (star M * W)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc (star M) W M,
        mul_assoc (star M * W) M (star M), hMM', Matrix.mul_smul, mul_one, smul_comm]
    rw [h] at e1
    exact smul_right_injective _ hs (e1.symm.trans e2)
  set V := star M * U with hV
  have hVX : V * qutritWeyl 1 0 = (c₁ * (qutritCubeRoot ^ k₁)⁻¹) • (qutritWeyl 1 0 * V) := by
    have hX := hXM hk₁
    have hω : qutritCubeRoot ^ k₁ ≠ 0 := pow_ne_zero _ cubeRoot_ne_zero
    rw [hV, mul_assoc, conj_mul_right hUU, h₁, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc,
      ← mul_assoc]
    rw [show star M * qutritWeyl a c = (qutritCubeRoot ^ k₁)⁻¹ • (qutritWeyl 1 0 * star M) by
      rw [hX, smul_smul, inv_mul_cancel₀ hω, one_smul]]
    rw [Matrix.smul_mul, smul_smul, mul_assoc]
  have hVZ : V * qutritWeyl 0 1 = (c₂ * (qutritCubeRoot ^ k₂)⁻¹) • (qutritWeyl 0 1 * V) := by
    have hZ := hXM hk₂
    have hω : qutritCubeRoot ^ k₂ ≠ 0 := pow_ne_zero _ cubeRoot_ne_zero
    rw [hV, mul_assoc, conj_mul_right hUU, h₂, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc,
      ← mul_assoc]
    rw [show star M * qutritWeyl b d = (qutritCubeRoot ^ k₂)⁻¹ • (qutritWeyl 0 1 * star M) by
      rw [hZ, smul_smul, inv_mul_cancel₀ hω, one_smul]]
    rw [Matrix.smul_mul, smul_smul, mul_assoc]
  have hMV : M * V = s • U := by rw [hV, ← mul_assoc, hMM', Matrix.smul_mul, one_mul]
  have hV0 : V ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hMV
    exact hU0 ((smul_eq_zero.1 hMV.symm).resolve_left hs)
  -- the twisting phases are cube roots of unity
  have hroot : ∀ {α : ℂ} {Y : Matrix (Fin 3) (Fin 3) ℂ}, Y ^ 3 = 1 → V * Y = α • (Y * V) →
      α ^ 3 = 1 := by
    intro α Y hY h
    have e := twist_pow h 3
    rw [hY, mul_one, one_mul] at e
    by_contra hα
    have : (1 - α ^ 3) • V = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
    exact hV0 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hα)))
  obtain ⟨j, hj⟩ := cube_root_cases (hroot X_cube hVX)
  obtain ⟨k, hk⟩ := cube_root_cases (hroot Z_cube hVZ)
  -- cancel the phases with a Weyl operator; Schur
  set u : Fin 3 := k
  set v : Fin 3 := -j
  set S := qutritWeyl u v * V with hS
  have hSX : S * qutritWeyl 1 0 = qutritWeyl 1 0 * S := by
    rw [hS, mul_assoc, hVX, hj, Matrix.mul_smul, ← mul_assoc, weyl_X_comm, Matrix.smul_mul,
      smul_smul, ← pow_add, cubeRoot_pow_congr (neg_cancel_exp j), pow_zero, one_smul, mul_assoc]
  have hSZ : S * qutritWeyl 0 1 = qutritWeyl 0 1 * S := by
    rw [hS, mul_assoc, hVZ, hk, Matrix.mul_smul, ← mul_assoc, ← Matrix.smul_mul, weyl_Z_comm,
      mul_assoc]
  have hSch := weyl_schur S hSX hSZ
  set lam := S 0 0
  -- V is a multiple of W(-u,-v)
  set μ := qutritCubeRoot ^ ((-v).val * u.val)
  have hμ : μ ≠ 0 := pow_ne_zero _ cubeRoot_ne_zero
  have hVW : V = (lam * μ⁻¹) • qutritWeyl (-u) (-v) := by
    have e := congrArg (fun T => qutritWeyl (-u) (-v) * T) hSch
    rw [hS, ← mul_assoc, weyl_neg_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one] at e
    rw [mul_comm lam, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  -- move the Weyl operator through the metaplectic matrix
  obtain ⟨A, hA, hMA⟩ := meta_weyl a b c d hdet (-u) (-v)
  obtain ⟨κ, p, q, rfl⟩ := hA
  refine ⟨⟨p.val, q.val, F⟩, (mem_allPCliff3_iff p q a b c d).1 hdet, s⁻¹ * (lam * μ⁻¹) * κ, ?_⟩
  have hpc : pcliff3Matrix ⟨p.val, q.val, F⟩ = qutritWeyl p q * M := by
    unfold pcliff3Matrix
    congr 2 <;> exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
  rw [hpc]
  calc U = s⁻¹ • (M * V) := by rw [hMV, smul_smul, inv_mul_cancel₀ hs, one_smul]
    _ = _ := by
      rw [hVW, Matrix.mul_smul, show M * qutritWeyl (-u) (-v) = _ from hMA, Matrix.smul_mul,
        smul_smul, smul_smul]

/-! ### M5: soundness of the enumeration -/

private lemma pcliff_bounds (g : PCliff3) (hg : g ∈ allPCliff3) :
    g.p < 3 ∧ g.q < 3 ∧ g.F ∈ allSL2F3 := by
  simp only [allPCliff3, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨p, hp, q, hq, F, hF, rfl⟩ := hg
  exact ⟨show p < 3 by omega, show q < 3 by omega, hF⟩

private lemma pcliff_decomp {g : PCliff3} (hg : g ∈ allPCliff3) :
    ∃ p q a b c d : Fin 3, (a.val * d.val + 2 * (b.val * c.val)) % 3 = 1 ∧
      g = ⟨p.val, q.val, ⟨a.val, b.val, c.val, d.val⟩⟩ := by
  obtain ⟨hp, hq, hF⟩ := pcliff_bounds g hg
  obtain ⟨ha, hb, hc, hd⟩ := sl_mem_decomp _ hF
  exact ⟨⟨g.p, hp⟩, ⟨g.q, hq⟩, ⟨g.F.a, ha⟩, ⟨g.F.b, hb⟩, ⟨g.F.c, hc⟩, ⟨g.F.d, hd⟩,
    (mem_allSL2F3_iff _ _ _ _).2 hF, rfl⟩

private lemma pcliff3Matrix_eq (p q : Fin 3) (F : SL2F3) :
    pcliff3Matrix ⟨p.val, q.val, F⟩ = qutritWeyl p q * qutritMetaplectic F := by
  unfold pcliff3Matrix
  congr 2 <;> exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))

/-- **Soundness (QI-56).** Every element of `allPCliff3`, rescaled by `1/√(metaScale F)`, is a
complex qutrit Clifford unitary. -/
theorem pcliff3Matrix_clifford (g : PCliff3) (hg : g ∈ allPCliff3) :
    IsQutritClifford
      ((((Real.sqrt (metaScale g.F : ℝ))⁻¹ : ℝ) : ℂ) • pcliff3Matrix g) := by
  obtain ⟨p, q, a, b, c, d, hdet, rfl⟩ := pcliff_decomp hg
  rw [pcliff3Matrix_eq]
  have hFmem := (mem_allSL2F3_iff a b c d).1 hdet
  have hMM := meta_unitary _ hFmem
  have hMM' := meta_unitary' _ hFmem
  set F : SL2F3 := ⟨a.val, b.val, c.val, d.val⟩
  set M := qutritMetaplectic F
  set s : ℂ := ((metaScale F : ℤ) : ℂ)
  have hspos : (0 : ℝ) < ((metaScale F : ℤ) : ℝ) := by
    simp only [F, metaScale]; split_ifs <;> norm_num
  set r : ℝ := (Real.sqrt ((metaScale F : ℤ) : ℝ))⁻¹
  have hr : (r : ℂ) * (r : ℂ) * s = 1 := by
    have h : r * r * ((metaScale F : ℤ) : ℝ) = 1 := by
      simp only [r]
      rw [← mul_inv, Real.mul_self_sqrt hspos.le, inv_mul_cancel₀ hspos.ne']
    have h' := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at h'
    exact h'
  have hstar : star (r : ℂ) = r := by rw [Complex.star_def, Complex.conj_ofReal]
  set G := qutritWeyl p q * M
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', star_smul, hstar, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    have hGG : star G * G = s • 1 := by
      simp only [G, star_mul]
      rw [mul_assoc, ← mul_assoc (star (qutritWeyl p q)), weyl_unitary, one_mul, hMM]
    rw [hGG, smul_smul, hr, one_smul]
  · intro p' q'
    obtain ⟨A, hA, hMA⟩ := meta_weyl a b c d hdet p' q'
    obtain ⟨κ, p'', q'', hκ⟩ :=
      phased_mul (phased_mul ⟨1, p, q, (one_smul _ _).symm⟩ hA) (phased_star p q)
    refine ⟨p'', q'', (r : ℂ) * (r : ℂ) * s * κ, ?_⟩
    have key : G * qutritWeyl p' q' * star G =
        s • (qutritWeyl p q * A * star (qutritWeyl p q)) := by
      calc G * qutritWeyl p' q' * star G
          = qutritWeyl p q * (M * qutritWeyl p' q') * star M * star (qutritWeyl p q) := by
            simp only [G, star_mul, mul_assoc]
        _ = qutritWeyl p q * A * (M * star M) * star (qutritWeyl p q) := by
            rw [show M * qutritWeyl p' q' = A * M from hMA]; simp only [mul_assoc]
        _ = _ := by rw [hMM', Matrix.mul_smul, mul_one, Matrix.smul_mul]
    rw [star_smul, hstar, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, key, hκ,
      smul_smul, smul_smul]

/-! ### M6: the full complex Clifford stabilizer of the (3,4,5) witness -/

private lemma vec_v345 : vec3ToComplex Vec3.v345 = qutritComplexWitness := by
  funext i
  fin_cases i <;>
    simp [vec3ToComplex, Vec3.v345, Vec3.rationalFiducial, qutritComplexWitness,
      zeta12ToComplex, Zeta12.zero, Zeta12.ofInt]
  ring

private lemma vec_actPCliff (p q : Fin 3) (F : SL2F3) (v : Vec3) :
    vec3ToComplex (actPCliff3 ⟨p.val, q.val, F⟩ v) =
      (pcliff3Matrix ⟨p.val, q.val, F⟩).mulVec (vec3ToComplex v) := by
  rw [pcliff3Matrix_eq, ← Matrix.mulVec_mulVec, ← vec_actMeta, ← vec_actWH]
  rfl

/-- **Bridge (QI-56).** The ring map `ℤ[i, ω] → ℂ` is injective, so the vendored exact
equalities over `Zeta12` are equivalent to the complex ones. -/
theorem zeta12ToComplex_injective : Function.Injective zeta12ToComplex :=
  fun _ _ h => z_injective h

/-- **Bridge (QI-56).** On every element of `allPCliff3`, the vendored encoded action
`actPCliff3` is the complex matrix `pcliff3Matrix`. -/
theorem pcliff3Matrix_mulVec_encoded (g : PCliff3) (hg : g ∈ allPCliff3) (v : Vec3) :
    vec3ToComplex (actPCliff3 g v) = (pcliff3Matrix g).mulVec (vec3ToComplex v) := by
  obtain ⟨p, q, a, b, c, d, -, rfl⟩ := pcliff_decomp hg
  exact vec_actPCliff p q _ v

private lemma collinear_of_vec {u w : Vec3} {μ : ℂ}
    (h : vec3ToComplex w = μ • vec3ToComplex u) : Vec3.isCollinear u w = true := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [vec3ToComplex] at h0 h1 h2
  unfold Vec3.isCollinear
  simp only [Bool.and_eq_true, Zeta12.beq_iff_eq]
  refine ⟨⟨z_injective ?_, z_injective ?_⟩, z_injective ?_⟩ <;>
    rw [z_mul, z_mul] <;> simp only [h0, h1, h2] <;> ring

private lemma unitary_ne_zero {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    U ≠ 0 := by
  intro h0
  have h1 := Matrix.mem_unitaryGroup_iff.1 hU
  rw [h0, zero_mul] at h1
  have := congrFun (congrFun h1 0) 0
  simp at this

/-- **Full complex stabilizer of the (3,4,5) witness (QI-56).** A complex qutrit Clifford unitary
has `(0, 5, −3 − 4i)` as an eigenvector exactly when it is a scalar multiple of the matrix of one
of the three diagonal phase elements `diagPhaseGroup`. -/
theorem qutrit_clifford_stabilizer_v345 (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : IsQutritClifford U) :
    (∃ ev : ℂ, U.mulVec qutritComplexWitness = ev • qutritComplexWitness) ↔
      ∃ g ∈ diagPhaseGroup, ∃ κ : ℂ, U = κ • pcliff3Matrix g := by
  constructor
  · rintro ⟨ev, hev⟩
    obtain ⟨g, hg, κ, hUκ⟩ := qutrit_clifford_complete U hU
    have hκ : κ ≠ 0 := by
      rintro rfl; rw [zero_smul] at hUκ; exact unitary_ne_zero hU.1 hUκ
    refine ⟨g, ?_, κ, hUκ⟩
    rw [← v345_exact_clifford_stabilizer]
    unfold stabilizerOf
    rw [List.mem_filter]
    refine ⟨hg, ?_⟩
    obtain ⟨p, q, a, b, c, d, -, rfl⟩ := pcliff_decomp hg
    apply collinear_of_vec (μ := κ⁻¹ * ev)
    rw [vec_actPCliff, vec_v345, mul_smul, ← hev, hUκ, Matrix.smul_mulVec, smul_smul,
      inv_mul_cancel₀ hκ, one_smul]
  · rintro ⟨g, hg, κ, rfl⟩
    have hgmem : g ∈ allPCliff3 := by
      rw [← v345_exact_clifford_stabilizer] at hg
      exact (List.mem_filter.1 hg).1
    have hact := diagPhaseGroup_fixes_2d_subspace (Zeta12.ofInt 5) ⟨-3, -4, 0, 0⟩ g hg
    refine ⟨κ * zeta12ToComplex (Zeta12.powOmega (2 * g.F.c)), ?_⟩
    obtain ⟨p, q, a, b, c, d, -, rfl⟩ := pcliff_decomp hgmem
    rw [Matrix.smul_mulVec, ← vec_v345, ← vec_actPCliff,
      show Vec3.v345 = ⟨Zeta12.zero, Zeta12.ofInt 5, ⟨-3, -4, 0, 0⟩⟩ from rfl, hact, vec_scale,
      smul_smul]

/-! ### M7: distinct enumerated elements are distinct modulo phases -/

private lemma weyl_indep {α β : ℂ} {u v u' v' : Fin 3} (hα : α ≠ 0)
    (h : α • qutritWeyl u v = β • qutritWeyl u' v') : u = u' ∧ v = v' := by
  have e0 := congrFun (congrFun h (0 + u)) 0
  simp only [Matrix.smul_apply, qutritWeyl, Matrix.of_apply, smul_eq_mul] at e0
  by_cases hu : u = u'
  · subst hu
    simp at e0
    refine ⟨rfl, ?_⟩
    have e1 := congrFun (congrFun h (1 + u)) 1
    simp only [Matrix.smul_apply, qutritWeyl, Matrix.of_apply, smul_eq_mul, e0] at e1
    simp only [ite_true, Fin.val_one, mul_one] at e1
    have hβ : β ≠ 0 := by intro hb; apply hα; simp_all
    have hv := cubeRoot_pow_inj (mul_left_cancel₀ hβ e1)
    exact Fin.ext (by rw [Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt v'.isLt] at hv; exact hv)
  · exfalso
    rw [ite_eq_left (by simp), ite_eq_right (by simpa using hu)] at e0
    simp at e0
    exact hα e0

private lemma weyl_comm_phase (p q u v : Fin 3) :
    ∃ θ : ℂ, θ ≠ 0 ∧ qutritWeyl p q * qutritWeyl u v = θ • (qutritWeyl u v * qutritWeyl p q) := by
  refine ⟨qutritCubeRoot ^ (q.val * u.val) * (qutritCubeRoot ^ (v.val * p.val))⁻¹,
    mul_ne_zero (pow_ne_zero _ cubeRoot_ne_zero) (inv_ne_zero (pow_ne_zero _ cubeRoot_ne_zero)), ?_⟩
  rw [weyl_mul, weyl_mul, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ cubeRoot_ne_zero),
    mul_one, add_comm u p, add_comm v q]

private lemma pcliff_cov (p q a b c d : Fin 3) (hdet : (a.val * d.val + 2 * (b.val * c.val)) % 3 = 1) :
    (∃ θ : ℂ, θ ≠ 0 ∧ pcliff3Matrix ⟨p.val, q.val, ⟨a.val, b.val, c.val, d.val⟩⟩ * qutritWeyl 1 0 =
      θ • (qutritWeyl a c * pcliff3Matrix ⟨p.val, q.val, ⟨a.val, b.val, c.val, d.val⟩⟩)) ∧
    (∃ θ : ℂ, θ ≠ 0 ∧ pcliff3Matrix ⟨p.val, q.val, ⟨a.val, b.val, c.val, d.val⟩⟩ * qutritWeyl 0 1 =
      θ • (qutritWeyl b d * pcliff3Matrix ⟨p.val, q.val, ⟨a.val, b.val, c.val, d.val⟩⟩)) := by
  obtain ⟨⟨k₁, h₁⟩, ⟨k₂, h₂⟩⟩ := meta_cov a b c d hdet
  obtain ⟨θ₁, hθ₁, e₁⟩ := weyl_comm_phase p q a c
  obtain ⟨θ₂, hθ₂, e₂⟩ := weyl_comm_phase p q b d
  rw [pcliff3Matrix_eq]
  refine ⟨⟨qutritCubeRoot ^ k₁ * θ₁, mul_ne_zero (pow_ne_zero _ cubeRoot_ne_zero) hθ₁, ?_⟩,
    ⟨qutritCubeRoot ^ k₂ * θ₂, mul_ne_zero (pow_ne_zero _ cubeRoot_ne_zero) hθ₂, ?_⟩⟩
  · rw [mul_assoc, h₁, Matrix.mul_smul, ← mul_assoc, e₁, Matrix.smul_mul, smul_smul, mul_assoc]
  · rw [mul_assoc, h₂, Matrix.mul_smul, ← mul_assoc, e₂, Matrix.smul_mul, smul_smul, mul_assoc]

private lemma pcliff_gram (p q a b c d : Fin 3) (hdet : (a.val * d.val + 2 * (b.val * c.val)) % 3 = 1) :
    pcliff3Matrix ⟨p.val, q.val, ⟨a.val, b.val, c.val, d.val⟩⟩ *
        star (pcliff3Matrix ⟨p.val, q.val, ⟨a.val, b.val, c.val, d.val⟩⟩) =
      ((metaScale ⟨a.val, b.val, c.val, d.val⟩ : ℤ) : ℂ) • 1 := by
  have hFmem := (mem_allSL2F3_iff a b c d).1 hdet
  have hWW : qutritWeyl p q * star (qutritWeyl p q) = 1 := mul_eq_one_comm.1 (weyl_unitary p q)
  rw [pcliff3Matrix_eq, star_mul, mul_assoc, ← mul_assoc (qutritMetaplectic _),
    meta_unitary' _ hFmem, Matrix.smul_mul, one_mul, Matrix.mul_smul, hWW]

/-- **Distinct modulo phases (QI-56).** Two elements of `allPCliff3` whose matrices agree up to a
scalar are equal; with `allPCliff3_card` and `allPCliff3_nodup` the projective complex qutrit
Clifford group has exactly 216 elements. -/
theorem pcliff3Matrix_proj_injective {g g' : PCliff3} (hg : g ∈ allPCliff3)
    (hg' : g' ∈ allPCliff3) {κ : ℂ} (h : pcliff3Matrix g = κ • pcliff3Matrix g') : g = g' := by
  obtain ⟨p, q, a, b, c, d, hdet, rfl⟩ := pcliff_decomp hg
  obtain ⟨p', q', a', b', c', d', hdet', rfl⟩ := pcliff_decomp hg'
  set G := pcliff3Matrix ⟨p.val, q.val, ⟨a.val, b.val, c.val, d.val⟩⟩ with hGdef
  set G' := pcliff3Matrix ⟨p'.val, q'.val, ⟨a'.val, b'.val, c'.val, d'.val⟩⟩ with hG'def
  set s : ℂ := ((metaScale ⟨a.val, b.val, c.val, d.val⟩ : ℤ) : ℂ)
  have hs : s ≠ 0 := metaScale_ne_zero _
  have hGs : G * star G = s • 1 := pcliff_gram p q a b c d hdet
  -- compare the images of a generator
  have hcmp : ∀ {Y W W' : Matrix (Fin 3) (Fin 3) ℂ} {θ θ' : ℂ}, θ ≠ 0 →
      G * Y = θ • (W * G) → G' * Y = θ' • (W' * G') → (θ * s) • W = (θ' * s) • W' := by
    intro Y W W' θ θ' _ hY hY'
    have e : θ • (W * G) = θ' • (W' * G) := by
      calc θ • (W * G) = G * Y := hY.symm
        _ = κ • (G' * Y) := by rw [h, Matrix.smul_mul]
        _ = κ • (θ' • (W' * G')) := by rw [hY']
        _ = θ' • (W' * (κ • G')) := by rw [Matrix.mul_smul, smul_comm]
        _ = θ' • (W' * G) := by rw [← h]
    have e2 := congrArg (fun T => T * star G) e
    simp only [Matrix.smul_mul, mul_assoc, hGs, Matrix.mul_smul, mul_one, smul_smul] at e2
    exact e2
  obtain ⟨⟨θ₁, hθ₁, hX⟩, ⟨θ₂, hθ₂, hZ⟩⟩ := pcliff_cov p q a b c d hdet
  obtain ⟨⟨θ₁', -, hX'⟩, ⟨θ₂', -, hZ'⟩⟩ := pcliff_cov p' q' a' b' c' d' hdet'
  obtain ⟨rfl, rfl⟩ := weyl_indep (mul_ne_zero hθ₁ hs) (hcmp hθ₁ hX hX')
  obtain ⟨rfl, rfl⟩ := weyl_indep (mul_ne_zero hθ₂ hs) (hcmp hθ₂ hZ hZ')
  -- equal metaplectic parts: compare the Weyl translations
  rw [hGdef, hG'def, pcliff3Matrix_eq, pcliff3Matrix_eq] at h
  have hFmem := (mem_allSL2F3_iff a b c d).1 hdet
  have e := congrArg (fun T => T * star (qutritMetaplectic ⟨a.val, b.val, c.val, d.val⟩)) h
  simp only [Matrix.smul_mul, mul_assoc, meta_unitary' _ hFmem, Matrix.mul_smul, mul_one,
    smul_smul] at e
  rw [← one_smul ℂ (s • qutritWeyl p q), smul_smul] at e
  obtain ⟨rfl, rfl⟩ := weyl_indep (by simpa using hs) e
  rfl

end Coelestis.QuantumInformation
