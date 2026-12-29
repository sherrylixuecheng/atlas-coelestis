import Coelestis.Plasma.WoltjerTorusPolynomial

/-!
# Helical curl components and helicity on the unit-torus lattice (PL-12)

The transverse real cosine–sine coefficient pair splits into orthogonal
curl eigenspaces with eigenvalues ±√(k⋅k). Using the inverse curl already
defined for these coefficients gives the modal magnetic-helicity bound.
On the unit torus each nonzero integer lattice frequency has wavevector
length at least 2π, giving the corresponding bound for finite coefficient
sums. These are Fourier-coefficient quantities, prior to physical-space
integration. A physical Parseval identification requires a nonredundant
frequency convention and complementary integration results. Infinite
series completeness and general-domain boundary conditions are separate.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators

namespace Coelestis.Plasma

/-- Dot product of real Fourier coefficient pairs, with cosine and sine
amplitudes using equal weight. -/
def woltjerModeInner
    (B D : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  B.1 ⬝ᵥ D.1 + B.2 ⬝ᵥ D.2

private abbrev Mode := (Fin 3 → ℝ) × (Fin 3 → ℝ)

private theorem modeInner_comm (B D : Mode) : woltjerModeInner B D = woltjerModeInner D B := by
  unfold woltjerModeInner
  rw [dotProduct_comm B.1 D.1, dotProduct_comm B.2 D.2]

private theorem modeInner_add (B D E : Mode) :
    woltjerModeInner (B + D) E = woltjerModeInner B E + woltjerModeInner D E := by
  simp only [woltjerModeInner, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

private theorem modeInner_smul (c : ℝ) (B D : Mode) :
    woltjerModeInner (c • B) D = c * woltjerModeInner B D := by
  change (c • B.1) ⬝ᵥ D.1 + (c • B.2) ⬝ᵥ D.2 = c * (B.1 ⬝ᵥ D.1 + B.2 ⬝ᵥ D.2)
  simp only [smul_dotProduct, smul_eq_mul, mul_add]

private theorem modeInner_self_nonneg (B : Mode) : 0 ≤ woltjerModeInner B B := by
  simp only [woltjerModeInner, dotProduct]
  exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (B.1 i))
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (B.2 i))

private theorem modeCurl_add (k : Fin 3 → ℝ) (B D : Mode) :
    woltjerModeCurl k (B + D) = woltjerModeCurl k B + woltjerModeCurl k D := by
  apply Prod.ext
  · change crossProduct k (B.2 + D.2) = crossProduct k B.2 + crossProduct k D.2
    rw [map_add]
  · change -(crossProduct k (B.1 + D.1)) = -(crossProduct k B.1) + -(crossProduct k D.1)
    rw [map_add, neg_add_rev, add_comm]

private theorem modeCurl_sub (k : Fin 3 → ℝ) (B D : Mode) :
    woltjerModeCurl k (B - D) = woltjerModeCurl k B - woltjerModeCurl k D := by
  apply Prod.ext
  · change crossProduct k (B.2 - D.2) = crossProduct k B.2 - crossProduct k D.2
    rw [map_sub]
  · change -(crossProduct k (B.1 - D.1)) = -(crossProduct k B.1) - -(crossProduct k D.1)
    rw [map_sub, neg_sub, sub_neg_eq_add, sub_eq_add_neg, add_comm]

private theorem modeCurl_smul (k : Fin 3 → ℝ) (c : ℝ) (B : Mode) :
    woltjerModeCurl k (c • B) = c • woltjerModeCurl k B := by
  apply Prod.ext
  · change crossProduct k (c • B.2) = c • crossProduct k B.2
    rw [map_smul]
  · change -(crossProduct k (c • B.1)) = c • -(crossProduct k B.1)
    rw [map_smul, smul_neg]

private theorem modeCurl_symm (k : Fin 3 → ℝ) (B D : Mode) :
    woltjerModeInner (woltjerModeCurl k B) D =
      woltjerModeInner B (woltjerModeCurl k D) := by
  have triple (a b : Fin 3 → ℝ) : (k ⨯₃ a) ⬝ᵥ b = -(a ⬝ᵥ (k ⨯₃ b)) := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation,
      ← cross_anticomm k b, dotProduct_neg]
  simp only [woltjerModeInner, woltjerModeCurl, neg_dotProduct, dotProduct_neg, triple]
  ring

private theorem modePotential_eq (k : Fin 3 → ℝ) (B : Mode) :
    woltjerModePotential k B = (k ⬝ᵥ k)⁻¹ • woltjerModeCurl k B := by
  apply Prod.ext
  · rfl
  · change -((k ⬝ᵥ k)⁻¹ • crossProduct k B.1) = (k ⬝ᵥ k)⁻¹ • -(crossProduct k B.1)
    rw [smul_neg]

/-- Every transverse coefficient pair is the sum of two orthogonal
curl eigencomponents with eigenvalues ±√(k⋅k). -/
theorem woltjer_mode_helical_split
    (k : Fin 3 → ℝ) (B : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hk : k ⬝ᵥ k ≠ 0) (ha : k ⬝ᵥ B.1 = 0) (hb : k ⬝ᵥ B.2 = 0) :
    ∃ Bplus Bminus : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      B = Bplus + Bminus ∧
      woltjerModeCurl k Bplus = Real.sqrt (k ⬝ᵥ k) • Bplus ∧
      woltjerModeCurl k Bminus = -Real.sqrt (k ⬝ᵥ k) • Bminus ∧
      woltjerModeInner Bplus Bminus = 0 := by
  let C := woltjerModeCurl k
  let w := Real.sqrt (k ⬝ᵥ k)
  have hRaw : 0 ≤ k ⬝ᵥ k := Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)
  have hw : 0 < w := Real.sqrt_pos.mpr (lt_of_le_of_ne hRaw hk.symm)
  have hwSq : w ^ 2 = k ⬝ᵥ k := Real.sq_sqrt hRaw
  have hCC : C (C B) = (k ⬝ᵥ k) • B := by
    have hInv := (woltjer_mode_coulomb_inverse k B.1 B.2 hk ha hb).1
    change woltjerModeCurl k (woltjerModePotential k B) = B at hInv
    rw [modePotential_eq, modeCurl_smul] at hInv
    change (k ⬝ᵥ k)⁻¹ • C (C B) = B at hInv
    calc
      C (C B) = (k ⬝ᵥ k) • ((k ⬝ᵥ k)⁻¹ • C (C B)) := by
        rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
      _ = _ := by rw [hInv]
  let p : Mode := (1 / 2 : ℝ) • (B + w⁻¹ • C B)
  let q : Mode := (1 / 2 : ℝ) • (B - w⁻¹ • C B)
  have hDecomp : B = p + q := by
    dsimp only [p, q]
    module
  have hScaled : w⁻¹ * (k ⬝ᵥ k) = w := by rw [← hwSq, sq, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  have hCC' : woltjerModeCurl k (woltjerModeCurl k B) = (k ⬝ᵥ k) • B := hCC
  have hp : C p = w • p := by
    change woltjerModeCurl k ((1 / 2 : ℝ) • (B + w⁻¹ • woltjerModeCurl k B)) =
      w • ((1 / 2 : ℝ) • (B + w⁻¹ • woltjerModeCurl k B))
    rw [modeCurl_smul, modeCurl_add, modeCurl_smul, hCC', smul_smul, hScaled]
    have hPlus :
        w • (B + w⁻¹ • woltjerModeCurl k B) = woltjerModeCurl k B + w • B := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hw.ne', one_smul, add_comm]
    rw [smul_comm w (1 / 2 : ℝ), hPlus]
  have hq : C q = -w • q := by
    change woltjerModeCurl k ((1 / 2 : ℝ) • (B - w⁻¹ • woltjerModeCurl k B)) =
      -w • ((1 / 2 : ℝ) • (B - w⁻¹ • woltjerModeCurl k B))
    rw [modeCurl_smul, modeCurl_sub, modeCurl_smul, hCC', smul_smul, hScaled]
    have hMinus :
        -w • (B - w⁻¹ • woltjerModeCurl k B) = woltjerModeCurl k B - w • B := by
      rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hw.ne', neg_one_smul, neg_smul,
        sub_neg_eq_add, sub_eq_add_neg, add_comm]
    rw [smul_comm (-w) (1 / 2 : ℝ), hMinus]
  have hOrth := modeCurl_symm k p q
  change woltjerModeInner (C p) q = woltjerModeInner p (C q) at hOrth
  rw [hp, hq, modeInner_smul w p q, modeInner_comm p (-w • q),
    modeInner_smul (-w) q p, modeInner_comm q p] at hOrth
  refine ⟨p, q, hDecomp, hp, hq, ?_⟩
  exact (mul_eq_zero.mp (show w * woltjerModeInner p q = 0 by linarith)).resolve_left hw.ne'

/-- The magnetic helicity of a transverse mode has absolute value at most
its squared coefficient amplitude divided by the wavevector length. -/
theorem woltjer_mode_magnetic_helicity_bound
    (k : Fin 3 → ℝ) (B : (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hk : k ⬝ᵥ k ≠ 0) (ha : k ⬝ᵥ B.1 = 0) (hb : k ⬝ᵥ B.2 = 0) :
    |woltjerModeInner (woltjerModePotential k B) B| ≤
      woltjerModeInner B B / Real.sqrt (k ⬝ᵥ k) := by
  let w := Real.sqrt (k ⬝ᵥ k)
  have hRaw : 0 ≤ k ⬝ᵥ k := Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)
  have hw : 0 < w := Real.sqrt_pos.mpr (lt_of_le_of_ne hRaw hk.symm)
  obtain ⟨p, q, hB, hp, hq, hOrth⟩ := woltjer_mode_helical_split k B hk ha hb
  change woltjerModeCurl k p = w • p at hp
  change woltjerModeCurl k q = -w • q at hq
  have hOrth' := (modeInner_comm q p).trans hOrth
  have gram (X Y Z : Mode) :
      woltjerModeInner X (Y + Z) = woltjerModeInner X Y + woltjerModeInner X Z := by
    rw [modeInner_comm X, modeInner_add, modeInner_comm Y X, modeInner_comm Z X]
  change _ ≤ woltjerModeInner B B / w
  rw [modePotential_eq, hB, modeCurl_add, hp, hq, modeInner_smul]
  simp only [modeInner_add, gram, modeInner_smul, hOrth, hOrth', mul_zero, zero_add, add_zero]
  rw [← Real.sq_sqrt hRaw, show Real.sqrt (k ⬝ᵥ k) = w from rfl]
  have hEq : (w ^ 2)⁻¹ * (w * woltjerModeInner p p + -w * woltjerModeInner q q) =
      (woltjerModeInner p p - woltjerModeInner q q) / w := by
    field_simp [hw.ne']
    ring
  rw [hEq, abs_div, abs_of_pos hw]
  apply div_le_div_of_nonneg_right _ hw.le
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (modeInner_self_nonneg p),
    abs_of_nonneg (modeInner_self_nonneg q)])

/-- On the unit torus, the absolute signed sum of modal magnetic helicities
is bounded by the total squared modal amplitude divided by 2π. -/
theorem woltjer_unitTorus_modal_helicity_bound {ι : Type*} [Fintype ι]
    (m : ι → Fin 3 → ℤ) (B : ι → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hm : ∀ j, m j ≠ 0)
    (ha : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).1 = 0)
    (hb : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (B j).2 = 0) :
    |∑ j, woltjerModeInner (woltjerModePotential (woltjerWaveVector (m j)) (B j)) (B j)| ≤
      (∑ j, woltjerModeInner (B j) (B j)) / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  let k := woltjerWaveVector (m j)
  obtain ⟨i, hi⟩ : ∃ i, m j i ≠ 0 := by
    by_contra! hall
    exact hm j (funext hall)
  have hInt : (1 : ℝ) ≤ |(m j i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hSingle : 2 * Real.pi ≤ |k i| := by
    dsimp [k, woltjerWaveVector]
    rw [abs_mul, abs_of_pos hπ]
    exact le_mul_of_one_le_left hπ.le hInt
  have hSquare : (2 * Real.pi) ^ 2 ≤ k ⬝ᵥ k := by
    calc
      _ ≤ |k i| ^ 2 := pow_le_pow_left₀ hπ.le hSingle _
      _ = k i * k i := by rw [sq_abs, pow_two]
      _ ≤ _ := Finset.single_le_sum (f := fun i => k i * k i)
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hLength : 2 * Real.pi ≤ Real.sqrt (k ⬝ᵥ k) :=
    Real.le_sqrt_of_sq_le hSquare
  have hNonzero : k ⬝ᵥ k ≠ 0 := (lt_of_lt_of_le (by positivity) hSquare).ne'
  exact (woltjer_mode_magnetic_helicity_bound k (B j) hNonzero (ha j) (hb j)).trans
    (div_le_div_of_nonneg_left (modeInner_self_nonneg (B j)) hπ hLength)

end Coelestis.Plasma
