import Coelestis.Plasma.WoltjerTorusL2Reconstruction

/-!
# Bounded inverse curl and magnetic-mode reconstruction on the unit torus (PL-12)

The squared amplitude of the modal Coulomb potential is the squared
magnetic amplitude divided by the squared wavevector length. This follows
from the cross-product norm identity and transversality. Nonzero integer
frequencies on the unit torus have wavevector length at least `2π`, so
square-summable magnetic coefficients imply square-summable potential
coefficients. The strong L² reconstruction theorem then gives a weak curl
potential and the sharp magnetic-energy bound for the reconstructed field.

The real transverse magnetic modes are supplied, with pairwise distinct
frequencies and at most one representative of each opposite pair.
Completeness for an arbitrary zero-mean solenoidal field and other domain
boundary conditions require separate results.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))

/-- Inverse curl divides the squared amplitude of a transverse cosine-sine
mode by the squared length of its nonzero wavevector. -/
theorem woltjer_mode_potential_sq_eq
    (k : Point) (p : Point × Point)
    (hk : k ⬝ᵥ k ≠ 0) (ha : k ⬝ᵥ p.1 = 0) (hb : k ⬝ᵥ p.2 = 0) :
    let a := woltjerModePotential k p
    woltjerModeInner a a = woltjerModeInner p p / (k ⬝ᵥ k) := by
  dsimp only
  have hCross (v : Point) (hv : k ⬝ᵥ v = 0) :
      ((k ⬝ᵥ k)⁻¹ • (k ⨯₃ v)) ⬝ᵥ ((k ⬝ᵥ k)⁻¹ • (k ⨯₃ v)) =
        (v ⬝ᵥ v) / (k ⬝ᵥ k) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, cross_dot_cross,
      hv, zero_mul, sub_zero]
    field_simp [hk]
  simp only [woltjerModePotential, woltjerModeInner, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [hCross _ hb, hCross _ ha, ← add_div, add_comm]

private theorem potential_sq_summable (m : ℕ → Fin 3 → ℤ) (hOpp : ∀ j l, m j ≠ -m l)
    (p : ℕ → Point × Point)
    (hCos : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (p j).1 = 0)
    (hSin : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (p j).2 = 0)
    (hFieldSq : Summable (fun j => woltjerModeInner (p j) (p j))) :
    Summable (fun j =>
      let a := woltjerModePotential (woltjerWaveVector (m j)) (p j)
      woltjerModeInner a a) := by
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  apply (hFieldSq.div_const ((2 * Real.pi) ^ 2)).of_norm_bounded
  intro j
  let k := woltjerWaveVector (m j)
  have hNonzero : m j ≠ 0 := fun h => hOpp j j (by simp [h])
  obtain ⟨i, hi⟩ : ∃ i, m j i ≠ 0 := by
    by_contra! hall
    exact hNonzero (funext hall)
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
  have hK : 0 < k ⬝ᵥ k := lt_of_lt_of_le (by positivity) hSquare
  have hNorm := woltjer_mode_potential_sq_eq k (p j) hK.ne' (hCos j) (hSin j)
  have hNonneg : 0 ≤ woltjerModeInner (p j) (p j) := by
    simp only [woltjerModeInner, dotProduct]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  change ‖woltjerModeInner (woltjerModePotential k (p j)) (woltjerModePotential k (p j))‖ ≤ _
  rw [hNorm, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hNonneg hK.le)]
  exact div_le_div_of_nonneg_left hNonneg (by positivity) hSquare

/-- Square-summable transverse magnetic modes reconstruct a magnetic field,
its weak curl potential and the sharp unit-cell helicity bound. -/
theorem woltjer_torus_l2_reconstruct_of_summable_magnetic_modes
    (m : ℕ → Fin 3 → ℤ) (hInj : Function.Injective m)
    (hOpp : ∀ j l, m j ≠ -m l)
    (coeff : ℕ → Point × Point)
    (hCos : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (coeff j).1 = 0)
    (hSin : ∀ j, woltjerWaveVector (m j) ⬝ᵥ (coeff j).2 = 0)
    (hFieldSq : Summable (fun j => woltjerModeInner (coeff j) (coeff j))) :
    let k := fun j => woltjerWaveVector (m j)
    let a := fun j => woltjerModePotential (k j) (coeff j)
    let Aₙ := fun n => woltjerSynthesis (fun j : Fin n => k j) (fun j => a j)
    let Bₙ := fun n => woltjerSynthesis (fun j : Fin n => k j) (fun j => coeff j)
    ∃ A B : Point → Point,
      ∃ (hA : MemLp (fun x => asVector (A x)) 2 cellMeasure)
        (hB : MemLp (fun x => asVector (B x)) 2 cellMeasure)
        (hAₙ : ∀ n, MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure)
        (hBₙ : ∀ n, MemLp (fun x => asVector (Bₙ n x)) 2 cellMeasure),
        Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)) ∧
        Tendsto (fun n => (hBₙ n).toLp _) atTop (𝓝 (hB.toLp _)) ∧
        (∀ C : Point → Point, ContDiff ℝ 1 C → TorusPeriodic C →
          torusIntegral (fun x => B x ⬝ᵥ C x) =
            torusIntegral (fun x => A x ⬝ᵥ torusCurl C x)) ∧
        (2 * Real.pi) * |torusIntegral (fun x => A x ⬝ᵥ B x)| ≤
          torusIntegral (fun x => B x ⬝ᵥ B x) := by
  exact woltjer_torus_l2_reconstruct m hInj hOpp coeff hCos hSin hFieldSq
    (potential_sq_summable m hOpp coeff hCos hSin hFieldSq)

end Coelestis.Plasma
