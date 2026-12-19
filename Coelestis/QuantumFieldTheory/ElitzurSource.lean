import Coelestis.QuantumFieldTheory.FiniteElitzur
import Mathlib

/-!
# QF-29 · Uniform removal of a local gauge-breaking source

For finite groups, the variation of the log weight along a single-site
orbit controls a bounded orbit-mean-zero observable independently of volume.
The extensive source itself need not be bounded. The local variation and
observable bound must hold uniformly to take the simultaneous limit.
-/

set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.QuantumFieldTheory

variable {G : Type*} [Group G] [Fintype G]

/-- Uniform source estimate for a finite system with log weight L. -/
theorem elitzur_source_bound {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MulAction G Ω]
    (L A : Ω → ℝ) (M δ : ℝ) (hδ : 0 ≤ δ)
    (hL : ∀ (g : G) x, |L (g • x) - L x| ≤ δ)
    (hA : ∀ x, |A x| ≤ M) (hz : ∀ x, localGaugeAverage G A x = 0) :
    |finiteGaugeExpectation (fun x => Real.exp (L x)) A| ≤ (Real.exp δ - 1) * M := by
  let w := fun x => Real.exp (L x)
  have hw (x) : 0 < w x := Real.exp_pos _
  have hw' (g : G) (x : Ω) : w (g • x) ≤ Real.exp δ * w x := by
    unfold w
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (abs_le.mp (hL g x)).2)
  have hd (g : G) (x : Ω) : |w (g • x) - w x| ≤ (Real.exp δ - 1) * w x := by
    have hrev := hw' g⁻¹ (g • x)
    rw [inv_smul_smul] at hrev
    have he := Real.one_le_exp hδ
    apply abs_le.mpr
    constructor
    · rcases le_total (w x) (w (g • x)) with h | h
      · linarith [mul_nonneg (sub_nonneg.mpr he) (hw x).le]
      · nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h)]
    · linarith [hw' g x]
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum (x : Ω) : ∑ g : G, A (g • x) = 0 :=
    (div_eq_zero_iff.mp (hz x)).resolve_right hc
  have hperm (g : G) :
      (∑ x, w (g • x) * A (g • x)) = ∑ x, w x * A x :=
    Equiv.sum_comp (MulAction.toPerm g) (fun x => w x * A x)
  have hid : (Fintype.card G : ℝ) * (∑ x, w x * A x) =
      ∑ g : G, ∑ x, (w (g • x) - w x) * A (g • x) := by
    simp only [sub_mul, Finset.sum_sub_distrib, hperm]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (g : G) (x : Ω) => w x * A (g • x))]
    simp [← Finset.mul_sum, hsum]
  have hp : 0 < ∑ x, w x := Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty
  change |(∑ x, w x * A x) / ∑ x, w x| ≤ _
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  apply (mul_le_mul_iff_right₀ (show 0 < (Fintype.card G : ℝ) by positivity)).mp
  calc
    _ = |(Fintype.card G : ℝ) * (∑ x, w x * A x)| := by rw [abs_mul, abs_of_pos (by positivity : 0 < (Fintype.card G : ℝ))]
    _ ≤ ∑ _g : G, ∑ x, (Real.exp δ - 1) * M * w x := by
      rw [hid]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul, mul_right_comm (Real.exp δ - 1) M]
      exact mul_le_mul (hd g x) (hA _) (abs_nonneg _) ((abs_nonneg _).trans (hd g x))
    _ = _ := by simp [← Finset.mul_sum]

/-- Along any sequence of finite volumes with common orbit bounds. -/
theorem elitzur_source_limit (Ω : ℕ → Type*) [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
    [∀ n, MulAction G (Ω n)] (L A : ∀ n, Ω n → ℝ) (M : ℝ) (δ : ℕ → ℝ)
    (hn : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hL : ∀ n (g : G) x, |L n (g • x) - L n x| ≤ δ n)
    (hA : ∀ n x, |A n x| ≤ M) (hz : ∀ n x, localGaugeAverage G (A n) x = 0) :
    Tendsto (fun n => finiteGaugeExpectation (fun x => Real.exp (L n x)) (A n)) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => (Real.exp (δ n) - 1) * M) atTop (𝓝 0) := by
    have he := Real.continuous_exp.continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using
      ((he.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const M)
  exact squeeze_zero_norm (fun n => by
    rw [Real.norm_eq_abs]
    exact elitzur_source_bound (L n) (A n) M (δ n) (hn n) (hL n) (hA n) (hz n)) hb

end Coelestis.QuantumFieldTheory
