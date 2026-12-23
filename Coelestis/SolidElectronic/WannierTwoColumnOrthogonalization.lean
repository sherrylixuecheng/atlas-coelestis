import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib

/-!
# BS-15 · Holomorphic orthogonalization of two Bloch columns

Reflecting momentum before conjugation extends the real-axis Gram
entries holomorphically in any finite number of complex variables.
A division-free Gram–Schmidt step yields two orthogonal nonzero
columns on the real locus. Principal square roots then normalize
them on an open neighborhood of that locus. They stay in the input
span; the Chern classification and extension to arbitrary frame
rank remain separate.
-/

set_option autoImplicit false
open Complex
open scoped ComplexConjugate BigOperators

namespace Coelestis.SolidElectronic

noncomputable def wannierGramPair {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ) : ℂ :=
  ∑ i, conj (v (fun j => conj (z j)) i) * w z i

noncomputable def wannierGramResidual {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ) (i : ι) : ℂ :=
  wannierGramPair v v z * w z i - wannierGramPair v w z * v z i

noncomputable def wannierGramUnit {d ι : Type*} [Fintype ι]
    (v : (d → ℂ) → ι → ℂ) (z : d → ℂ) (i : ι) : ℂ :=
  v z i / Complex.sqrt (wannierGramPair v v z)

theorem wannier_gram_pair_real_self {d ι : Type*} [Fintype ι]
    (v : (d → ℂ) → ι → ℂ) (x : d → ℝ) :
    wannierGramPair v v (fun j => x j) = ((∑ i, ‖v (fun j => x j) i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [wannierGramPair, Complex.conj_ofReal, Complex.conj_mul',
    Complex.ofReal_sum, Complex.ofReal_pow]

theorem wannier_gram_residual_orthogonal {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ) :
    wannierGramPair v (wannierGramResidual v w) z = 0 := by
  calc
    wannierGramPair v (wannierGramResidual v w) z =
        (∑ i, wannierGramPair v v z * (conj (v (fun j => conj (z j)) i) * w z i)) -
        (∑ i, wannierGramPair v w z * (conj (v (fun j => conj (z j)) i) * v z i)) := by
      simp only [wannierGramPair, wannierGramResidual, mul_sub, Finset.sum_sub_distrib]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    _ = 0 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      change wannierGramPair v v z * wannierGramPair v w z -
        wannierGramPair v w z * wannierGramPair v v z = 0
      ring

theorem wannier_gram_residual_nonzero {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ)
    (h : wannierGramPair v v z ≠ 0) (hi : ∀ c : ℂ, w z ≠ c • v z) :
    wannierGramResidual v w z ≠ 0 := by
  intro hz
  refine hi (wannierGramPair v w z / wannierGramPair v v z) (funext fun i => ?_)
  have he := congrFun hz i
  change wannierGramPair v v z * w z i - wannierGramPair v w z * v z i = 0 at he
  change w z i = wannierGramPair v w z / wannierGramPair v v z * v z i
  rw [div_mul_eq_mul_div₀]
  exact (eq_div_iff h).mpr (by simpa only [mul_comm (w z i)] using sub_eq_zero.mp he)

theorem wannier_gram_unit_real {d ι : Type*} [Fintype ι]
    (v : (d → ℂ) → ι → ℂ) (x : d → ℝ) (h : v (fun j => x j) ≠ 0) :
    ∑ i, ‖wannierGramUnit v (fun j => x j) i‖ ^ 2 = 1 := by
  let q := ∑ i, ‖v (fun j => (x j : ℂ)) i‖ ^ 2
  have hq : 0 < q := by
    obtain ⟨i, hi⟩ : ∃ i, v (fun j => x j) i ≠ 0 := by
      by_contra! hh
      exact h (funext hh)
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (f := fun j => ‖v (fun k => (x k : ℂ)) j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hs : ‖Complex.sqrt (wannierGramPair v v (fun j => x j))‖ = Real.sqrt q := by
    have hGram : wannierGramPair v v (fun j => x j) = (q : ℂ) :=
      wannier_gram_pair_real_self v x
    rw [hGram]
    simpa only [Complex.sqrt, Real.sqrt_eq_rpow, one_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hq, Nat.cast_ofNat] using
      Complex.norm_cpow_inv_nat (q : ℂ) 2
  simp_rw [wannierGramUnit, norm_div, div_pow]
  rw [← Finset.sum_div, hs, Real.sq_sqrt hq.le]
  exact div_self hq.ne'

theorem wannier_gram_units_orthogonal {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (z : d → ℂ)
    (h : wannierGramPair v w z = 0) :
    wannierGramPair (wannierGramUnit v) (wannierGramUnit w) z = 0 := by
  let A := conj (Complex.sqrt (wannierGramPair v v (fun j => conj (z j))))
  let B := Complex.sqrt (wannierGramPair w w z)
  change (∑ i, conj (v (fun j => conj (z j)) i /
      Complex.sqrt (wannierGramPair v v (fun j => conj (z j)))) * (w z i / B)) = 0
  simp only [map_div₀]
  calc
    _ = ∑ i, (conj (v (fun j => conj (z j)) i) * w z i) / (A * B) := by
      apply Finset.sum_congr rfl
      intro i _
      change conj (v (fun j => conj (z j)) i) / A * (w z i / B) = _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [← Finset.sum_div]
      change wannierGramPair v w z / (A * B) = 0
      rw [h, zero_div]

/-- A holomorphic Gram entry with positive real part permits local normalization. -/
theorem wannier_gram_unit_differentiableAt {d ι : Type*} [Fintype d] [Fintype ι]
    (v : (d → ℂ) → ι → ℂ) (z : d → ℂ) (i : ι)
    (hv : DifferentiableAt ℂ (fun w => v w i) z)
    (hG : DifferentiableAt ℂ (wannierGramPair v v) z)
    (hp : 0 < (wannierGramPair v v z).re) :
    DifferentiableAt ℂ (fun w => wannierGramUnit v w i) z := by
  have hSqrt : DifferentiableAt ℂ (fun w => Complex.sqrt (wannierGramPair v v w)) z :=
    (Complex.differentiableAt_sqrt (Complex.mem_slitPlane_iff.mpr (Or.inl hp))).fun_comp' z hG
  have hNonzero : Complex.sqrt (wannierGramPair v v z) ≠ 0 := by
    rw [Complex.sqrt]
    exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (norm_pos_iff.mp (hp.trans_le (Complex.re_le_norm _))))
  simp only [wannierGramUnit, div_eq_mul_inv]
  change DifferentiableAt ℂ ((fun w => v w i) * (fun w => Complex.sqrt (wannierGramPair v v w))⁻¹) z
  exact hv.mul (hSqrt.inv hNonzero)

theorem wannier_gram_two_column_real {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (x : d → ℝ)
    (hv : v (fun j => x j) ≠ 0)
    (hi : ∀ c : ℂ, w (fun j => x j) ≠ c • v (fun j => x j)) :
    let z : d → ℂ := fun j => x j
    let u := wannierGramResidual v w
    (∑ i, ‖wannierGramUnit v z i‖ ^ 2 = 1) ∧
    (∑ i, ‖wannierGramUnit u z i‖ ^ 2 = 1) ∧
    wannierGramPair (wannierGramUnit v) (wannierGramUnit u) z = 0 := by
  let z : d → ℂ := fun j => x j
  obtain ⟨i, hi'⟩ : ∃ i, v z i ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  have hs : 0 < ∑ j, ‖v z j‖ ^ 2 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hi')).trans_le
      (Finset.single_le_sum (f := fun j => ‖v z j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hG : wannierGramPair v v z ≠ 0 := by
    rw [wannier_gram_pair_real_self]
    exact Complex.ofReal_ne_zero.mpr hs.ne'
  exact ⟨wannier_gram_unit_real v x hv,
    wannier_gram_unit_real _ x (wannier_gram_residual_nonzero v w z hG hi),
    wannier_gram_units_orthogonal _ _ z (wannier_gram_residual_orthogonal v w z)⟩


theorem wannier_gram_pair_differentiable {d ι : Type*} [Fintype d] [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ)
    (hv : ∀ i, Differentiable ℂ (fun z => v z i))
    (hw : ∀ i, Differentiable ℂ (fun z => w z i)) :
    Differentiable ℂ (wannierGramPair v w) := by
  intro z
  unfold wannierGramPair
  apply DifferentiableAt.fun_sum
  intro i _
  have href : DifferentiableAt ℂ (fun t => conj (v (fun j => conj (t j)) i)) z := by
    have h := ((hv i) (star z)).star_star
    rw [star_star] at h
    exact h
  exact href.mul (hw i z)

theorem wannier_gram_two_column_holomorphic {d ι : Type*} [Fintype d] [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ)
    (hv : ∀ i, Differentiable ℂ (fun z => v z i))
    (hw : ∀ i, Differentiable ℂ (fun z => w z i))
    (hReal : ∀ x : d → ℝ, v (fun j => x j) ≠ 0 ∧
      ∀ c : ℂ, w (fun j => x j) ≠ c • v (fun j => x j)) :
    ∃ U : Set (d → ℂ), IsOpen U ∧ (∀ x : d → ℝ, (fun j => (x j : ℂ)) ∈ U) ∧
      ∀ i, DifferentiableOn ℂ (fun z => wannierGramUnit v z i) U ∧
        DifferentiableOn ℂ (fun z => wannierGramUnit (wannierGramResidual v w) z i) U := by
  let u := wannierGramResidual v w
  have hGv := wannier_gram_pair_differentiable v v hv hv
  have hGvw := wannier_gram_pair_differentiable v w hv hw
  have hu (i : ι) : Differentiable ℂ (fun z => u z i) :=
    (hGv.mul (hw i)).sub (hGvw.mul (hv i))
  have hGu := wannier_gram_pair_differentiable u u hu hu
  let U := {z | 0 < (wannierGramPair v v z).re} ∩ {z | 0 < (wannierGramPair u u z).re}
  have hopen (f : (d → ℂ) → ℂ) (hf : Continuous f) : IsOpen {z | 0 < (f z).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hf)
  refine ⟨U, (hopen _ hGv.continuous).inter (hopen _ hGu.continuous), ?_, ?_⟩
  · intro x
    have hpos (f : (d → ℂ) → ι → ℂ) (hf : f (fun j => x j) ≠ 0) :
        0 < (wannierGramPair f f (fun j => x j)).re := by
      obtain ⟨i, hi⟩ : ∃ i, f (fun j => x j) i ≠ 0 := by
        by_contra! hh
        exact hf (funext hh)
      rw [wannier_gram_pair_real_self, Complex.ofReal_re]
      exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
        (Finset.single_le_sum (f := fun j => ‖f (fun k => (x k : ℂ)) j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    have hp := hpos v (hReal x).1
    have hn : wannierGramPair v v (fun j => x j) ≠ 0 := by
      intro hz
      simpa [hz] using hp
    exact ⟨hp, hpos u (wannier_gram_residual_nonzero v w _ hn (hReal x).2)⟩
  · intro i
    exact ⟨fun z hz => (wannier_gram_unit_differentiableAt v z i (hv i z) (hGv z)
        hz.1).differentiableWithinAt,
      fun z hz => (wannier_gram_unit_differentiableAt u z i (hu i z) (hGu z)
        hz.2).differentiableWithinAt⟩


theorem wannier_gram_two_column_periodic {d ι : Type*} [Fintype ι]
    (v w : (d → ℂ) → ι → ℂ) (t : d → ℝ)
    (hv : Function.Periodic v (fun j => (t j : ℂ)))
    (hw : Function.Periodic w (fun j => (t j : ℂ))) :
    Function.Periodic (wannierGramUnit v) (fun j => (t j : ℂ)) ∧
      Function.Periodic (wannierGramUnit (wannierGramResidual v w)) (fun j => (t j : ℂ)) := by
  let T : d → ℂ := fun j => t j
  have hpair (f g : (d → ℂ) → ι → ℂ)
      (hf : Function.Periodic f T) (hg : Function.Periodic g T) :
      Function.Periodic (wannierGramPair f g) T := by
    intro z
    have hrefl : (fun j => conj ((z + T) j)) = (fun j => conj (z j)) + T := by
      funext j
      simp [T, Pi.add_apply, map_add]
    simp only [wannierGramPair, hrefl, hf _, hg z]
  have hu : Function.Periodic (wannierGramResidual v w) T := by
    intro z
    funext i
    have hvz : v (z + T) i = v z i := congrFun (hv z) i
    have hwz : w (z + T) i = w z i := congrFun (hw z) i
    simp only [wannierGramResidual, hpair v v hv hv z, hpair v w hv hw z, hvz, hwz]
  have hunit (f : (d → ℂ) → ι → ℂ) (hf : Function.Periodic f T) :
      Function.Periodic (wannierGramUnit f) T := by
    intro z
    funext i
    simp only [wannierGramUnit, hf z, hpair f f hf hf z]
  exact ⟨hunit v hv, hunit _ hu⟩

end Coelestis.SolidElectronic
