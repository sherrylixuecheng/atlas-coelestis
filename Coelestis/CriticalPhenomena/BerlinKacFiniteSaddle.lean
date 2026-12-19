import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# CP-19 · Berlin–Kac finite-volume spherical saddle

For zero external field, take the gaps of the finite interaction spectrum from its
largest eigenvalue, with constants absorbed into the inverse temperature `β`.
The normalized spherical constraint in spectral variables is
`∑ i, (m + gap i)⁻¹ = N * β`, where `m > 0` is the mass and `N` is the number
of modes. We assume all gaps are nonnegative and one is zero. The all-mode bound
and the zero-mode bound bracket the root of a strictly decreasing resolvent sum.
The inequality `log x < x - 1` for positive `x ≠ 1` then gives strict
minimization of the real saddle functional. The finite-volume spectral equation
and functional are the inputs here. Their relation to the hard-constraint partition
integral, the lattice thermodynamic limit, and the phase transition are outside scope.
-/

open scoped BigOperators

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- Trace of the diagonal resolvent at positive mass `m`. -/
noncomputable def berlinKacResolvent {ι : Type*} [Fintype ι] (gap : ι → ℝ) (m : ℝ) : ℝ :=
  ∑ i, (m + gap i)⁻¹

/-- Real saddle functional with constant terms and the common factor of one half omitted. -/
noncomputable def berlinKacSaddleAction {ι : Type*} [Fintype ι]
    (gap : ι → ℝ) (β m : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * β * m - ∑ i, Real.log (m + gap i)

/-- The finite spherical equation has exactly one positive mass, bracketed explicitly. -/
theorem berlinKac_finite_saddle_existsUnique {ι : Type*} [Fintype ι]
    (gap : ι → ℝ) (β : ℝ) (hβ : 0 < β) (hgap : ∀ i, 0 ≤ gap i)
    (izero : ι) (hzero : gap izero = 0) :
    ∃! m : ℝ, 0 < m ∧ berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β ∧
      ((Fintype.card ι : ℝ) * β)⁻¹ ≤ m ∧ m ≤ β⁻¹ := by
  classical
  have : Nonempty ι := ⟨izero⟩
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have htarget : 0 < (Fintype.card ι : ℝ) * β :=
    mul_pos (lt_of_lt_of_le zero_lt_one hcard) hβ
  let a : ℝ := ((Fintype.card ι : ℝ) * β)⁻¹
  let b : ℝ := β⁻¹
  have ha : 0 < a := inv_pos.mpr htarget
  have hb : 0 < b := inv_pos.mpr hβ
  have hab : a ≤ b := (inv_le_inv₀ htarget hβ).2 (by nlinarith)
  have hupper : berlinKacResolvent gap b ≤ (Fintype.card ι : ℝ) * β := by
    calc
      berlinKacResolvent gap b ≤ ∑ _i : ι, b⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        exact (inv_le_inv₀ (add_pos_of_pos_of_nonneg hb (hgap i)) hb).2 (by linarith [hgap i])
      _ = (Fintype.card ι : ℝ) * β := by simp [b]
  have hlower : (Fintype.card ι : ℝ) * β ≤ berlinKacResolvent gap a := by
    calc
      (Fintype.card ι : ℝ) * β = (a + gap izero)⁻¹ := by simp [a, hzero]
      _ ≤ berlinKacResolvent gap a := by
        apply Finset.single_le_sum (f := fun i => (a + gap i)⁻¹)
        · intro i _
          exact inv_nonneg.mpr (add_nonneg ha.le (hgap i))
        · exact Finset.mem_univ izero
  have hcont : ContinuousOn (berlinKacResolvent gap) (Set.Icc a b) := by
    apply continuousOn_finsetSum
    intro i _
    apply (continuous_id.add continuous_const).continuousOn.inv₀
    intro x hx
    exact ne_of_gt (add_pos_of_pos_of_nonneg (ha.trans_le hx.1) (hgap i))
  obtain ⟨m, hmem, hroot⟩ := intermediate_value_Icc' hab hcont ⟨hupper, hlower⟩
  have hanti : StrictAntiOn (berlinKacResolvent gap) (Set.Ioi 0) := by
    intro x hx y hy hxy
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact (inv_lt_inv₀ (add_pos_of_pos_of_nonneg hy (hgap i))
      (add_pos_of_pos_of_nonneg hx (hgap i))).2 (add_lt_add_left hxy _)
  have hm : 0 < m := ha.trans_le hmem.1
  refine ⟨m, ⟨hm, hroot, hmem.1, hmem.2⟩, ?_⟩
  rintro u ⟨hu, hueq, _, _⟩
  exact hanti.injOn hu hm (hueq.trans hroot.symm)

/-- The positive solution of the finite spherical equation strictly minimizes the real action. -/
theorem berlinKac_saddleAction_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    (gap : ι → ℝ) (β m u : ℝ) (hgap : ∀ i, 0 ≤ gap i)
    (hm : 0 < m) (hu : 0 < u) (hne : u ≠ m)
    (hsaddle : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β) :
    berlinKacSaddleAction gap β m < berlinKacSaddleAction gap β u := by
  classical
  have hterm (i : ι) :
      Real.log (u + gap i) - Real.log (m + gap i) <
        (u - m) * (m + gap i)⁻¹ := by
    have hm' : 0 < m + gap i := add_pos_of_pos_of_nonneg hm (hgap i)
    have hu' : 0 < u + gap i := add_pos_of_pos_of_nonneg hu (hgap i)
    have hratio : (u + gap i) / (m + gap i) ≠ 1 := by
      intro heq
      apply hne
      have := (div_eq_iff hm'.ne').1 heq
      linarith
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hu' hm') hratio
    rw [Real.log_div hu'.ne' hm'.ne'] at hlog
    have hrewrite :
        (u + gap i) / (m + gap i) - 1 = (u - m) * (m + gap i)⁻¹ := by
      field_simp
      ring
    rwa [hrewrite] at hlog
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hterm i)
  unfold berlinKacResolvent at hsaddle
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsaddle] at hsum
  unfold berlinKacSaddleAction
  linarith

/-- Nearest-neighbour Fourier gap in units of the dispersion prefactor on a periodic
hypercube with `d` directions and side length `L + 1`. -/
noncomputable def berlinKacTorusGap (d L : ℕ) (k : Fin d → Fin (L + 1)) : ℝ :=
  ∑ j, (1 - Real.cos (2 * Real.pi * (k j).val / (L + 1 : ℝ)))

/-- Specialization of the finite positive-mass saddle to the hypercubic Fourier symbol. -/
theorem berlinKac_torus_saddle_existsUnique (d L : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∃! m : ℝ, 0 < m ∧
      berlinKacResolvent (berlinKacTorusGap d L) m =
        (Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β ∧
      ((Fintype.card (Fin d → Fin (L + 1)) : ℝ) * β)⁻¹ ≤ m ∧ m ≤ β⁻¹ := by
  apply berlinKac_finite_saddle_existsUnique (berlinKacTorusGap d L) β hβ
    (fun k => Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (Real.cos_le_one _)))
    (fun _ => 0)
  simp [berlinKacTorusGap]

end Coelestis.CriticalPhenomena
