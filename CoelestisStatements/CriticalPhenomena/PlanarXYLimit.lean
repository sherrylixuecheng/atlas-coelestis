import CoelestisStatements.CriticalPhenomena.PlanarXYModel
import Mathlib

/-!
# Free-box XY correlations and thermodynamic subsequences (CP-22)

The product reference law has mass one. The continuous Gibbs weight is
integrable on the compact cube and gives a strictly positive partition
function. Compactness of the countable product of correlation intervals
then gives a single sequence of radii working for every pair of sites at
fixed inverse temperature. Full convergence is proved conditional on
eventual monotonicity under box enlargement. The Ginibre comparison
needed for that hypothesis and the BKT temperature bounds are not proved.
-/

open MeasureTheory Filter
open scoped Topology

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- The product of unit intervals carries mass one, even for the smallest box. -/
theorem planarXYReference_univ (n : ℕ) : planarXYReference n Set.univ = 1 := by
  simp [planarXYReference, Measure.pi_univ, Real.volume_Icc]

private lemma angle_cont (n : ℕ) (x : ℤ × ℤ) :
    Continuous (fun θ => planarXYAngle n θ x) := by
  by_cases hx : x ∈ planarXYBox n
  · simpa only [planarXYAngle, dif_pos hx] using
      (continuous_apply (A := fun _ : ↥(planarXYBox n) => ℝ) (⟨x, hx⟩ : ↥(planarXYBox n)))
  · simp only [planarXYAngle, dif_neg hx]
    exact continuous_const

private lemma spin_cont (n : ℕ) (x y : ℤ × ℤ) :
    Continuous (fun θ => planarXYDot n θ x y) :=
  Real.continuous_cos.comp ((continuous_const (y := 2 * Real.pi)).mul
    ((angle_cont n x).sub (angle_cont n y)))

private lemma weight_cont (n : ℕ) : Continuous (planarXYWeight n).uncurry := by
  let bond := fun (x y : ℤ × ℤ) (θ : ↥(planarXYBox n) → ℝ) =>
    if y ∈ planarXYBox n then planarXYDot n θ x y else 0
  have hb (x y : ℤ × ℤ) : Continuous (bond x y) := by
    by_cases hy : y ∈ planarXYBox n
    · simpa only [bond, if_pos hy] using spin_cont n x y
    · simp only [bond, if_neg hy]
      exact continuous_const
  have hsum : Continuous (fun θ => ∑ x ∈ planarXYBox n,
      (bond x (x + (1, 0)) θ + bond x (x + (0, 1)) θ)) :=
    continuous_finsetSum _ fun x _ => (hb x (x + (1, 0))).add (hb x (x + (0, 1)))
  exact Real.continuous_exp.comp (continuous_fst.mul (hsum.comp continuous_snd))

/-- Integrability refers to the actual finite-volume Gibbs weight. -/
theorem planarXYWeight_integrable (n : ℕ) (β : ℝ) :
    Integrable (planarXYWeight n β) (planarXYReference n) := by
  have hpair : Continuous (fun θ : ↥(planarXYBox n) → ℝ => (β, θ)) :=
    continuous_const.prodMk continuous_id
  have hc := (weight_cont n).comp hpair
  change Continuous (planarXYWeight n β) at hc
  unfold planarXYReference
  rw [← Measure.restrict_pi_pi (fun _ : ↥(planarXYBox n) => (volume : Measure ℝ))
    (fun _ => Set.Icc 0 1)]
  exact hc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

/-- This excludes the zero-denominator branch of Lean's real division. -/
theorem planarXYPartition_pos (n : ℕ) (β : ℝ) :
    0 < ∫ θ, planarXYWeight n β θ ∂planarXYReference n := by
  have hs : Function.support (planarXYWeight n β) = Set.univ := by
    ext θ
    simp [Function.mem_support, planarXYWeight, Real.exp_ne_zero]
  have hn : 0 ≤ planarXYWeight n β := fun θ => (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg hn (planarXYWeight_integrable n β), hs,
    planarXYReference_univ]
  exact zero_lt_one

private lemma cube_integral_cont (n : ℕ) (f : ℝ → (↥(planarXYBox n) → ℝ) → ℝ)
    (hf : Continuous f.uncurry) :
    Continuous (fun β => ∫ θ, f β θ ∂planarXYReference n) := by
  unfold planarXYReference
  rw [← Measure.restrict_pi_pi (fun _ : ↥(planarXYBox n) => (volume : Measure ℝ))
    (fun _ => Set.Icc 0 1)]
  exact continuous_parametric_integral_of_continuous (f := f) hf
    (isCompact_univ_pi fun _ => isCompact_Icc)

/-- At fixed volume both Gibbs integrals vary continuously with inverse
temperature. No continuity of their infinite-volume limit is assumed. -/
theorem planarXYCorrelation_continuous (n : ℕ) (x y : ℤ × ℤ) :
    Continuous (fun β => planarXYCorrelation n β x y) := by
  have hnum := cube_integral_cont n
    (fun β θ => planarXYDot n θ x y * planarXYWeight n β θ)
    (((spin_cont n x y).comp continuous_snd).mul (weight_cont n))
  have hden := cube_integral_cont n (planarXYWeight n) (weight_cont n)
  exact hnum.div hden fun β => (planarXYPartition_pos n β).ne'

theorem planarXYCorrelation_self (n : ℕ) (β : ℝ) (x : ℤ × ℤ) :
    planarXYCorrelation n β x x = 1 := by
  simp [planarXYCorrelation, planarXYDot, div_self (planarXYPartition_pos n β).ne']

theorem planarXYCorrelation_symm (n : ℕ) (β : ℝ) (x y : ℤ × ℤ) :
    planarXYCorrelation n β x y = planarXYCorrelation n β y x := by
  have he : ∀ θ, planarXYDot n θ x y = planarXYDot n θ y x := by
    intro θ
    unfold planarXYDot
    rw [← neg_sub (planarXYAngle n θ y) (planarXYAngle n θ x), mul_neg, Real.cos_neg]
  simp only [planarXYCorrelation, he]

theorem planarXYCorrelation_bound (n : ℕ) (β : ℝ) (x y : ℤ × ℤ) :
    |planarXYCorrelation n β x y| ≤ 1 := by
  have hp := planarXYPartition_pos n β
  rw [planarXYCorrelation, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (planarXYWeight_integrable n β) ?_)
  refine ae_of_all _ fun θ => ?_
  have hw : 0 < planarXYWeight n β θ := Real.exp_pos _
  change |planarXYDot n θ x y * planarXYWeight n β θ| ≤ planarXYWeight n β θ
  rw [abs_mul, abs_of_pos hw]
  exact mul_le_of_le_one_left hw.le (Real.abs_cos_le_one _)

/-- A common subsequence for the entire two-point kernel, with no
monotonicity assumption. The subsequence can depend on β. -/
theorem planarXY_subsequence (β : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : (ℤ × ℤ) → (ℤ × ℤ) → ℝ,
      (∀ x y, Tendsto (fun k => planarXYCorrelation (φ k) β x y) atTop (𝓝 (G x y))) ∧
      (∀ x y, |G x y| ≤ 1) ∧ (∀ x, G x x = 1) ∧ (∀ x y, G x y = G y x) := by
  let f := fun (n : ℕ) (p : (ℤ × ℤ) × (ℤ × ℤ)) => planarXYCorrelation n β p.1 p.2
  let K := Set.univ.pi (fun _ : (ℤ × ℤ) × (ℤ × ℤ) => Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hm : ∀ n, f n ∈ K := fun n p _ => abs_le.mp (planarXYCorrelation_bound n β p.1 p.2)
  obtain ⟨g, hg, φ, hφ, hlim⟩ := hK.tendsto_subseq hm
  have h : ∀ x y, Tendsto (fun k => planarXYCorrelation (φ k) β x y) atTop (𝓝 (g (x,y))) :=
    fun x y => tendsto_pi_nhds.mp hlim (x,y)
  refine ⟨φ, hφ, fun x y => g (x,y), h, fun x y => abs_le.mpr (hg (x,y) (Set.mem_univ _)),
    fun x => tendsto_nhds_unique (h x x) ?_, fun x y => tendsto_nhds_unique (h x y) ?_⟩
  · simp only [planarXYCorrelation_self]
    exact tendsto_const_nhds
  · simpa only [planarXYCorrelation_symm _ β y x] using h y x

/-- It suffices to compare successive boxes once both sites are inside.
Earlier values can use the zero extension and need not be monotone. -/
theorem planarXY_limit_of_growth (β : ℝ) (x y : ℤ × ℤ)
    (hgrowth : ∀ n, x ∈ planarXYBox n → y ∈ planarXYBox n →
      planarXYCorrelation n β x y ≤ planarXYCorrelation (n+1) β x y) :
    ∃ r : ℝ, Tendsto (fun n => planarXYCorrelation n β x y) atTop (𝓝 r) := by
  let N := planarXYRadius x 0 + planarXYRadius y 0
  let u := fun n => planarXYCorrelation (n + N) β x y
  have hmem (a : ℤ × ℤ) (ha : planarXYRadius a 0 ≤ N) (n : ℕ) : a ∈ planarXYBox (n + N) := by
    simp [planarXYRadius] at ha
    simp [planarXYBox] <;> omega
  have hmono : Monotone u := by
    apply monotone_nat_of_le_succ
    intro n
    have hx := hmem x (Nat.le_add_right _ _) n
    have hy := hmem y (Nat.le_add_left _ _) n
    simpa only [u, Nat.add_right_comm n 1 N] using hgrowth _ hx hy
  have hbound : BddAbove (Set.range u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (abs_le.mp (planarXYCorrelation_bound (n + N) β x y)).2
  exact ⟨⨆ n, u n, (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciSup hmono hbound)⟩

end Coelestis.CriticalPhenomena
