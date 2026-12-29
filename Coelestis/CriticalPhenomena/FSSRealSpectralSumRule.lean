import Coelestis.CriticalPhenomena.FSSFiniteLongRangeOrder

/-!
# CP-105 · Real spectral sum rule on the periodic box

The oriented-bond form on the real site space admits an orthonormal eigenbasis.
Its spectrum counts every Fourier momentum with multiplicity, including the
self-inverse momenta. The proof compares the two Parseval identities through
the squared cosine and sine overlaps. For an even nonzero side length, a finite
nonzero single-site measure, measurable unit spins and positive inverse
temperature, the real positive modes obey the infrared bound. Subtracting their
total weight leaves the zero-mode second moment. This is a finite-volume result.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory WithLp
open scoped InnerProductSpace
namespace Coelestis.CriticalPhenomena

variable {d L : ℕ} [NeZero L]

/-- The oriented-bond form has a real orthonormal eigenbasis. -/
theorem fssRealEigenbasis_exists :
    ∃ (b : OrthonormalBasis (Fin (Fintype.card (Fin d → ZMod L))) ℝ
        (EuclideanSpace ℝ (Fin d → ZMod L))) (gap : Fin (Fintype.card (Fin d → ZMod L)) → ℝ),
      ∀ i (v : (Fin d → ZMod L) → ℝ),
        (∑ e : fssFITorusBond d L, (b i e.1.2 - b i e.1.1) * (v e.1.2 - v e.1.1)) =
          gap i * ∑ x, b i x * v x := by
  let D (e : fssFITorusBond d L) := EuclideanSpace.single e.1.2 (1 : ℝ) -
    EuclideanSpace.single e.1.1 1
  let T : EuclideanSpace ℝ (Fin d → ZMod L) →ₗ[ℝ] EuclideanSpace ℝ (Fin d → ZMod L) :=
    ∑ e, (InnerProductSpace.rankOne ℝ (D e) (D e)).toLinearMap
  have hT (u v : EuclideanSpace ℝ (Fin d → ZMod L)) :
      ⟪T u, v⟫_ℝ = ∑ e : fssFITorusBond d L,
        (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) := by
    unfold T
    rw [LinearMap.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun e _ => ?_
    change ⟪InnerProductSpace.rankOne ℝ (D e) (D e) u, v⟫_ℝ = _
    rw [InnerProductSpace.inner_left_rankOne_apply, real_inner_comm (D e) u]
    simp [D, inner_sub_left, EuclideanSpace.inner_single_left]
  have hSym : T.IsSymmetric := by
    intro u v
    rw [real_inner_comm (T v) u, hT, hT]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin d → ZMod L)) =
      Fintype.card (Fin d → ZMod L) := finrank_euclideanSpace
  refine ⟨hSym.eigenvectorBasis hn, hSym.eigenvalues hn, fun i v => ?_⟩
  have h := hT (hSym.eigenvectorBasis hn i) (toLp 2 v)
  rw [hSym.apply_eigenvectorBasis, real_inner_smul_left] at h
  rw [← h]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

variable {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d → ZMod L))) (gap : ι → ℝ)
    (hMode : ∀ i (v : (Fin d → ZMod L) → ℝ),
      (∑ e : fssFITorusBond d L, (b i e.1.2 - b i e.1.1) * (v e.1.2 - v e.1.1)) =
        gap i * ∑ x, b i x * v x)

include hMode in
/-- The real and complex spectra agree with multiplicity, for every weight function. -/
theorem fssRealSpectralSum (weight : ℝ → ℝ) :
    ∑ i, weight (gap i) = ∑ p : Fin d → ZMod L, weight (fssFIEigenvalue p) := by
  let C (p : Fin d → ZMod L) := toLp 2 (fssFICosMode p)
  let S (p : Fin d → ZMod L) := toLp 2 (fssFISinMode p)
  let A (i : ι) (p : Fin d → ZMod L) := ⟪b i, C p⟫_ℝ ^ 2 + ⟪b i, S p⟫_ℝ ^ 2
  let V : ℝ := Fintype.card (Fin d → ZMod L)
  have hV : 0 < V := by unfold V; positivity
  have hp (p : Fin d → ZMod L) : ∑ i, A i p = V := by
    unfold A
    rw [Finset.sum_add_distrib, b.sum_sq_inner_right, b.sum_sq_inner_right,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_add_distrib]
    simp [C, S, fssFICosMode, fssFISinMode, Real.cos_sq_add_sin_sq, V]
  have hi (i : ι) : ∑ p, A i p = V := by
    have h := fssLRO_plancherel (N := 1) (fun x _ => b i x)
    simp only [Fin.sum_univ_one, ← EuclideanSpace.real_norm_sq_eq, b.norm_eq_one,
      one_pow, mul_one] at h
    unfold V
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      zero_add]
    simp [A, C, S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, fssFICosMode,
      fssFISinMode, fssFIAngle, fssFIPairing, fssLROAngle, fssLROPairing, sq]
  have heq (i : ι) (p : Fin d → ZMod L) :
      weight (gap i) * A i p = weight (fssFIEigenvalue p) * A i p := by
    by_cases hg : gap i = fssFIEigenvalue p
    · rw [hg]
    have hz (u : (Fin d → ZMod L) → ℝ)
        (hu : (∑ e : fssFITorusBond d L, (u e.1.2 - u e.1.1) *
          (b i e.1.2 - b i e.1.1)) = fssFIEigenvalue p * ∑ x, u x * b i x) :
        ⟪b i, toLp 2 u⟫_ℝ = 0 := by
      simp only [mul_comm (u _), mul_comm (u _ - u _)] at hu
      rw [hMode i u] at hu
      have : ∑ x, b i x * u x = 0 := (mul_left_inj' (sub_ne_zero.mpr hg)).mp (by
        rw [mul_sub, mul_comm _ (gap i), mul_comm _ (fssFIEigenvalue p), hu, sub_self, zero_mul])
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using this
    simp [A, C, S, hz _ (fssFICosMode_weakForm p (b i)), hz _ (fssFISinMode_weakForm p (b i))]
  apply mul_right_cancel₀ hV.ne'
  calc
    _ = ∑ i, ∑ p, weight (gap i) * A i p := by simp_rw [← Finset.mul_sum, hi, Finset.sum_mul]
    _ = ∑ i, ∑ p, weight (fssFIEigenvalue p) * A i p := by simp_rw [heq]
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hp, Finset.sum_mul]

include hMode in
/-- For a unit real eigenmode the factor of volume in the unnormalised Fourier
bound disappears. The inverse temperature factor is exactly 2/β. -/
theorem fssRealModeSecondMoment_le (hEven : Even L) {N : ℕ}
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (k : Fin N) (i : ι) (hi : 0 < gap i) :
    (∫ ω, (∑ x, b i x * σ (ω x) k) ^ 2
        ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) ≤ 2 / β / gap i := by
  have hb : ∃ c, ∀ s k, |σ s k| ≤ c := ⟨1, fun s j => by
    rw [← sq_le_one_iff_abs_le_one, ← hUnit s]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)⟩
  have h := fssTorusGibbs_modeSecondMoment_le hEven μ₀ hσm hb hβ k (b i) hi (hMode i)
  rw [← EuclideanSpace.real_norm_sq_eq, b.norm_eq_one, one_pow, mul_one] at h
  exact h

include hMode in
/-- The expected squared real zero-mode projection, summed over all spin components,
is at least the total spin weight minus the nonzero Fourier contribution. -/
theorem fssRealZeroModeLower (hEven : Even L) {N : ℕ}
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) :
    (Fintype.card (Fin d → ZMod L) : ℝ) -
        N * ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssFIEigenvalue p ≤
      ∫ ω, ∑ i, if gap i = 0 then ∑ k, (∑ x, b i x * σ (ω x) k) ^ 2 else 0
        ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β)) := by
  let μ := fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling (d := d) (L := L) β)
  let F (i : ι) (k : Fin N) (ω : (Fin d → ZMod L) → S) :=
    (∑ x, b i x * σ (ω x) k) ^ 2
  have hJ : ∀ x y : Fin d → ZMod L, 0 ≤ fssGDTorusCoupling β x y := by
    intro x y
    unfold fssGDTorusCoupling
    split_ifs <;> linarith
  have : IsProbabilityMeasure μ := fssGDGibbsMeasure_isProbability μ₀ hσm _ hJ
  have hsum (ω : (Fin d → ZMod L) → S) : ∑ i, ∑ k, F i k ω =
      (Fintype.card (Fin d → ZMod L) : ℝ) := by
    rw [Finset.sum_comm]
    have hk (k : Fin N) : ∑ i, F i k ω = ∑ x, σ (ω x) k ^ 2 := by
      simpa [F, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm,
        EuclideanSpace.real_norm_sq_eq] using b.sum_sq_inner_right (toLp 2 (fun x => σ (ω x) k))
    simp_rw [hk]
    rw [Finset.sum_comm]
    simp [hUnit]
  have hint (i : ι) (k : Fin N) : Integrable (F i k) μ := by
    have hm : ∀ x, Measurable fun ω : (Fin d → ZMod L) → S => σ (ω x) k :=
      fun x => (measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply x))
    have hmeas : Measurable (F i k) := by unfold F; fun_prop
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Fintype.card (Fin d → ZMod L))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hsum ω]
    calc
      F i k ω ≤ ∑ j, F i j ω := Finset.single_le_sum
        (f := fun j => F i j ω) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ i, ∑ j, F i j ω := Finset.single_le_sum
        (f := fun i => ∑ j, F i j ω)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  let G (i : ι) := ∑ k, ∫ ω, F i k ω ∂μ
  have htotal : ∑ i, G i = (Fintype.card (Fin d → ZMod L) : ℝ) := by
    unfold G
    simp_rw [← integral_finsetSum _ (fun k _ => hint _ k)]
    rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hint i k))]
    simp [hsum]
  have hnonneg (i : ι) : 0 ≤ gap i := by
    have h := hMode i (b i)
    simp only [← sq, ← EuclideanSpace.real_norm_sq_eq, b.norm_eq_one, one_pow, mul_one] at h
    rw [← h]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrest : ∑ i, (if gap i = 0 then 0 else G i) ≤
      N * ∑ p ∈ Finset.univ.erase (0 : Fin d → ZMod L), 2 / β / fssFIEigenvalue p := by
    have h := fssRealSpectralSum b gap hMode (fun t => 2 / β / t)
    have hz : fssFIEigenvalue (0 : Fin d → ZMod L) = 0 := by
      simp [fssFIEigenvalue, fssFIPairing, fssFIAngle]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin d → ZMod L)), hz, div_zero,
      add_zero] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · simp [hi]
    · have hp := lt_of_le_of_ne (hnonneg i) (Ne.symm hi)
      calc
        G i ≤ ∑ _k : Fin N, 2 / β / gap i := Finset.sum_le_sum fun k _ =>
          fssRealModeSecondMoment_le b gap hMode hEven μ₀ hσm hUnit hβ k i hp
        _ = _ := by simp
  have hzero : (∫ ω, ∑ i, if gap i = 0 then ∑ k, F i k ω else 0 ∂μ) =
      ∑ i, if gap i = 0 then G i else 0 := by
    rw [integral_finsetSum _ (fun i _ => ?_)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · exact integral_finsetSum _ (fun k _ => hint i k)
      · simp
    · split_ifs
      · exact integrable_finsetSum _ (fun k _ => hint i k)
      · exact integrable_zero _ _ _
  have hsplit : (∑ i, if gap i = 0 then G i else 0) +
      (∑ i, if gap i = 0 then 0 else G i) = (Fintype.card (Fin d → ZMod L) : ℝ) := by
    rw [← Finset.sum_add_distrib, ← htotal]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  change _ ≤ ∫ ω, ∑ i, if gap i = 0 then ∑ k, F i k ω else 0 ∂μ
  rw [hzero]
  linarith

end Coelestis.CriticalPhenomena
