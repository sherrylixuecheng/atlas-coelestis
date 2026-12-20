import CoelestisStatements.CriticalPhenomena.IsingUniformStripError
import CoelestisStatements.CriticalPhenomena.IsingStripPressure

/-!
# CP-05 · Joint thermodynamic limit of the periodic square-lattice Ising pressure

Interchanging the axes converts the uniform strip error into a Cauchy
estimate. This proves existence for every real coupling along all sequences
of diverging side lengths. The explicit Onsager integral still requires
the finite-width spectral identity.
-/

set_option autoImplicit false
open Filter Matrix
open scoped Topology
namespace Coelestis.CriticalPhenomena

theorem ising_pressure_swap (w h : ℕ) (K : ℝ) :
    isingPeriodicPressure w h K = isingPeriodicPressure h w K := by
  let transpose : (Fin (h + 1) → Fin (w + 1) → Bool) ≃
      (Fin (w + 1) → Fin (h + 1) → Bool) :=
    ⟨Function.swap, Function.swap, fun _ => rfl, fun _ => rfl⟩
  have partition : isingTorusPartition w h K = isingTorusPartition h w K := by
    unfold isingTorusPartition
    rw [← Equiv.sum_comp transpose]
    apply Finset.sum_congr rfl
    intro s _
    congr 2
    calc
      _ = _ := Finset.sum_comm
      _ = _ := by
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => add_comm _ _
  unfold isingPeriodicPressure
  rw [partition, div_div, div_div, mul_comm ((h : ℝ) + 1)]

noncomputable def isingSeamError (K : ℝ) (n : ℕ) : ℝ :=
  2 * |K| / ((n:ℝ)+1)

theorem ising_seam_vanishes (K : ℝ) :
    Tendsto (isingSeamError K) atTop (𝓝 0) := by
  have numerator : Tendsto (fun _ : ℕ => (2 * |K| : ℝ)) atTop (𝓝 (2 * |K|)) :=
    tendsto_const_nhds
  have reciprocal := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have product := numerator.mul reciprocal
  unfold isingSeamError
  simpa only [Pi.mul_apply, mul_zero, mul_one_div] using product

theorem ising_joint_pressure_bound (K : ℝ) :
    ∃ P : ℝ, ∀ w h : ℕ, dist (isingPeriodicPressure w h K) P ≤
      isingSeamError K h + isingSeamError K w := by
  choose strip hstrip using fun w => ising_uniform_strip_error w K
  let err := isingSeamError K
  have strip_bound (w h : ℕ) : dist (isingPeriodicPressure w h K) (strip w) ≤ err h := by
    simpa only [Real.dist_eq, err, isingSeamError] using hstrip w h
  have hpair (i j : ℕ) : dist (strip i) (strip j) ≤ err j + err i := calc
    _ ≤ dist (strip i) (isingPeriodicPressure i j K) +
        dist (isingPeriodicPressure i j K) (strip j) := dist_triangle _ _ _
    _ ≤ err j + err i := by
      rw [dist_comm (strip i), ising_pressure_swap i j K]
      exact add_le_add (by rw [ising_pressure_swap]; exact strip_bound i j) (strip_bound j i)
  have terr : Tendsto err atTop (𝓝 0) := ising_seam_vanishes K
  have cauchy : CauchySeq strip := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have event : ∀ᶠ n in atTop, err n < ε / 2 :=
      terr.eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 event
    exact ⟨N, fun i hi j hj => (hpair i j).trans_lt (by linarith [hN i hi, hN j hj])⟩
  obtain ⟨P, hP⟩ := cauchySeq_tendsto_of_complete cauchy
  have limit_bound (w : ℕ) : dist (strip w) P ≤ err w := by
    have le := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := strip w)).dist hP)
      (terr.add_const (err w)) (Eventually.of_forall (hpair w))
    rwa [zero_add] at le
  exact ⟨P, fun w h =>
    (dist_triangle _ (strip w) P).trans (add_le_add (strip_bound w h) (limit_bound w))⟩

theorem ising_joint_thermodynamic_limit (K : ℝ) :
    ∃ P : ℝ, ∀ w h : ℕ → ℕ, Tendsto w atTop atTop → Tendsto h atTop atTop →
      Tendsto (fun n => isingPeriodicPressure (w n) (h n) K) atTop (𝓝 P) := by
  obtain ⟨P, bound⟩ := ising_joint_pressure_bound K
  refine ⟨P, fun w h hw hh => Metric.tendsto_nhds.mpr fun ε positive => ?_⟩
  have zero_bound := ising_seam_vanishes K
  have height_small := (zero_bound.comp hh).eventually (gt_mem_nhds (half_pos positive))
  have width_small := (zero_bound.comp hw).eventually (gt_mem_nhds (half_pos positive))
  filter_upwards [height_small, width_small] with n hem wem
  exact (bound (w n) (h n)).trans_lt (by
    have he : isingSeamError K (h n) < ε / 2 := hem
    have we : isingSeamError K (w n) < ε / 2 := wem
    linarith)

/-- Once the finite row spectrum is identified the same integral works
for every aspect ratio, without a prescribed order of limits. -/
theorem ising_joint_onsager_of_spectrum (K : ℝ) (hK : 0 < K) (r : ℕ → ℝ)
    (v : ∀ w : ℕ, (Fin (w+1) → Bool) → ℝ)
    (hr : ∀ w, 0 < r w) (hv : ∀ w i, 0 < v w i)
    (he : ∀ w, isingTorusTransfer w K *ᵥ v w = r w • v w)
    (hspec : ∀ w : ℕ, Real.log (r w) =
      ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
        onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1)))
    (width height : ℕ → ℕ) (hw : Tendsto width atTop atTop) (hh : Tendsto height atTop atTop) :
    Tendsto (fun n => isingPeriodicPressure (width n) (height n) K) atTop
      (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  obtain ⟨P, bound⟩ := ising_joint_pressure_bound K
  obtain ⟨strip, hstrip, spectrum⟩ := isingTorus_iterated_pressure K hK r v hr hv he hspec
  have seam := ising_seam_vanishes K
  have fixed_width (w : ℕ) : dist (strip w) P ≤ isingSeamError K w := by
    simpa only [zero_add] using le_of_tendsto_of_tendsto
      ((hstrip w).dist (tendsto_const_nhds (x := P)))
      (seam.add_const (isingSeamError K w)) (Eventually.of_forall (bound w))
  have strip_to_P : Tendsto strip atTop (𝓝 P) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [seam.eventually (gt_mem_nhds hε)] with n hn
    exact (fixed_width n).trans_lt hn
  have pressure_to_P : Tendsto (fun n => isingPeriodicPressure (width n) (height n) K) atTop (𝓝 P) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => bound (width n) (height n)) ?_
    simpa only [Function.comp_def, zero_add] using (seam.comp hh).add (seam.comp hw)
  simpa only [tendsto_nhds_unique strip_to_P spectrum] using pressure_to_P

end CoelestisStatements.CriticalPhenomena
