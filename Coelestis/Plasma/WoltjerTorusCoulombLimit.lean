import Coelestis.Plasma.WoltjerTorusGalerkinExpansion

/-!
# Strong Coulomb-potential cutoff limit on the unit three-torus (PL-12)

A real Haar-L² field satisfies Fourier solenoidality and has vanishing
harmonic coefficient. The nested Galerkin fields converge strongly on
the physical unit cell. The inverse-curl multiplier bounds the squared
potential tail by the squared magnetic tail, so the explicit Coulomb
cutoffs also converge strongly. Periodic integration by parts identifies
the weak curl and divergence of their limit. Helicity is the integrated
potential–field pairing, and magnetic permeability is normalized to one.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set LerayHopf
open scoped Topology

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "Frequency" => (Fin 3 → ℤ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "asVector" => (WithLp.toLp 2 : Point → EuclideanSpace ℝ (Fin 3))
local notation "quotientMap" => (fun (x : Point) (i : Fin 3) => (x i : UnitAddCircle))
local notation "CellL2" => (Lp (EuclideanSpace ℝ (Fin 3)) 2 cellMeasure)

private theorem synthesis_contDiff {ι : Type*} [Fintype ι]
    (k : ι → Point) (p : ι → Point × Point) :
    ContDiff ℝ 1 (woltjerSynthesis k p) := by
  refine contDiff_pi.2 fun i => ?_
  unfold woltjerSynthesis
  apply ContDiff.sum
  intro j _
  have hPhase : ContDiff ℝ 1 (fun x : Point => k j ⬝ᵥ x) := by
    unfold dotProduct
    apply ContDiff.sum
    intro l _
    exact contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l).contDiff
  fun_prop

private theorem continuous_memLp_cell {F : Point → Point} (hF : Continuous F) :
    MemLp (fun x => asVector (F x)) 2 cellMeasure := by
  have h : Continuous (fun x => asVector (F x)) :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp hF
  have hCell : IsCompact (Icc (0 : Point) 1) := isCompact_Icc
  let : IsFiniteMeasure cellMeasure := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hCell.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hCell.exists_bound_of_continuousOn h.continuousOn
  exact MemLp.of_bound h.aestronglyMeasurable M
    (ae_restrict_of_forall_mem measurableSet_Icc hM)

private theorem l2_inner_eq_pairing
    {F G : Point → Point}
    (hF : MemLp (fun x => asVector (F x)) 2 cellMeasure)
    (hG : MemLp (fun x => asVector (G x)) 2 cellMeasure) :
    inner ℝ (hF.toLp _) (hG.toLp _) = torusIntegral (fun x => F x ⬝ᵥ G x) := by
  rw [MeasureTheory.L2.inner_def, torusIntegral]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
  rw [hx, hy, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct_comm]

private theorem partial_coordinates_eq (F : Point → Point)
    (hF : ContDiff ℝ 1 F) (x : Point) (j i : Fin 3) :
    torusPartial j (fun y => F y i) x = woltjerPartial F x j i := by
  let e : Point := Pi.single j 1
  have hLine : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hScalar (s : ℝ) : s • e = Pi.single j s := by
    ext l
    simp only [e, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split <;> simp_all
  have hLine' : HasDerivAt (fun s : ℝ => x + Pi.single j s) e 0 := by
    simpa only [hScalar] using hLine
  have hOuter := ((contDiff_pi.1 hF i).differentiable one_ne_zero x).hasFDerivAt
  exact (hOuter.comp_hasDerivAt_of_eq (0 : ℝ) hLine' (by simp)).deriv.symm

private theorem pairings_tendsto {A B : Point → Point} {Aₙ Bₙ : ℕ → Point → Point}
    {hA : MemLp (fun x => asVector (A x)) 2 cellMeasure}
    {hB : MemLp (fun x => asVector (B x)) 2 cellMeasure}
    {hAₙ : ∀ n, MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure}
    {hBₙ : ∀ n, MemLp (fun x => asVector (Bₙ n x)) 2 cellMeasure}
    (hLimitA : Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)))
    (hLimitB : Tendsto (fun n => (hBₙ n).toLp _) atTop (𝓝 (hB.toLp _))) :
    Tendsto (fun n => torusIntegral (fun x => Aₙ n x ⬝ᵥ Bₙ n x))
      atTop (𝓝 (torusIntegral (fun x => A x ⬝ᵥ B x))) := by
  simpa only [l2_inner_eq_pairing] using (hLimitA.inner (𝕜 := ℝ) hLimitB)

private noncomputable def cellSeries (s : Finset Frequency) (p : Frequency → Point × Point) :
    Point → Point :=
  woltjerSynthesis (fun m : {m // m ∈ s} => woltjerWaveVector m.1) (fun m => p m.1)

private theorem cellSeries_apply (s : Finset Frequency) (p : Frequency → Point × Point)
    (x : Point) (i : Fin 3) :
    cellSeries s p x i = ∑ m ∈ s,
      ((p m).1 i * Real.cos (woltjerWaveVector m ⬝ᵥ x) +
        (p m).2 i * Real.sin (woltjerWaveVector m ⬝ᵥ x)) := by
  rw [cellSeries, woltjerSynthesis, Finset.univ_eq_attach]
  exact Finset.sum_attach s (fun m =>
    (p m).1 i * Real.cos (woltjerWaveVector m ⬝ᵥ x) +
      (p m).2 i * Real.sin (woltjerWaveVector m ⬝ᵥ x))

private theorem cellSeries_memLp (s : Finset Frequency) (p : Frequency → Point × Point) :
    MemLp (fun x => asVector (cellSeries s p x)) 2 cellMeasure :=
  continuous_memLp_cell (synthesis_contDiff _ _).continuous

private noncomputable def cellSeriesL2 (s : Finset Frequency) (p : Frequency → Point × Point) :
    CellL2 :=
  (cellSeries_memLp s p).toLp _

private theorem cellSeriesL2_sdiff {s t : Finset Frequency} (hst : s ⊆ t)
    (p : Frequency → Point × Point) :
    cellSeriesL2 t p - cellSeriesL2 s p = cellSeriesL2 (t \ s) p := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (cellSeriesL2 t p) (cellSeriesL2 s p),
    (cellSeries_memLp t p).coeFn_toLp, (cellSeries_memLp s p).coeFn_toLp,
    (cellSeries_memLp (t \ s) p).coeFn_toLp] with x hSub ht hs hd
  rw [hSub]
  change (cellSeriesL2 t p) x - (cellSeriesL2 s p) x = (cellSeriesL2 (t \ s) p) x
  rw [show (cellSeriesL2 t p) x = _ from ht,
    show (cellSeriesL2 s p) x = _ from hs, show (cellSeriesL2 (t \ s) p) x = _ from hd]
  apply WithLp.ofLp_injective 2
  funext i
  change cellSeries t p x i - cellSeries s p x i = cellSeries (t \ s) p x i
  simp_rw [cellSeries_apply]
  rw [← Finset.sum_sdiff hst]
  abel

private theorem cellSeriesL2_norm_sq (s : Finset Frequency) (p : Frequency → Point × Point)
    (hOpp : ∀ m l, m ∈ s → l ∈ s → m ≠ -l) :
    ‖cellSeriesL2 s p‖ ^ 2 = (∑ m ∈ s, woltjerModeInner (p m) (p m)) / 2 := by
  rw [← real_inner_self_eq_norm_sq, cellSeriesL2, l2_inner_eq_pairing]
  have h := woltjer_torus_polynomial_parseval (fun m : {m // m ∈ s} => m.1)
    Subtype.val_injective (fun m l => hOpp m.1 l.1 m.2 l.2)
    (fun m => p m.1) (fun m => p m.1)
  dsimp only at h
  rw [Finset.univ_eq_attach, Finset.sum_attach s (fun m => woltjerModeInner (p m) (p m))] at h
  exact h

private theorem waveVector_nonzero_of_frequency (m : Frequency) (hm : m ≠ 0) :
    (2 * Real.pi) ^ 2 ≤ woltjerWaveVector m ⬝ᵥ woltjerWaveVector m := by
  have hπ : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! hall
    exact hm (funext hall)
  have hInt : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hSingle : (2 * Real.pi) ≤ |woltjerWaveVector m i| := by
    rw [woltjerWaveVector, abs_mul, abs_of_pos hπ]
    exact le_mul_of_one_le_left hπ.le hInt
  calc
    _ ≤ |woltjerWaveVector m i| ^ 2 := pow_le_pow_left₀ hπ.le hSingle _
    _ = woltjerWaveVector m i * woltjerWaveVector m i := by rw [sq_abs, pow_two]
    _ ≤ _ := Finset.single_le_sum (f := fun j => woltjerWaveVector m j * woltjerWaveVector m j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

private theorem modePotential_sq_le (m : Frequency) (hm : m ≠ 0) (p : Point × Point)
    (hCos : woltjerWaveVector m ⬝ᵥ p.1 = 0) (hSin : woltjerWaveVector m ⬝ᵥ p.2 = 0) :
    woltjerModeInner (woltjerModePotential (woltjerWaveVector m) p)
      (woltjerModePotential (woltjerWaveVector m) p) ≤ woltjerModeInner p p := by
  have hBound := waveVector_nonzero_of_frequency m hm
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hOne : 1 ≤ woltjerWaveVector m ⬝ᵥ woltjerWaveVector m := by
    simpa only [one_pow] using (pow_le_pow_left₀ zero_le_one hπ 2).trans hBound
  have hNonzero : woltjerWaveVector m ⬝ᵥ woltjerWaveVector m ≠ 0 := by linarith
  rw [woltjer_mode_potential_sq_eq _ _ hNonzero hCos hSin]
  apply div_le_self _ hOne
  unfold woltjerModeInner dotProduct
  exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

set_option maxHeartbeats 800000 in
/-- The physical Leray–Hopf Galerkin fields and their explicit modal
potentials converge strongly, and the potential limit is a weak Coulomb
inverse satisfying the sharp helicity inequality. -/
theorem woltjer_torus_galerkin_coulomb_limit (u : L2VF)
    (hDiv : DivFreeL2 u)
    (hMean : ∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0) :
    let B : Point → Point := fun x i => u (quotientMap x) i
    ∃ (hMeasure : MeasurePreserving quotientMap cellMeasure haarTorus3)
      (s : ℕ → Finset Frequency) (p : Frequency → Point × Point) (A : Point → Point),
      Monotone s ∧
      (∀ n m l, m ∈ s n → l ∈ s n → m ≠ -l) ∧
      (∀ m, woltjerWaveVector m ⬝ᵥ (p m).1 = 0 ∧
        woltjerWaveVector m ⬝ᵥ (p m).2 = 0) ∧
      let Aₙ := fun n => woltjerSynthesis
        (fun m : {m // m ∈ s n} => woltjerWaveVector m.1)
        (fun m => woltjerModePotential (woltjerWaveVector m.1) (p m.1))
      let Bₙ := fun n => woltjerSynthesis
        (fun m : {m // m ∈ s n} => woltjerWaveVector m.1) (fun m => p m.1)
      ∃ (hA : MemLp (fun x => asVector (A x)) 2 cellMeasure)
        (hAₙ : ∀ n, MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure)
        (hBₙ : ∀ n, MemLp (fun x => asVector (Bₙ n x)) 2 cellMeasure),
        (∀ n, (hBₙ n).toLp _ =
          Lp.compMeasurePreserving quotientMap hMeasure (velocityProjection_n n u)) ∧
        Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)) ∧
        (∀ C : Point → Point, ContDiff ℝ 1 C → TorusPeriodic C →
          torusIntegral (fun x => B x ⬝ᵥ C x) =
            torusIntegral (fun x => A x ⬝ᵥ torusCurl C x)) ∧
        (∀ φ : Point → ℝ, ContDiff ℝ 1 φ → TorusPeriodic φ →
          torusIntegral (fun x => A x ⬝ᵥ torusGrad φ x) = 0) ∧
        (2 * Real.pi) * |torusIntegral (fun x => A x ⬝ᵥ B x)| ≤
          torusIntegral (fun x => B x ⬝ᵥ B x) := by
  obtain ⟨hMeasure, s, p, hNested, _, hOpp, _, _, hTrans, hBₙ, hProj, hOps, hLimitB₀⟩ :=
    woltjer_torus_galerkin_real_expansion u hDiv hMean
  let B : Point → Point := fun x i => u (quotientMap x) i
  let a := fun m => woltjerModePotential (woltjerWaveVector m) (p m)
  let Aₙ := fun n => cellSeries (s n) a
  let Bₙ := fun n => cellSeries (s n) p
  let v : CellL2 := Lp.compMeasurePreserving quotientMap hMeasure u
  have hRep : v =ᵐ[cellMeasure] fun x => asVector (B x) :=
    Lp.coeFn_compMeasurePreserving u hMeasure
  have hB : MemLp (fun x => asVector (B x)) 2 cellMeasure :=
    (memLp_congr_ae hRep).mp (Lp.memLp v)
  have hv : hB.toLp _ = v := Lp.ext (hB.coeFn_toLp.trans hRep.symm)
  have hLimitB : Tendsto (fun n => (hBₙ n).toLp _) atTop (𝓝 (hB.toLp _)) := by
    rw [hv]
    exact hLimitB₀
  have hAₙ (n : ℕ) : MemLp (fun x => asVector (Aₙ n x)) 2 cellMeasure :=
    cellSeries_memLp (s n) a
  let V : ℕ → CellL2 := fun n => (hAₙ n).toLp _
  let U : ℕ → CellL2 := fun n => (hBₙ n).toLp _
  have hNZ (n : ℕ) (m : Frequency) (hm : m ∈ s n) : m ≠ 0 :=
    fun h => hOpp n m m hm hm (by simp [h])
  have hTail (l n : ℕ) (hln : l ≤ n) : dist (V n) (V l) ≤ dist (U n) (U l) := by
    classical
    rw [dist_eq_norm, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖cellSeriesL2 (s n) a - cellSeriesL2 (s l) a‖ ^ 2 ≤
      ‖cellSeriesL2 (s n) p - cellSeriesL2 (s l) p‖ ^ 2
    rw [cellSeriesL2_sdiff (hNested hln), cellSeriesL2_sdiff (hNested hln)]
    have hSpec (m k : Frequency) (hm : m ∈ s n \ s l) (hk : k ∈ s n \ s l) : m ≠ -k :=
      hOpp n m k (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp hk).1
    rw [cellSeriesL2_norm_sq _ _ hSpec, cellSeriesL2_norm_sq _ _ hSpec]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro m hm
    exact modePotential_sq_le m (hNZ n m (Finset.mem_sdiff.mp hm).1) (p m)
      (hTrans m).1 (hTrans m).2
  have hDist (n l : ℕ) : dist (V n) (V l) ≤ dist (U n) (U l) := by
    rcases le_total l n with h | h
    · exact hTail l n h
    · rw [dist_comm (V n), dist_comm (U n)]
      exact hTail n l h
  have hCauchyU : CauchySeq U := hLimitB.cauchySeq
  have hCauchyV : CauchySeq V := by
    rw [Metric.cauchySeq_iff] at hCauchyU ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hCauchyU ε hε
    exact ⟨N, fun n hn l hl => (hDist n l).trans_lt (hN n hn l hl)⟩
  obtain ⟨Au, hVlim⟩ := cauchySeq_tendsto_of_complete hCauchyV
  let A : Point → Point := fun x => WithLp.ofLp (Au x)
  have hA : MemLp (fun x => asVector (A x)) 2 cellMeasure := Lp.memLp Au
  have hAu : hA.toLp _ = Au := Lp.toLp_coeFn Au hA
  have hLimitA : Tendsto (fun n => (hAₙ n).toLp _) atTop (𝓝 (hA.toLp _)) := by
    rw [hAu]
    exact hVlim
  have hSmooth (n : ℕ) : ContDiff ℝ 1 (Aₙ n) := synthesis_contDiff _ _
  have hPer (n : ℕ) : TorusPeriodic (Aₙ n) := by
    have hNN (m : {m // m ∈ s n}) :
        woltjerWaveVector m.1 ⬝ᵥ woltjerWaveVector m.1 ≠ 0 := by
      have hm := waveVector_nonzero_of_frequency m.1 (hNZ n m.1 m.2)
      exact (lt_of_lt_of_le (by positivity) hm).ne'
    have hPot := woltjer_torus_polynomial_potential
      (fun m : {m // m ∈ s n} => m.1) (fun m => p m.1)
      hNN (fun m => (hTrans m.1).1) (fun m => (hTrans m.1).2)
    exact fun i x => hPot.1 x i
  have hCurl (n : ℕ) (x : Point) : torusCurl (Aₙ n) x = Bₙ n x := by
    rw [show torusCurl (Aₙ n) x = woltjerCurl (Aₙ n) x by
      simp only [torusCurl, woltjerCurl, partial_coordinates_eq _ (hSmooth n) x]]
    exact ((hOps n).1 x).1
  have hDivCut (n : ℕ) (x : Point) : torusDiv (Aₙ n) x = 0 := by
    rw [show torusDiv (Aₙ n) x = woltjerDivergence (Aₙ n) x by
      simp only [torusDiv, woltjerDivergence, partial_coordinates_eq _ (hSmooth n) x]]
    exact ((hOps n).1 x).2
  refine ⟨hMeasure, s, p, A, hNested, hOpp, hTrans, hA, hAₙ, hBₙ, hProj, hLimitA, ?_, ?_, ?_⟩
  · intro C hC hCPer
    have hCmem := continuous_memLp_cell hC.continuous
    have hCurlCmem := continuous_memLp_cell (continuous_torusCurl hC)
    have hLeft := pairings_tendsto hLimitB
      (tendsto_const_nhds (x := hCmem.toLp _) (f := atTop))
    have hRight := pairings_tendsto hLimitA
      (tendsto_const_nhds (x := hCurlCmem.toLp _) (f := atTop))
    have hFinite (n : ℕ) : torusIntegral (fun x => Bₙ n x ⬝ᵥ C x) =
        torusIntegral (fun x => Aₙ n x ⬝ᵥ torusCurl C x) := by
      simpa only [hCurl] using torusIntegral_curl_dot_eq _ _ (hSmooth n) hC (hPer n) hCPer
    have hSame : (fun n => torusIntegral (fun x => Bₙ n x ⬝ᵥ C x)) =
        fun n => torusIntegral (fun x => Aₙ n x ⬝ᵥ torusCurl C x) := funext hFinite
    change Tendsto (fun n => torusIntegral (fun x => Bₙ n x ⬝ᵥ C x))
      atTop (𝓝 (torusIntegral (fun x => B x ⬝ᵥ C x))) at hLeft
    rw [hSame] at hLeft
    exact tendsto_nhds_unique hLeft hRight
  · intro φ hφ hφPer
    have hGrad : Continuous (torusGrad φ) :=
      continuous_pi fun i => continuous_torusPartial i hφ
    have hGradMem := continuous_memLp_cell hGrad
    have hPair := pairings_tendsto hLimitA
      (tendsto_const_nhds (x := hGradMem.toLp _) (f := atTop))
    have hFinite (n : ℕ) : torusIntegral (fun x => Aₙ n x ⬝ᵥ torusGrad φ x) = 0 := by
      have h := torusIntegral_grad_dot_eq φ (Aₙ n) hφ (hSmooth n) hφPer (hPer n)
      simpa only [dotProduct_comm (torusGrad φ _) (Aₙ n _), hDivCut, mul_zero,
        torusIntegral, integral_zero, neg_zero] using h
    have hZero : (fun n => torusIntegral (fun x => Aₙ n x ⬝ᵥ torusGrad φ x)) =
        fun _ : ℕ => (0 : ℝ) := funext hFinite
    rw [hZero] at hPair
    exact tendsto_nhds_unique hPair tendsto_const_nhds
  · exact woltjer_torus_l2_limit_helicity_bound
      (ι := fun n => {m // m ∈ s n}) (fun n m => m.1)
      (fun _ => Subtype.val_injective) (fun n m l => hOpp n m.1 l.1 m.2 l.2)
      (fun n m => p m.1) (fun n m => (hTrans m.1).1) (fun n m => (hTrans m.1).2)
      A B Aₙ Bₙ (fun _ => rfl) (fun _ => rfl) hA hB hAₙ hBₙ hLimitA hLimitB

end Coelestis.Plasma
