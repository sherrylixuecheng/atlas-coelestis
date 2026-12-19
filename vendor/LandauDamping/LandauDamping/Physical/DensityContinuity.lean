import LandauDamping.Physical.CompetitorFibre
import LandauDamping.Physical.ClassVelocityBounds
import LandauDamping.Physical.ClassL1Bounds
import LandauDamping.Book.Independent.PhysicalClassBridge
import LandauDamping.Book.Independent.PhysicalClassSub

/-! # Uniform control and continuity of the physical density -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis
open scoped ContDiff ENNReal Topology

noncomputable section
variable {d : ℕ}

/-- The velocity L1 mass at every spatial point is bounded uniformly by the physical class norm. -/
theorem exists_uniform_fibreL1_bound (K L : ℕ) (N : ℕ) (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K)
    (hL : d < 2 * L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ,
      (∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v) →
        MemPhysHkEll K L u → ∀ x : X d,
          (∫ v, ‖u x v‖) ≤ C * physHkEllNorm K L u := by
  classical
  have hzerodeg : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
  obtain ⟨C1, hC10, hC1⟩ := exists_bound_integral_physMoment (d := d) (K := K) (L := L)
    (β := (0 : Fin d → ℕ)) (by rw [hzerodeg]; exact Nat.zero_le L)
    (by rw [hzerodeg]; simpa using hL)
  choose Cj hCj0 hCj using fun j : Fin d =>
    exists_bound_integral_iteratedPositionDeriv_physMoment (d := d) K L (2 * N) (by omega)
      (0 : Fin d → ℕ) (by rw [hzerodeg]; exact Nat.zero_le L)
      (by rw [hzerodeg]; simpa using hL) j
  refine ⟨positionSupConst d N * (C1 + ∑ j : Fin d, Cj j), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ positionSupConst d N :=
      positionSupConst_nonneg d N
    have h2 : (0 : ℝ) ≤ C1 + ∑ j : Fin d, Cj j := by
      have : (0 : ℝ) ≤ ∑ j : Fin d, Cj j := Finset.sum_nonneg fun j _ => hCj0 j
      linarith
    exact mul_nonneg h1 h2
  intro u hper hu x
  -- the zeroth moment IS the function
  have hmon : ∀ v : EuclideanSpace ℝ (Fin d),
      CylinderFourier.velMonomial (0 : Fin d → ℕ) v = 1 := by
    intro v
    rw [CylinderFourier.velMonomial]
    exact Finset.prod_eq_one fun i _ => by simp
  have hzerofun : (fun (y : X d) (w : EuclideanSpace ℝ (Fin d)) =>
      CylinderFourier.velMonomial (0 : Fin d → ℕ) w * u y w) = u := by
    funext y w
    rw [hmon w, one_mul]
  -- the fibrewise smoothness and the two integrabilities
  have hfib : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞) fun x : X d => u x v := by
    intro v
    have hjoint : ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := by
      refine hu.contDiff.of_le ?_
      exact_mod_cast hNK
    exact hjoint.comp (contDiff_id.prodMk contDiff_const)
  have hu0 : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
      (physProdMeasure d) := by
    have h := integrable_physMoment_of_memPhysHkEll (β := (0 : Fin d → ℕ))
      (by rw [hzerodeg]; exact Nat.zero_le L) (by rw [hzerodeg]; simpa using hL) hu
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    rw [physMoment_apply, hmon p.2, one_mul]
  have hd : ∀ j : Fin d, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j (2 * N) u p.1 p.2) (physProdMeasure d) := by
    intro j
    have h := integrable_iteratedPositionDeriv_physMoment (m := 2 * N) hu (by omega)
      (β := (0 : Fin d → ℕ)) (by rw [hzerodeg]; exact Nat.zero_le L)
      (by rw [hzerodeg]; simpa using hL) j
    rwa [hzerofun] at h
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun v => positionSupConst d N *
    ((∫ y, ‖u y v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)) +
      ∑ j : Fin d, ∫ y, ‖iteratedPositionDeriv j (2 * N) u y v‖
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
  have hintU := hu0.integral_norm_prod_right
  have hintD := fun j : Fin d => (hd j).integral_norm_prod_right
  have hG : Integrable G volume :=
    (hintU.add (integrable_finsetSum _ fun j _ => hintD j)).const_mul _
  have hpoint : ∀ v, ‖u x v‖ ≤ G v := fun v =>
    norm_le_positionSupConst_mul_fibre N hN1 hNd hfib hper x v
  have hint := integrable_fibre_of_memPhysHkEll N hN1 hNd hNK hL hper hu x
  have hbase := integral_mono hint.norm hG hpoint
  have hGval : (∫ v, G v) = positionSupConst d N *
      ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d)) +
        ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
          ∂(physProdMeasure d)) := by
    dsimp only [G]
    rw [integral_const_mul, integral_add hintU (integrable_finsetSum _ fun j _ => hintD j),
      integral_finsetSum _ (fun j _ => hintD j)]
    congr 1
    congr 1
    · exact (integral_prod_symm _ hu0.norm).symm
    · apply Finset.sum_congr rfl
      intro j _
      exact (integral_prod_symm _ (hd j).norm).symm
  rw [hGval] at hbase
  have hb1 : (∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d)) ≤ C1 * physHkEllNorm K L u := by
    have h := hC1 u hu
    refine le_trans (le_of_eq ?_) h
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [physMoment_apply, hmon p.2, one_mul]
  have hb2 : ∀ j : Fin d,
      (∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖ ∂(physProdMeasure d))
        ≤ Cj j * physHkEllNorm K L u := by
    intro j
    have h := hCj j u hu
    rwa [hzerofun] at h
  have hsumb : (∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
        ∂(physProdMeasure d))
      ≤ (∑ j : Fin d, Cj j) * physHkEllNorm K L u := by
    calc (∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖ ∂(physProdMeasure d))
        ≤ ∑ j : Fin d, Cj j * physHkEllNorm K L u := Finset.sum_le_sum fun j _ => hb2 j
      _ = (∑ j : Fin d, Cj j) * physHkEllNorm K L u := by rw [← Finset.sum_mul]
  refine hbase.trans ?_
  have hconst : (0 : ℝ) ≤ positionSupConst d N :=
    positionSupConst_nonneg d N
  calc positionSupConst d N
        * ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
          + ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
              ∂(physProdMeasure d))
      ≤ positionSupConst d N
          * (C1 * physHkEllNorm K L u + (∑ j : Fin d, Cj j) * physHkEllNorm K L u) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hb1 hsumb) hconst
    _ = positionSupConst d N * (C1 + ∑ j : Fin d, Cj j)
          * physHkEllNorm K L u := by ring

/-- Density differences are controlled uniformly in position by the physical class distance. -/
theorem exists_density_distance_bound (K L N : ℕ) (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u w : X d → EuclideanSpace ℝ (Fin d) → ℂ,
      (∀ v, PeriodicX2pi (fun x => u x v)) →
      (∀ v, PeriodicX2pi (fun x => w x v)) →
      IndepMV.MemPhysicalHkEll K L u → IndepMV.MemPhysicalHkEll K L w →
      ∀ x, ‖(∫ v, u x v) - ∫ v, w x v‖ ≤
        C * IndepMV.physicalHkEllDistance K L u w := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_fibreL1_bound K L N hN1 hNd hNK hL
  refine ⟨C, hC, ?_⟩
  intro u w hpu hpw hu hw x
  have hu' := (IndepMV.memPhysicalHkEll_iff K L u).mp hu
  have hw' := (IndepMV.memPhysicalHkEll_iff K L w).mp hw
  have hsub := (IndepMV.memPhysicalHkEll_iff K L _).mp (hu.sub hw)
  have hper : ∀ v, PeriodicX2pi (fun x => u x v - w x v) :=
    fun v n y => congrArg₂ (fun a b : ℂ => a - b) (hpu v n y) (hpw v n y)
  have hiu := integrable_fibre_of_memPhysHkEll N hN1 hNd hNK hL hpu hu' x
  have hiw := integrable_fibre_of_memPhysHkEll N hN1 hNd hNK hL hpw hw' x
  rw [← integral_sub hiu hiw]
  calc
    ‖∫ v, u x v - w x v‖ ≤ ∫ v, ‖u x v - w x v‖ := norm_integral_le_integral_norm _
    _ ≤ C * physHkEllNorm K L (fun y v => u y v - w y v) :=
      hbound _ hper hsub x
    _ = C * IndepMV.physicalHkEllDistance K L u w := by
      rw [← IndepMV.physicalHkEllNorm_eq_physHkEllNorm,
        IndepMV.physicalHkEllNorm_sub_eq_distance hu hw]

/-- Every physical class member has a continuous literal velocity density. -/
theorem continuous_density_of_memPhysHkEll {K L : ℕ} (N : ℕ) (hN1 : 1 ≤ N)
    (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v, PeriodicX2pi (fun x => u x v)) (hu : MemPhysHkEll K L u) :
    Continuous (fun x => ∫ v, u x v) := by
  simpa [velocityAnalysis_def] using
    continuous_velocityAnalysis_position_of_memPhysHkEll N hN1 hNd hNK hL hper hu 0

/-- Strong continuity of the physical class implies joint continuity of the literal density. -/
theorem continuousOn_density_of_continuousPhysicalHkEllOn {K L : ℕ} (N : ℕ)
    (hN1 : 1 ≤ N) (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L)
    {I : Set ℝ} {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ t ∈ I, ∀ v, PeriodicX2pi (fun x => F t x v))
    (hF : IndepMV.ContinuousPhysicalHkEllOn K L F I) :
    ContinuousOn (fun p : ℝ × X d => ∫ v, F p.1 p.2 v) (I ×ˢ Set.univ) := by
  obtain ⟨C, _, hC⟩ := exists_density_distance_bound K L N hN1 hNd hNK hL
  rintro ⟨t, x⟩ ht
  have hfst : Filter.Tendsto (fun p : ℝ × X d => p.1)
      (nhdsWithin (t, x) (I ×ˢ Set.univ)) (nhdsWithin t I) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun p hp => hp.1)
  have hsnd : Filter.Tendsto (fun p : ℝ × X d => p.2)
      (nhdsWithin (t, x) (I ×ˢ Set.univ)) (nhds x) :=
    continuous_snd.continuousWithinAt
  have hspace := continuous_density_of_memPhysHkEll N hN1 hNd hNK hL (hper t ht.1)
    ((IndepMV.memPhysicalHkEll_iff K L _).mp (hF.1 t ht.1))
  have htime := ((hF.2 t ht.1).comp hfst).const_mul C
  have hspace0 := ((hspace.continuousAt.tendsto.comp hsnd).sub_const (∫ v, F t x v)).norm
  have hlimit : Filter.Tendsto (fun p : ℝ × X d =>
      C * IndepMV.physicalHkEllDistance K L (F p.1) (F t) +
        ‖(∫ v, F t p.2 v) - ∫ v, F t x v‖)
      (nhdsWithin (t, x) (I ×ˢ Set.univ)) (nhds 0) := by
    simpa using htime.add hspace0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlimit
  filter_upwards [hfst.eventually self_mem_nhdsWithin] with p hp
  calc
    ‖(∫ v, F p.1 p.2 v) - ∫ v, F t x v‖
        ≤ ‖(∫ v, F p.1 p.2 v) - ∫ v, F t p.2 v‖ +
          ‖(∫ v, F t p.2 v) - ∫ v, F t x v‖ := by
            calc
              _ = ‖((∫ v, F p.1 p.2 v) - ∫ v, F t p.2 v) +
                  ((∫ v, F t p.2 v) - ∫ v, F t x v)‖ := by rw [sub_add_sub_cancel]
              _ ≤ _ := norm_add_le _ _
    _ ≤ C * IndepMV.physicalHkEllDistance K L (F p.1) (F t) +
          ‖(∫ v, F t p.2 v) - ∫ v, F t x v‖ :=
      add_le_add (hC _ _ (hper p.1 hp) (hper t ht.1)
        (hF.1 p.1 hp) (hF.1 t ht.1) p.2) le_rfl

end
end LandauDamping.Limit
