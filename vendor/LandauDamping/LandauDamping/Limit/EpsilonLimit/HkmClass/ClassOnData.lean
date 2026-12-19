import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOn

/-!
# Horizon-indexed uniqueness data descent

The original order-monotonicity proofs restricted to their actual time and moment domain.
No regularity or moment budget is added. Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}

/-- Fibre measurability uses only a retained moment on the closed horizon. -/
theorem UnregProfileSolutionOn.measFibre {P : LDParameters d} {W : LatticeVec d → ℂ}
    {T : ℝ} (U : UnregProfileSolutionOn P W T) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (α : Fin d → ℕ)
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) (k : LatticeVec d) :
    AEStronglyMeasurable (U.a t α k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aestronglyMeasurable_slice_of_coeffMeasure (U.hmeas t ht α hα) k

namespace UnregClassOn
variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
  {U : UnregProfileSolutionOn P W T}

/-- Restrict horizon-class data to a smaller closed interval.  All spatial and datum fields are
unchanged; every time-dependent field is read through `Icc 0 T' ⊆ Icc 0 T`. -/
def restrictHorizon (CU : UnregClassOn P W q0 T M C_W gamma N U)
    {T' : ℝ} (hT' : 0 ≤ T') (hTT' : T' ≤ T) :
    UnregClassOn P W q0 T' M C_W gamma N (U.restrictHorizon hT' hTT') where
  hq := CU.hq
  hq0 := CU.hq0
  hN := CU.hN
  hCW := CU.hCW
  hgam := CU.hgam
  hW := CU.hW
  hWconj := CU.hWconj
  hbconj := fun t ht => CU.hbconj t ⟨ht.1, ht.2.trans hTT'⟩
  hareg := fun t ht => CU.hareg t ⟨ht.1, ht.2.trans hTT'⟩
  hS3 := fun t ht => CU.hS3 t ⟨ht.1, ht.2.trans hTT'⟩
  hS3mid := fun t ht => CU.hS3mid t ⟨ht.1, ht.2.trans hTT'⟩
  hL2 := fun t ht => CU.hL2 t ⟨ht.1, ht.2.trans hTT'⟩
  hfin := fun t ht => CU.hfin t ⟨ht.1, ht.2.trans hTT'⟩
  hbound := fun t ht => CU.hbound t ⟨ht.1, ht.2.trans hTT'⟩
  hf0meas := CU.hf0meas
  hf0fin := CU.hf0fin
  hf0bound := CU.hf0bound
  hf0areg := CU.hf0areg
  hf0L2 := CU.hf0L2
  htime := fun alpha halpha k eta =>
    (CU.htime alpha halpha k eta).mono (Set.Icc_subset_Icc_right hTT')

/-- **The class's `L²` datum at any Sobolev order at or below the enlarged data order.**

`sobolevGevreyWeight` increases with its Sobolev order (`sobolevGevreyWeight_mono_sigma`), so the
high-order integrand dominates the low-order one pointwise and `Integrable.mono'` applies. This is
why the class carries `hL2` at the *top* of the range it needs and not at the bottom. -/
theorem hL2_of_le (CU : UnregClassOn P W q0 T M C_W gamma N U) {r : ℝ}
    (hr : r ≤ pmidOf (uniqSigma q0 d) d) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2) := by
  intro α hα
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight r 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (((measurable_sobolevGevreyWeight r 0 0 k).aestronglyMeasurable.mul
      (U.measFibre t ht α hα k).norm).pow 2)
  refine Integrable.mono' (CU.hL2 t ht k α hα) hmeas ?_
  filter_upwards with ξ
  have h0 : (0 : ℝ) ≤ sobolevGevreyWeight r 0 0 k ξ := (sobolevGevreyWeight_pos r 0 0 k ξ).le
  have hn : (0 : ℝ) ≤ ‖U.a t α k ξ‖ := norm_nonneg _
  have hL : (0 : ℝ) ≤ sobolevGevreyWeight r 0 0 k ξ * ‖U.a t α k ξ‖ := mul_nonneg h0 hn
  have hw : sobolevGevreyWeight r 0 0 k ξ
      ≤ sobolevGevreyWeight (pmidOf (uniqSigma q0 d) d) 0 0 k ξ :=
    sobolevGevreyWeight_mono_sigma hr 0 0 k ξ
  have hstep : sobolevGevreyWeight r 0 0 k ξ * ‖U.a t α k ξ‖
      ≤ sobolevGevreyWeight (pmidOf (uniqSigma q0 d) d) 0 0 k ξ * ‖U.a t α k ξ‖ :=
    mul_le_mul_of_nonneg_right hw hn
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hL]
  nlinarith [hL, hstep]

/-- **The class's finiteness datum at any Sobolev order at or below the enlarged data order.** -/
theorem hfin_of_le (CU : UnregClassOn P W q0 T M C_W gamma N U) {r : ℝ}
    (hr : r ≤ pmidOf (uniqSigma q0 d) d) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight r) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  fun α hα => weightedCoeffSq_ne_top_of_exponent_le hr _ (CU.hfin t ht α hα)

/-- **The class's size datum at any Sobolev order at or below the enlarged data order.** -/
theorem hbound_of_le (CU : UnregClassOn P W q0 T M C_W gamma N U) {r : ℝ}
    (hr : r ≤ pmidOf (uniqSigma q0 d) d) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P r (fun α => mixedCoeffUncurry (U.a t α)) ≤ M := by
  intro t ht
  exact le_trans (xlowNorm_mono_exponent P hr _ (CU.hfin t ht)) (CU.hbound t ht)

/-- `p_mid ≤ pmidOf σ_𝒰 d`, the descent step every `_mid` projection below runs on. -/
theorem pmid_le (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    pmidOf q0 d ≤ pmidOf (uniqSigma q0 d) d :=
  pmidOf_le_pmidOf_uniqSigma CU.hq0.pos.le d

/-- Fibrewise weighted `L²` integrability of every moment at the intermediate weight `p_mid` — the
shape the landed commutator group reads, and what the class's `hL2` field said before the
enlargement. -/
theorem hL2mid (CU : UnregClassOn P W q0 T M C_W gamma N U) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2) :=
  CU.hL2_of_le CU.pmid_le t ht k

/-- Finiteness of the weighted coefficient square at the intermediate order `p_mid`. -/
theorem hfinMid (CU : UnregClassOn P W q0 T M C_W gamma N U) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (pmidOf q0 d)) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  CU.hfin_of_le CU.pmid_le t ht

/-- The `X_mid` size bound at the intermediate order `p_mid`. -/
theorem hboundMid (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xmidNorm P q0 (fun α => mixedCoeffUncurry (U.a t α)) ≤ M :=
  CU.hbound_of_le CU.pmid_le

/-- Finiteness of the weighted coefficient square one order above `q_0`. -/
theorem hfin1 (CU : UnregClassOn P W q0 T M C_W gamma N U) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  CU.hfin_of_le (le_trans (q0_add_one_le_pmidOf q0 d) CU.pmid_le) t ht

/-- The size bound one order above `q_0`. -/
theorem hbound1 (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (U.a t α)) ≤ M :=
  CU.hbound_of_le (le_trans (q0_add_one_le_pmidOf q0 d) CU.pmid_le)

/-- Finiteness for the equilibrium datum one order above `q_0`. -/
theorem hf0fin1 (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1)) (mixedCoeffUncurry (U.f0 α)) ≠ ⊤ :=
  fun α hα =>
    weightedCoeffSq_ne_top_of_exponent_le (q0_add_one_le_pmidOf q0 d) _ (CU.hf0fin α hα)

/-- The equilibrium datum's size one order above `q_0`. -/
theorem hf0bound1 (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    xlowNorm P (q0 + 1) (fun α => mixedCoeffUncurry (U.f0 α)) ≤ M :=
  le_trans (xlowNorm_mono_exponent P (q0_add_one_le_pmidOf q0 d) _ CU.hf0fin) CU.hf0bound

/-- **Fibrewise weighted `L²` integrability at the estimates' weight `q_0`.** -/
theorem hL2low (CU : UnregClassOn P W q0 T M C_W gamma N U) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q0 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2) :=
  CU.hL2_of_le (le_trans (q0_lt_pmidOf q0 d).le CU.pmid_le) t ht k

/-- Finiteness of the weighted coefficient square at the estimates' order `q_0`. -/
theorem hfin0 (CU : UnregClassOn P W q0 T M C_W gamma N U) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  CU.hfin_of_le (le_trans (q0_lt_pmidOf q0 d).le CU.pmid_le) t ht

/-- The size bound at the estimates' order `q_0`. -/
theorem hbound0 (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P q0 (fun α => mixedCoeffUncurry (U.a t α)) ≤ M :=
  CU.hbound_of_le (le_trans (q0_lt_pmidOf q0 d).le CU.pmid_le)

/-- **The class's three order-dependent fields, at the enlarged threshold `σ_𝒰` itself** — the
form `Limit.cancelLicense_of_envBound` reads through the pointwise envelope. -/
theorem hfinSigma (CU : UnregClassOn P W q0 T M C_W gamma N U) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (uniqSigma q0 d)) (mixedCoeffUncurry (U.a t α)) ≠ ⊤ :=
  CU.hfin_of_le (uniqSigma_le_pmidOf_uniqSigma q0 d) t ht

/-- The size bound at the enlarged threshold `σ_𝒰` itself. -/
theorem hboundSigma (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P (uniqSigma q0 d) (fun α => mixedCoeffUncurry (U.a t α)) ≤ M :=
  CU.hbound_of_le (uniqSigma_le_pmidOf_uniqSigma q0 d)

/-- Finiteness for the equilibrium datum at order `q_0`. -/
theorem hf0fin0 (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (U.f0 α)) ≠ ⊤ :=
  fun α hα => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (CU.hf0fin1 α hα)

/-- The equilibrium datum's size at order `q_0`. -/
theorem hf0bound0 (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry (U.f0 α)) ≤ M :=
  le_trans (xlowNorm_mono_exponent P (by linarith) _ CU.hf0fin1) CU.hf0bound1

/-- Fibrewise measurability of the equilibrium datum. -/
theorem hf0measFibre (CU : UnregClassOn P W q0 T M C_W gamma N U) (α : Fin d → ℕ)
    (k : LatticeVec d) :
    AEStronglyMeasurable (U.f0 α k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aestronglyMeasurable_slice_of_coeffMeasure (CU.hf0meas α) k

/-- `d/2 < q_0`, the one inequality the mixed-norm comparison needs. -/
theorem dim_half_lt (CU : UnregClassOn P W q0 T M C_W gamma N U) : (d : ℝ) / 2 < q0 := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have := CU.hq0.lt_of_dim
  linarith

/-- `0 ≤ M`: the class's own size bound at `t = 0` forces it, `xlowNorm` being a sum of norms.
Recorded because every domination step below multiplies by `M`. -/
theorem M_nonneg (CU : UnregClassOn P W q0 T M C_W gamma N U) (hT : 0 ≤ T) : 0 ≤ M :=
  le_trans (xmidNorm_nonneg P (uniqSigma q0 d) _) (CU.hbound 0 ⟨le_rfl, hT⟩)

variable {U' : UnregProfileSolutionOn P W T}

/-- Subtraction preserves the retained naming identities on the horizon. -/
theorem diff_isVelocityMomentFamilyOn (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) (U.a t - U'.a t) :=
  isVelocityMomentFamilyOn_sub_of_le (U.hvel t ht) (U'.hvel t ht)
    (CU.hareg t ht) (CU'.hareg t ht) (by omega)

/-- The difference family's fibre bundle, at the weight `q_0`. -/
theorem diff_S3RegX (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) :
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * (U.a t - U'.a t) 0 k (xToEuclidean ζ)) := by
  have hfun : (fun ζ : X d =>
        ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
          * (U.a t - U'.a t) 0 k (xToEuclidean ζ))
      = fun ζ : X d =>
          (((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
              * U.a t 0 k (xToEuclidean ζ))
            - (((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
              * U'.a t 0 k (xToEuclidean ζ)) := by
    funext ζ
    simp only [Pi.sub_apply]
    ring
  rw [hfun]
  exact S3RegX_sub (Nat.floor P.m) (CU.hS3 t ht k) (CU'.hS3 t ht k)

/-- The difference family's fibrewise weighted `L²` integrability, at the weight `q_0`. -/
theorem diff_integrable (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q0 0 0 k ξ * ‖(U.a t - U'.a t) α k ξ‖) ^ 2) := by
  intro α hα
  exact integrable_weight_norm_sq_sub (sobolevGevreyWeight q0 0 0)
    (fun k' => measurable_sobolevGevreyWeight q0 0 0 k') (U.a t α) (U'.a t α) k
    (U.measFibre t ht α hα k) (U'.measFibre t ht α hα k) (CU.hL2low t ht k α hα) (CU'.hL2low t ht k α hα)

/-- Product-measure measurability of the difference family. -/
theorem diff_meas (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (α : Fin d → ℕ) (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) (U U' : UnregProfileSolutionOn P W T) :
    AEStronglyMeasurable (mixedCoeffUncurry ((U.a t - U'.a t) α)) (coeffMeasure d d) := by
  have h : mixedCoeffUncurry ((U.a t - U'.a t) α)
      = mixedCoeffUncurry (U.a t α) - mixedCoeffUncurry (U'.a t α) := by
    funext p
    rfl
  rw [h]
  exact (U.hmeas t ht α hα).sub (U'.hmeas t ht α hα)

/-- Fibrewise measurability of the difference family. -/
theorem diff_measFibre (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (α : Fin d → ℕ) (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) (k : LatticeVec d)
    (U U' : UnregProfileSolutionOn P W T) :
    AEStronglyMeasurable ((U.a t - U'.a t) α k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  aestronglyMeasurable_slice_of_coeffMeasure (diff_meas t ht α hα U U') k

/-- Finiteness of the difference family's weighted coefficient square, at the class's order. -/
theorem diff_fin1 (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry ((U.a t - U'.a t) α)) ≠ ⊤ := by
  intro α hα
  exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight (q0 + 1))
    (U.hmeas t ht α hα) (U'.hmeas t ht α hα) (CU.hfin1 t ht α hα) (CU'.hfin1 t ht α hα)

/-- Finiteness of the difference family's weighted coefficient square, at the estimates' order. -/
theorem diff_fin0 (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry ((U.a t - U'.a t) α)) ≠ ⊤ :=
  fun α hα => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (diff_fin1 CU CU' t ht α hα)

end UnregClassOn

end

end Limit
end LandauDamping
