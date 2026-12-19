import LandauDamping.Physical.SourceGaussianCutoff
import LandauDamping.Limit.DatumBridge.SchwartzVelocity

/-!
# A Gaussian-cutoff source datum is in the all-order physical class

The source datum supplies uniform bounds for every joint derivative, while the Gaussian supplies
all velocity decay.  The finite Leibniz estimate therefore puts every joint derivative of every
velocity moment in `L²` on the physical product carrier.
-/

namespace LandauDamping

open CylinderFourier Geometry MeasureTheory MultiIndex
open scoped ContDiff ENNReal

noncomputable section

variable {d m : ℕ} {lam s tau : ℝ}
variable {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}

namespace IndepMV

attribute [local instance 101] secondCountableTopologyEither_of_left

/-- A velocity Schwartz profile, lifted to the physical product, has every derivative norm in
`L²`. -/
private theorem memLp_norm_iteratedFDeriv_comp_snd
    (G : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (j : ℕ) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ j (fun q : X d × EuclideanSpace ℝ (Fin d) => G q.2) p‖)
      2 (Limit.physProdMeasure d) := by
  have h := (Limit.memPhysSchwartz_velocityProfile G j 0).memLp
    (α := (0 : Fin d → ℕ)) (by simp [mem_multiIndexLeDeg]) (j := j) le_rfl
  have hfun : Limit.physMoment (0 : Fin d → ℕ)
      (fun (_ : X d) (v : EuclideanSpace ℝ (Fin d)) => G v) =
      fun p : X d × EuclideanSpace ℝ (Fin d) => G p.2 := by
    funext p
    simp [Limit.physMoment_apply, CylinderFourier.velMonomial]
  rw [hfun] at h
  exact h.norm

/-- Multiplying a jointly smooth function whose derivatives are uniformly bounded by a
velocity-only Schwartz function puts every derivative of the product in `L²`. -/
private theorem memLp_iteratedFDeriv_schwartz_mul_bounded
    (f : X d × EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖iteratedFDeriv ℝ r f p‖ ≤ C)
    (G : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (j : ℕ) :
    MemLp (fun p => iteratedFDeriv ℝ j (fun q => G q.2 * f q) p)
      2 (Limit.physProdMeasure d) := by
  let C : ℕ → ℝ := fun r => Classical.choose (hbound r)
  have hC0 : ∀ r, 0 ≤ C r := fun r => (Classical.choose_spec (hbound r)).1
  have hCf : ∀ r p, ‖iteratedFDeriv ℝ r f p‖ ≤ C r :=
    fun r => (Classical.choose_spec (hbound r)).2
  have hGsm : ContDiff ℝ ∞
      (fun p : X d × EuclideanSpace ℝ (Fin d) => G p.2) :=
    (G.smooth ⊤).comp contDiff_snd
  let B : ℕ → (X d × EuclideanSpace ℝ (Fin d) → ℝ) := fun i p =>
    ((j.choose i : ℝ) * C (j - i)) *
      ‖iteratedFDeriv ℝ i (fun q : X d × EuclideanSpace ℝ (Fin d) => G q.2) p‖
  have hBi : ∀ i ∈ Finset.range (j + 1), MemLp (B i) 2 (Limit.physProdMeasure d) := by
    intro i _
    exact (memLp_norm_iteratedFDeriv_comp_snd G i).const_mul
      ((j.choose i : ℝ) * C (j - i))
  have hB : MemLp (fun p => ∑ i ∈ Finset.range (j + 1), B i p)
      2 (Limit.physProdMeasure d) := memLp_finsetSum _ hBi
  have hprodsm : ContDiff ℝ ∞ (fun q => G q.2 * f q) := hGsm.mul hf
  refine MemLp.of_le hB
    ((hprodsm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  have hBnonneg : 0 ≤ ∑ i ∈ Finset.range (j + 1), B i p := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC0 _)) (norm_nonneg _)
  rw [Real.norm_of_nonneg hBnonneg]
  refine (norm_iteratedFDeriv_mul_le hGsm hf p (by exact_mod_cast le_top)).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  change (j.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun q : X d × EuclideanSpace ℝ (Fin d) => G q.2) p‖ *
      ‖iteratedFDeriv ℝ (j - i) f p‖ ≤ B i p
  calc
    (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun q : X d × EuclideanSpace ℝ (Fin d) => G q.2) p‖ *
        ‖iteratedFDeriv ℝ (j - i) f p‖
        ≤ (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i
              (fun q : X d × EuclideanSpace ℝ (Fin d) => G q.2) p‖ * C (j - i) :=
          mul_le_mul_of_nonneg_left (hCf (j - i) p)
            (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    _ = B i p := by dsimp [B]; ring

/-- A positive-width Gaussian cutoff of a source datum belongs to the all-order physical class.

The conclusion controls joint derivatives of all velocity moments, not merely each fixed-position
Schwartz fibre. -/
theorem SourceDatum.memPhysSchwartz_sourceGaussianCutoff
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    (htau : 0 < tau) :
    Limit.MemPhysSchwartz
      (fun x : X d => sourceGaussianCutoff tau u (fun i => x i)) := by
  let f : X d × EuclideanSpace ℝ (Fin d) → ℂ := fun p => u (fun i => p.1 i) p.2
  have hf : ContDiff ℝ ∞ f := by
    simpa [f] using! D.smooth
  have hbound : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p,
      ‖iteratedFDeriv ℝ r f p‖ ≤ C := by
    intro r
    simpa [f] using! D.exists_uniform_raw_derivative_bound hlam hs r
  let g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
    CylinderFourier.gaussSchwartzC d tau htau
  have hgsm : ContDiff ℝ ∞
      (fun p : X d × EuclideanSpace ℝ (Fin d) => g p.2) :=
    (g.smooth ⊤).comp contDiff_snd
  intro K L
  refine ⟨?_, ?_⟩
  · have hprod : ContDiff ℝ ∞ (fun p => g p.2 * f p) := hgsm.mul hf
    have heq : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        sourceGaussianCutoff tau u (fun i => p.1 i) p.2) =
        fun p => g p.2 * f p := by
      funext p
      simp only [g, f, CylinderFourier.gaussSchwartzC_apply, sourceGaussianCutoff]
    rw [heq]
    exact hprod.of_le (by exact_mod_cast le_top)
  · intro α _ j _
    let G : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
      Limit.velMomentSchwartz α g
    have heq : Limit.physMoment α
        (fun x : X d => sourceGaussianCutoff tau u (fun i => x i)) =
        fun p => G p.2 * f p := by
      funext p
      simp only [Limit.physMoment_apply, G, Limit.velMomentSchwartz_apply, g, f,
        CylinderFourier.gaussSchwartzC_apply, sourceGaussianCutoff]
      ring
    rw [heq]
    exact memLp_iteratedFDeriv_schwartz_mul_bounded f hf hbound G j

end IndepMV

end

end LandauDamping
