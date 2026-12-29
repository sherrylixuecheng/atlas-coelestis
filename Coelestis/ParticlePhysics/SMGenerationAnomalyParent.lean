import Coelestis.ParticlePhysics.SMGaugeCubicTrace
import Coelestis.ParticlePhysics.SU2AnomalyParity
import Physlib.Particles.BeyondTheStandardModel.RHN.AnomalyCancellation.PlusU1.HyperCharge

/-!
# PP-12 · Gauge anomaly cancellation for one Standard Model generation

Use the fifteen left-handed Weyl components of
`Q ⊕ uᶜ ⊕ dᶜ ⊕ L ⊕ eᶜ`. Their representations are
`(3,2) ⊕ (3̄,1) ⊕ (3̄,1) ⊕ (1,2) ⊕ (1,1)`, with hypercharges
`(1/6, -2/3, 1/3, -1/2, 1)` in the convention `Q_em = T₃ + Y`.
The neutral singlet in Physlib's charge assignment contributes zero.

For every pair of complex traceless color and weak generators and every abelian parameter, the
linear trace and cubic trace in this representation vanish. The cubic identity determines the
symmetric cubic tensor by polarization. The four weak doublets also give trivial sign in the
ordinary SU(2) parity model. The identification of these traces and parity with the continuum
anomalies is the physical input. No triangle, spectral-flow, or bordism calculation is used.

The proof uses the cubic trace decomposition, the dimensions and traces of the blocks, and the
weak multiplet count. Catalogue ID: PP-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix
open scoped Kronecker

/-- Physlib's integral charges for `Q, uᶜ, dᶜ, L, eᶜ`, divided by six. -/
noncomputable def smGenerationHypercharge (i : Fin 5) : ℂ :=
  ((SMRHN.PlusU1.Y₁.val i.castSucc : ℚ) : ℂ) / 6

/-- The color and weak components of `Q, uᶜ, dᶜ, L, eᶜ` in direct sum order. -/
abbrev SMGenerationGaugeBasis :=
  (Fin 3 × Fin 2) ⊕ (Fin 3 ⊕ (Fin 3 ⊕ (Fin 2 ⊕ Unit)))

/-- The infinitesimal action of `(A, B, t)` on the left-handed Weyl representation. Color acts
on the conjugate quark singlets by the dual generator `-Aᵀ`. -/
noncomputable def smGenerationGaugeAction (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (t : ℂ) : Matrix SMGenerationGaugeBasis SMGenerationGaugeBasis ℂ :=
  fromBlocks
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ B
      + (t * smGenerationHypercharge 0) • 1)
    0 0 (fromBlocks (-Aᵀ + (t * smGenerationHypercharge 1) • 1)
      0 0 (fromBlocks (-Aᵀ + (t * smGenerationHypercharge 2) • 1)
        0 0 (fromBlocks (B + (t * smGenerationHypercharge 3) • 1)
          0 0 (diagonal fun _ : Unit => t * smGenerationHypercharge 4))))

/-- The normalized left-handed hypercharges agree with the usual Standard Model assignment. -/
theorem sm_generation_hypercharge_values :
    smGenerationHypercharge 0 = 1 / 6 ∧ smGenerationHypercharge 1 = -(2 / 3) ∧
    smGenerationHypercharge 2 = 1 / 3 ∧ smGenerationHypercharge 3 = -(1 / 2) ∧
    smGenerationHypercharge 4 = 1 := by
  have hq : SMRHN.PlusU1.Y₁.val ((0 : Fin 5).castSucc) = (1 : ℚ) := by
    with_unfolding_all rfl
  have hu : SMRHN.PlusU1.Y₁.val ((1 : Fin 5).castSucc) = (-4 : ℚ) := by
    with_unfolding_all rfl
  have hd : SMRHN.PlusU1.Y₁.val ((2 : Fin 5).castSucc) = (2 : ℚ) := by
    with_unfolding_all rfl
  have hl : SMRHN.PlusU1.Y₁.val ((3 : Fin 5).castSucc) = (-3 : ℚ) := by
    with_unfolding_all rfl
  have he : SMRHN.PlusU1.Y₁.val ((4 : Fin 5).castSucc) = (6 : ℚ) := by
    with_unfolding_all rfl
  unfold smGenerationHypercharge
  rw [hq, hu, hd, hl, he]
  norm_num

/-- The complete perturbative cubic and mixed gauge–gravity linear traces vanish for each
generation, and the ordinary weak-doublet parity sign is trivial. -/
theorem sm_generation_anomaly_cancellation
    (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : trace A = 0) (hB : trace B = 0) (t : ℂ) :
    trace (smGenerationGaugeAction A B t ^ 3) = 0 ∧
      trace (smGenerationGaugeAction A B t) = 0 ∧
      (Finset.univ.filter (fun s => smDoubledIsospin s % 4 = 1)).card = 4 ∧
      (∏ s ∈ Finset.univ, (-1 : ℤ) ^ su2QuadraticIndex (smDoubledIsospin s)) = 1 := by
  obtain ⟨hq, hu, hd, hl, he⟩ := sm_generation_hypercharge_values
  have hDoublets := (sm_generations_su2_doublet_count_sign 1).1
  refine ⟨?_, ?_, hDoublets, ?_⟩
  · have hCubic := sm_gauge_cubic_trace A B hA hB
      (t * smGenerationHypercharge 0) (t * smGenerationHypercharge 1)
      (t * smGenerationHypercharge 2) (t * smGenerationHypercharge 3)
      (t * smGenerationHypercharge 4)
    have hZero : smGaugeCubicTrace A B (t * smGenerationHypercharge 0)
        (t * smGenerationHypercharge 1) (t * smGenerationHypercharge 2)
        (t * smGenerationHypercharge 3) (t * smGenerationHypercharge 4) = 0 := by
      rw [hCubic, hq, hu, hd, hl, he]
      ring
    simpa only [smGenerationGaugeAction, fromBlocks_diagonal_pow, trace_fromBlocks,
      diagonal_pow, trace_diagonal, Pi.pow_apply, Fintype.sum_unique,
      smGaugeCubicTrace, add_assoc] using hZero
  · simp only [smGenerationGaugeAction, trace_fromBlocks, trace_add, trace_kronecker,
      trace_smul, trace_neg, trace_transpose, trace_diagonal, Fintype.sum_unique,
      trace_one, Fintype.card_prod, Fintype.card_fin, hA, hB, hq, hu, hd, hl, he,
      smul_eq_mul]
    push_cast
    ring
  · apply (su2_anomaly_sign_eq_one_iff Finset.univ smDoubledIsospin).2
    rw [hDoublets]
    decide

end Coelestis.ParticlePhysics
