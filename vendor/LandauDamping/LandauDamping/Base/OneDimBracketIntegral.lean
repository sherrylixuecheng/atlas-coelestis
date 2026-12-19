import Mathlib
import AnalysisBase.Geometry.PeriodicBox
import AnalysisBase.FunctionSpaces.OneDimIntegralEstimates
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine

/-!
# The on-line bracket integral `∫₀^∞ ⟨k, kt⟩^(-2p) dt`

One declaration: the closed evaluation of the on-line mixed-bracket power integral,

`∫_{t>0} ⟨k, kt⟩^(-2p) dt = |k|⁻¹ · ⟨k⟩^(1-2p) · ∫_{w>0} (1+w²)^(-p) dw`   (`1/2 < p`, `k ≠ 0`),

where `⟨k, kt⟩ = CylinderFourier.mixedBracket k (t • latticeToEuclidean k)`,
`|k| = CylinderFourier.latticeNorm k` and `⟨k⟩ = CylinderFourier.latticeBracket k`.

It is the composition of the base's scalar `m`-scaling identity
`OneDimIntegralEstimates.integral_one_add_one_add_sq_mul_sq_rpow_eq` with the on-line
bracket-squared identity `CylinderFourier.mixedBracket_onLine_sq`, i.e. exactly the
"compose the scaling identity with the frequency-line change of variables" that
`AnalysisBase.FunctionSpaces.OneDimIntegralEstimates`'s module docstring anticipates a
downstream consumer would want. Nothing else composes those two in the base, so it is
transcribed here.

## Why this lives under `Base/`

Nothing here mentions a Landau-damping object -- no parameters, no echo kernel, no
Vlasov-Poisson field, no Volterra kernel. It is a generic one-dimensional integral
identity for the cylinder frequency-line bracket, and therefore a **promotion candidate
for `AnalysisBase.FunctionSpaces.OneDimIntegralEstimates`** under Phase 4 decision D1
(quarantine locally, promote in batches). The namespace deliberately mirrors that base
module (`OneDimIntegralEstimates`), so promotion is a file append with zero renaming.
**Do not add anything Landau-damping-specific to this module**; that would forfeit the
promotion.

## Provenance

Transcribed from `PDE/HarmonicAnalysis/OneDimIntegralEstimates.lean:491-522` (section
`BracketCorollaries`) at TestProject tag `phase4-volterra-split` (`adf5841`). The statement
is verbatim modulo the velocity-frequency re-typing and two spelling normalizations that
change no real number:

* the velocity-frequency slot is `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather
  than the source's sup-normed `PDEGeometry.X d = Fin d → ℝ`, so the source's
  `latticeVecToX k` is `CylinderFourier.latticeToEuclidean k`;
* `latticeFreqSq k` is `latticeNorm k ^ 2` (`CylinderFourier.latticeNorm_sq`) and the
  source's `Real.sqrt (latticeFreqSq k)` is therefore `latticeNorm k`, which removes the
  source's `hm2 : m ^ 2 = latticeFreqSq k` side condition outright; `japaneseBracket k` is
  `CylinderFourier.latticeBracket k`, whose `√(1 + |k|²)` display is `latticeBracket_eq_sqrt`.

The source docstring cites the label `eq:scaled-t`, which lives in
`TestProject/infra/infra_integral_estimates_B.tex` -- an infra packet that is **not** one of
the four registered Volterra papers -- so no `alignment:` row is claimed for it here.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox

namespace OneDimIntegralEstimates

/-- **The on-line bracket integral.** For `1/2 < p` and a nonzero lattice frequency `k`,

`∫_{t>0} ⟨k, kt⟩^(-2p) dt = |k|⁻¹ · ⟨k⟩^(1-2p) · ∫_{w>0} (1+w²)^(-p) dw`,

with `⟨k, kt⟩ = mixedBracket k (t • latticeToEuclidean k)`, `|k| = latticeNorm k` and
`⟨k⟩ = latticeBracket k`. Both exponents are `Real.rpow`; the identity is exact and needs
no integrability hypothesis, because both reductions it composes are unconditional.

Regime: the integral is over the **whole forward frequency line** `t ∈ (0, ∞)` and `k` is a
**nonzero** lattice point (`k ≠ 0` is what makes `|k| > 0`, hence the `|k|⁻¹` meaningful);
`1/2 < p` is exactly the convergence threshold of the `w`-integral on the right.

Mechanism: `⟨k, kt⟩^(-2p) = (⟨k, kt⟩²)^(-p)` (rpow, base `≥ 0`), then
`mixedBracket_onLine_sq` rewrites `⟨k, kt⟩² = 1 + (1 + t²)·|k|²`, which is the
`integral_one_add_one_add_sq_mul_sq_rpow_eq` integrand at `m = |k| > 0`; finally
`⟨k⟩^(1-2p) = (1 + |k|²)^((1-2p)/2)` via `latticeBracket_eq_sqrt` and `Real.sqrt_eq_rpow`. -/
theorem integral_mixedBracket_onLine_rpow_eq {d : Nat} {p : ℝ} (hp : 1 / 2 < p)
    {k : LatticeVec d} (hk : k ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), (mixedBracket k (t • latticeToEuclidean k)) ^ (-2 * p)
      = (latticeNorm k)⁻¹ * latticeBracket k ^ (1 - 2 * p)
        * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p) := by
  -- `k ≠ 0 ⇒ 0 < |k|` (integer quantization, `one_le_latticeNorm`)
  have hm : (0 : ℝ) < latticeNorm k := lt_of_lt_of_le zero_lt_one (one_le_latticeNorm hk)
  -- rewrite the bracket power onto the scalar `m`-scaling integrand
  have hpt : ∀ t : ℝ, (mixedBracket k (t • latticeToEuclidean k)) ^ (-2 * p)
      = (1 + (1 + t ^ 2) * latticeNorm k ^ 2) ^ (-p) := by
    intro t
    have hb0 : (0 : ℝ) ≤ mixedBracket k (t • latticeToEuclidean k) := mixedBracket_nonneg _ _
    rw [show (-2 * p : ℝ) = ((2 : ℕ) : ℝ) * (-p) by push_cast; ring,
      Real.rpow_mul hb0, Real.rpow_natCast, mixedBracket_onLine_sq]
  -- `⟨k⟩^(1-2p) = (1 + |k|²)^((1-2p)/2)`
  have hjb : latticeBracket k ^ (1 - 2 * p) = (1 + latticeNorm k ^ 2) ^ ((1 - 2 * p) / 2) := by
    rw [latticeBracket_eq_sqrt, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + latticeNorm k ^ 2)]
    congr 1
    ring
  calc ∫ t in Set.Ioi (0 : ℝ), (mixedBracket k (t • latticeToEuclidean k)) ^ (-2 * p)
      = ∫ t in Set.Ioi (0 : ℝ), (1 + (1 + t ^ 2) * latticeNorm k ^ 2) ^ (-p) :=
        setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t)
    _ = (latticeNorm k)⁻¹ * (1 + latticeNorm k ^ 2) ^ ((1 - 2 * p) / 2)
          * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p) :=
        integral_one_add_one_add_sq_mul_sq_rpow_eq hp hm
    _ = (latticeNorm k)⁻¹ * latticeBracket k ^ (1 - 2 * p)
          * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p) := by rw [hjb]

end OneDimIntegralEstimates
