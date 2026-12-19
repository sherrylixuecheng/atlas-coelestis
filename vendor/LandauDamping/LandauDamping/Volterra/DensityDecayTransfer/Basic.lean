import Mathlib
import AnalysisBase.Geometry.PeriodicBox
import AnalysisBase.HarmonicAnalysis.ConvolutionLp
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine
import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.VelocityMoments
import LandauDamping.Base.OneDimBracketIntegral

/-!
# Density-decay transfer -- Basic

Representations, the cheap structural facts, and the packet-facing pointwise control.
Defines `A`, `ModelKernelBound`, `K0maj`, `Kβmaj`, `eps0`, `epsBeta`, `CpBeta`, `CintBeta`;
proves nonnegativity/continuity/measurability, `K0maj ≤ Kβmaj` hence `eps0 ≤ epsBeta`, and
then `A_ratio_le` (`eq:A-ratio`), `K0maj_control` (`eq:K0-control`) and the Peetre
time-weight split (`eq:time-weight-submult`).

## Migration notes -- the velocity-frequency type

Every bracket carries its velocity-frequency slot in
`EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's sup-normed
`PDEGeometry.X d = Fin d → ℝ`. Concretely: the source's `latticeVecToX k` is
`CylinderFourier.latticeToEuclidean k`, its `sgWeight` is
`CylinderFourier.sobolevGevreyWeight`, and its `latticeFreqSq k` is
`CylinderFourier.latticeNorm k ^ 2` (`latticeNorm_sq`) -- so the source's
`Real.sqrt (latticeFreqSq k)` is spelled `latticeNorm k`, which is the same real number and
removes every `Real.sqrt`-squaring side condition. Statements are verbatim modulo that
re-typing. Two proof-step differences, neither touching a statement:

* `continuous_velocityBracket_onLine` is now `CylinderFourier.continuous_velocityBracket`
  composed with `r ↦ r • latticeToEuclidean k`, instead of the source's coordinatewise
  `unfold velocityBracket` + `continuous_finset_sum` (which read coordinates off the
  sup-normed `X d` and no longer type-checks);
* `A_ratio_le` routes through `sobolevGevreyWeight_apply` and
  `sobolevGevreyWeight_onLine_ratio_le` (same statements, base names).

## Representation choice (source R3)

`K0maj`/`Kβmaj` are the **explicit** majorants
`2^(σ/2)·⟨kr⟩^σ·exp(λ(|k|r)^s)·|K(r,k)|` (resp. that times `⟨kr⟩^β`), not the paper's
`sup_{τ≥0} A(τ+r,k)/A(τ,k)` form of `eq:K0`/`eq:Kbeta`; `eps0`/`epsBeta` are the
`⨆_{k≠0}` of their `L¹(Ioi 0)` norms. The explicit majorant dominates the paper's sup
(that is `A_ratio_le`), so every bound proved here about `epsBeta` implies the paper's for
`ε_β` -- the substitution strengthens, never weakens. Accordingly no `alignment:` row is
claimed for the four representation definitions themselves; the labelled statements
`eq:A-ratio`, `eq:K0-control` and `eq:time-weight-submult` are carried verbatim.

## Provenance

Migrated from `PDE/HarmonicAnalysis/Volterra/DensityDecayTransfer/Basic.lean` at TestProject
tag `phase4-volterra-split` (`adf5841`), itself the byte-exact first slice of the 2,269-line
`DensityDecayTransfer.lean`. Statements verbatim modulo the re-typing above.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped ENNReal BigOperators

namespace Volterra

variable {d : Nat}

/-! ## Representations -/

/-- **On-line phase-mixing weight** (`eq:A`)
`A(t,k) = sobolevGevreyWeight σ λ s k (kt) = ⟨k,kt⟩^σ·exp(λ⟨k,kt⟩^s)`, the on-line evaluation
of `CylinderFourier.sobolevGevreyWeight` at the velocity frequency
`η = t • latticeToEuclidean k`. This is the object
`CylinderFourier.sobolevGevreyWeight_onLine_ratio_le` controls, so `eq:A-ratio` is available
verbatim downstream. -/
noncomputable def A (σ lam s : ℝ) (k : LatticeVec d) (t : ℝ) : ℝ :=
  sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k)

theorem A_def (σ lam s : ℝ) (k : LatticeVec d) (t : ℝ) :
    A σ lam s k t = sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) := rfl

/-- **eq:kernel-bound** predicate: the per-mode kernel `K` satisfies the model
Gaussian-in-time bound with constants `C* ≥ 0`, `a* > 0`, `δ ≥ 0`:
`∀ t ≥ 0, ∀ k ≠ 0, ‖K t k‖ ≤ C*·δ·t·exp(-a*·|k|²·t²)`, where `|k|² = latticeNorm k ^ 2`.

Regime: `t ≥ 0` (forward time) and `k ≠ 0` (the zero mode is excluded, as in the source --
at `k = 0` the Gaussian factor is `1` and the bound carries no decay). -/
def ModelKernelBound (K : ℝ → LatticeVec d → ℂ) (Cstar astar δ : ℝ) : Prop :=
  0 ≤ Cstar ∧ 0 < astar ∧ 0 ≤ δ ∧
    ∀ t : ℝ, 0 ≤ t → ∀ k : LatticeVec d, k ≠ 0 →
      ‖K t k‖ ≤ Cstar * δ * t * Real.exp (-(astar * latticeNorm k ^ 2 * t ^ 2))

/-- **Majorant kernel** `K0maj(r,k) = 2^(σ/2)·⟨kr⟩^σ·exp(λ·(|k|r)^s)·|K(r,k)|`, with
`⟨kr⟩ = velocityBracket (r • latticeToEuclidean k)` and separation magnitude
`|k|·r = latticeNorm k * r`. This is the explicit `eq:K0-control` majorant
(representation choice R3). -/
noncomputable def K0maj (σ lam s : ℝ) (K : ℝ → LatticeVec d → ℂ)
    (r : ℝ) (k : LatticeVec d) : ℝ :=
  (2 : ℝ) ^ (σ / 2) * velocityBracket (r • latticeToEuclidean k) ^ σ
    * Real.exp (lam * (latticeNorm k * r) ^ s) * ‖K r k‖

theorem K0maj_def (σ lam s : ℝ) (K : ℝ → LatticeVec d → ℂ) (r : ℝ) (k : LatticeVec d) :
    K0maj σ lam s K r k
      = (2 : ℝ) ^ (σ / 2) * velocityBracket (r • latticeToEuclidean k) ^ σ
          * Real.exp (lam * (latticeNorm k * r) ^ s) * ‖K r k‖ := rfl

/-- **Weighted majorant kernel** `Kβmaj(r,k) = ⟨kr⟩^β·K0maj(r,k)`. -/
noncomputable def Kβmaj (σ lam s β : ℝ) (K : ℝ → LatticeVec d → ℂ)
    (r : ℝ) (k : LatticeVec d) : ℝ :=
  velocityBracket (r • latticeToEuclidean k) ^ β * K0maj σ lam s K r k

theorem Kβmaj_def (σ lam s β : ℝ) (K : ℝ → LatticeVec d → ℂ) (r : ℝ) (k : LatticeVec d) :
    Kβmaj σ lam s β K r k
      = velocityBracket (r • latticeToEuclidean k) ^ β * K0maj σ lam s K r k := rfl

/-- **Mode-uniform L¹ constant** `ε₀ = ⨆_{k≠0} ‖K0maj(·,k)‖_{L¹(Ioi 0)}`, matching the
`ε₀(k) := eLpNorm K0 1` convention of
`AnalysisBase.HarmonicAnalysis.ConvolutionLp.Volterra.volterra_absorption_Lp`. -/
noncomputable def eps0 (σ lam s : ℝ) (K : ℝ → LatticeVec d → ℂ) : ℝ≥0∞ :=
  ⨆ k : {k : LatticeVec d // k ≠ 0},
    eLpNorm (fun r => K0maj σ lam s K r k.1) 1 (volume.restrict (Set.Ioi (0 : ℝ)))

/-- **Weighted mode-uniform L¹ constant** `ε_β = ⨆_{k≠0} ‖Kβmaj(·,k)‖_{L¹(Ioi 0)}`. -/
noncomputable def epsBeta (σ lam s β : ℝ) (K : ℝ → LatticeVec d → ℂ) : ℝ≥0∞ :=
  ⨆ k : {k : LatticeVec d // k ≠ 0},
    eLpNorm (fun r => Kβmaj σ lam s β K r k.1) 1 (volume.restrict (Set.Ioi (0 : ℝ)))

/-- **Peetre / time-weight constant** `CpBeta = 2^(β/2)` (= the `C_β` of
`eq:time-weight-submult`). Disambiguated from `CintBeta`; the two are never unified (R4). -/
noncomputable def CpBeta (β : ℝ) : ℝ := (2 : ℝ) ^ (β / 2)

theorem CpBeta_def (β : ℝ) : CpBeta β = (2 : ℝ) ^ (β / 2) := rfl

/-- **Integral finiteness constant**
`CintBeta = C*·2^(σ/2)·∫_{Ioi 0} u·exp(-a*u²)·(1+u²)^{(σ+β)/2}·exp(λu^s) du`.
Its finiteness is exactly
`OneDimIntegralEstimates.integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow`
(R3b), consumed in `KernelNorms`. Disambiguated from `CpBeta`; never unified (R4).

Regime: the `u`-integral is over `(0, ∞)`; finiteness needs `0 < a*`, `0 ≤ σ + β`,
`0 ≤ λ` and `0 ≤ s < 1`, all supplied where it is used. -/
noncomputable def CintBeta (σ lam s β Cstar astar : ℝ) : ℝ :=
  Cstar * (2 : ℝ) ^ (σ / 2) *
    ∫ u in Set.Ioi (0 : ℝ),
      u * Real.exp (-(astar * u ^ 2)) * (1 + u ^ 2) ^ ((σ + β) / 2) * Real.exp (lam * u ^ s)

/-! ## Cheap structural facts -/

/-- Nonnegativity of the on-line weight `A`. -/
theorem A_nonneg (σ lam s : ℝ) (k : LatticeVec d) (t : ℝ) : 0 ≤ A σ lam s k t :=
  sobolevGevreyWeight_nonneg σ lam s k (t • latticeToEuclidean k)

/-- Nonnegativity of the majorant kernel `K0maj`. -/
theorem K0maj_nonneg (σ lam s : ℝ) (K : ℝ → LatticeVec d → ℂ) (r : ℝ) (k : LatticeVec d) :
    0 ≤ K0maj σ lam s K r k := by
  unfold K0maj
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
  · exact Real.rpow_nonneg (by norm_num) _
  · exact Real.rpow_nonneg (velocityBracket_nonneg _) _
  · exact (Real.exp_pos _).le
  · exact norm_nonneg _

/-- Nonnegativity of the weighted majorant kernel `Kβmaj`. -/
theorem Kβmaj_nonneg (σ lam s β : ℝ) (K : ℝ → LatticeVec d → ℂ) (r : ℝ) (k : LatticeVec d) :
    0 ≤ Kβmaj σ lam s β K r k := by
  unfold Kβmaj
  exact mul_nonneg (Real.rpow_nonneg (velocityBracket_nonneg _) _) (K0maj_nonneg σ lam s K r k)

/-- The on-line separation bracket `r ↦ ⟨kr⟩ = velocityBracket (r • latticeToEuclidean k)` is
continuous (it equals `√(1 + r²|k|²)`). -/
theorem continuous_velocityBracket_onLine (k : LatticeVec d) :
    Continuous fun r : ℝ => velocityBracket (r • latticeToEuclidean k) :=
  continuous_velocityBracket.comp (continuous_id.smul continuous_const)

/-- Measurability of `r ↦ K0maj σ lam s K r k` (for `0 ≤ s`, given measurability of the
per-mode kernel slice `r ↦ K r k`). Consumed by `KernelNorms` for `eLpNorm`/`MemLp`. -/
theorem measurable_K0maj {σ lam s : ℝ} (hs : 0 ≤ s) {K : ℝ → LatticeVec d → ℂ}
    (k : LatticeVec d) (hK : Measurable fun r => K r k) :
    Measurable fun r => K0maj σ lam s K r k := by
  unfold K0maj
  have h1 : Measurable fun r : ℝ => velocityBracket (r • latticeToEuclidean k) ^ σ :=
    ((continuous_velocityBracket_onLine k).rpow_const
      (fun _ => Or.inl (lt_of_lt_of_le zero_lt_one (one_le_velocityBracket _)).ne')).measurable
  have h2 : Measurable fun r : ℝ => Real.exp (lam * (latticeNorm k * r) ^ s) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr hs)))).measurable
  have h3 : Measurable fun r : ℝ => ‖K r k‖ := hK.norm
  exact ((measurable_const.mul h1).mul h2).mul h3

/-- Measurability of `r ↦ Kβmaj σ lam s β K r k` (for `0 ≤ s`, given measurability of the
per-mode kernel slice `r ↦ K r k`). Consumed by `KernelNorms` for `eLpNorm`/`MemLp`. -/
theorem measurable_Kβmaj {σ lam s β : ℝ} (hs : 0 ≤ s) {K : ℝ → LatticeVec d → ℂ}
    (k : LatticeVec d) (hK : Measurable fun r => K r k) :
    Measurable fun r => Kβmaj σ lam s β K r k := by
  unfold Kβmaj
  have hvb : Measurable fun r : ℝ => velocityBracket (r • latticeToEuclidean k) ^ β :=
    ((continuous_velocityBracket_onLine k).rpow_const
      (fun _ => Or.inl (lt_of_lt_of_le zero_lt_one (one_le_velocityBracket _)).ne')).measurable
  exact hvb.mul (measurable_K0maj hs k hK)

/-- Pointwise domination `K0maj(r,k) ≤ Kβmaj(r,k)` for `0 ≤ β` (the extra factor
`⟨kr⟩^β ≥ 1`). -/
theorem K0maj_le_Kβmaj {σ lam s β : ℝ} (hβ : 0 ≤ β) (K : ℝ → LatticeVec d → ℂ)
    (r : ℝ) (k : LatticeVec d) :
    K0maj σ lam s K r k ≤ Kβmaj σ lam s β K r k := by
  rw [Kβmaj_def]
  exact le_mul_of_one_le_left (K0maj_nonneg σ lam s K r k)
    (Real.one_le_rpow (one_le_velocityBracket _) hβ)

/-- **ε₀ ≤ ε_β** for `0 ≤ β`: the weighted majorant dominates the unweighted one
pointwise, so its `L¹(Ioi 0)` norm — and the `⨆_{k≠0}` over modes — is larger. -/
theorem eps0_le_epsBeta {σ lam s β : ℝ} (hβ : 0 ≤ β) (K : ℝ → LatticeVec d → ℂ) :
    eps0 σ lam s K ≤ epsBeta σ lam s β K := by
  unfold eps0 epsBeta
  refine iSup_mono fun k => ?_
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  by_cases htop : eLpNorm (fun r => Kβmaj σ lam s β K r k.1) 1 μ = ⊤
  · change eLpNorm _ 1 μ ≤ eLpNorm (fun r => Kβmaj σ lam s β K r k.1) 1 μ
    rw [htop]
    exact le_top
  have hKβ := aestronglyMeasurable_of_eLpNorm_ne_top htop
  let w (r : ℝ) := velocityBracket (r • latticeToEuclidean k.1) ^ β
  have hwpos (r : ℝ) : 0 < w r :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_velocityBracket _)) _
  have hw : AEMeasurable w μ :=
    ((continuous_velocityBracket_onLine k.1).rpow_const
      (fun _ => Or.inl (zero_lt_one.trans_le (one_le_velocityBracket _)).ne')).measurable.aemeasurable
  have hK0 : AEStronglyMeasurable (fun r => K0maj σ lam s K r k.1) μ := by
    refine (hw.inv.mul hKβ.aemeasurable).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun r => ?_)
    change (w r)⁻¹ * (w r * K0maj σ lam s K r k.1) = K0maj σ lam s K r k.1
    rw [← mul_assoc, inv_mul_cancel₀ (hwpos r).ne', one_mul]
  exact eLpNorm_mono_real hK0 (fun r => by
    rw [Real.norm_of_nonneg (K0maj_nonneg σ lam s K r k.1)]
    exact K0maj_le_Kβmaj hβ K r k.1)

/-! ## Packet-facing pointwise control (`eq:A-ratio`, `eq:K0-control`,
`eq:time-weight-submult`)

Thin corollaries of the already-proved `AnalysisBase` frequency-line exports, packaged in
the local `A`/`K0maj`/`CpBeta` representations. These are the pointwise inputs to every
transfer proof downstream. -/

/-- **eq:A-ratio** (`lem:increment`'s consequence): for `σ,λ ≥ 0`, `0 ≤ s ≤ 1`, `0 ≤ τ ≤ t`,
the on-line weight ratio is controlled by the time separation `t-τ` only,
`A(t,k)/A(τ,k) ≤ 2^(σ/2)·⟨k(t-τ)⟩^σ·exp(λ·(|k|(t-τ))^s)`, with **no surviving
`exp(λ⟨k⟩^s)` at `t=τ`** (`rmk:submult-fails`).

Regime: the forward increment `0 ≤ τ ≤ t` on the frequency line, all `k` (including
`k = 0`, where both sides degenerate harmlessly); `0 ≤ s ≤ 1` is the sub-additivity range
of the Gevrey exponent. A thin wrapper over
`CylinderFourier.sobolevGevreyWeight_onLine_ratio_le` at `r = t-τ`, divided by
`A(τ,k) > 0`. -/
theorem A_ratio_le {σ lam s τ t : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hτ : 0 ≤ τ) (hτt : τ ≤ t) (k : LatticeVec d) :
    A σ lam s k t / A σ lam s k τ
      ≤ 2 ^ (σ / 2) * velocityBracket ((t - τ) • latticeToEuclidean k) ^ σ
          * Real.exp (lam * (latticeNorm k * (t - τ)) ^ s) := by
  have hr : 0 ≤ t - τ := by linarith
  have hmul := sobolevGevreyWeight_onLine_ratio_le
    (σ := σ) (lam := lam) (s := s) (τ := τ) (r := t - τ) hσ hlam hs0 hs1 hτ hr k
  have hsum : τ + (t - τ) = t := by ring
  rw [hsum] at hmul
  have hAτpos : 0 < A σ lam s k τ := by
    rw [A_def, sobolevGevreyWeight_apply]
    exact mul_pos
      (Real.rpow_pos_of_pos
        (lt_of_lt_of_le zero_lt_one (one_le_mixedBracket_onLine τ k)) σ)
      (Real.exp_pos _)
  rw [div_le_iff₀ hAτpos]
  simpa only [A_def] using hmul

/-- **eq:K0-control** (kernel pointwise control): for `0 ≤ τ ≤ t`,
`(A(t,k)/A(τ,k))·|K(t-τ,k)| ≤ K0maj(t-τ,k)`. Immediate from `A_ratio_le` by
multiplying through by `|K(t-τ,k)| ≥ 0`; the RHS is exactly `K0maj` at `r = t-τ`.

Regime: the forward increment `0 ≤ τ ≤ t`, all `k`; no kernel hypothesis at all beyond
`K` being `ℂ`-valued. -/
theorem K0maj_control {σ lam s τ t : ℝ}
    (hσ : 0 ≤ σ) (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hτ : 0 ≤ τ) (hτt : τ ≤ t) (K : ℝ → LatticeVec d → ℂ) (k : LatticeVec d) :
    (A σ lam s k t / A σ lam s k τ) * ‖K (t - τ) k‖ ≤ K0maj σ lam s K (t - τ) k := by
  rw [K0maj_def]
  refine le_trans
    (mul_le_mul_of_nonneg_right (A_ratio_le hσ hlam hs0 hs1 hτ hτt k) (norm_nonneg _)) ?_
  exact le_of_eq (by ring)

/-- **Peetre + time-weight split** (`eq:time-weight-submult`): the `β`-power on-line velocity
weight splits across the time increment,
`⟨kt⟩^β ≤ CpBeta·⟨k(t-τ)⟩^β·⟨kτ⟩^β` with `CpBeta = 2^(β/2)`. A thin re-export of
`CylinderFourier.velocityBracket_onLine_time_weight_le` through `CpBeta_def`.

Regime: the split is algebraic via `(t-τ)+τ=t`, so it holds for **all** real `τ, t`;
`0 ≤ τ ≤ t` is carried only to document the intended forward-increment regime
(`rmk:numerator`) and is unused in the proof. -/
theorem velocityBracket_time_weight_split {β τ t : ℝ}
    (hβ : 0 ≤ β) (_hτ : 0 ≤ τ) (_hτt : τ ≤ t) (k : LatticeVec d) :
    velocityBracket (t • latticeToEuclidean k) ^ β
      ≤ CpBeta β * velocityBracket ((t - τ) • latticeToEuclidean k) ^ β
          * velocityBracket (τ • latticeToEuclidean k) ^ β := by
  rw [CpBeta_def]
  exact velocityBracket_onLine_time_weight_le hβ k

end Volterra
