import CoelestisStatements.CriticalPhenomena.FSSGaussianDomination
import CoelestisStatements.CriticalPhenomena.FSSConditionalInfrared

/-!
# CP-18 · Unconditional finite-volume infrared bounds on the periodic box

Proof-only glue between the Gaussian-domination module `FSSGaussianDomination` and the
conditional infrared estimates of CP-39 (`FSSConditionalInfrared`). On the periodic box
`(ZMod L)^d`, `L` even, with nearest-neighbour coupling `β > 0`, bounded measurable spins
and a nonzero finite a priori measure, the sub-Gaussian MGF hypothesis of CP-39 holds for
every gradient bond field with `invJ = 2/β`. This gives, with no domination hypothesis:

* `fssTorusGibbs_bondSecondMoment_le`: `E[X_h²] ≤ (2/β) Σ_bonds |h_y - h_x|²`;
* `fssTorusGibbs_modeSecondMoment_le`: for a positive eigenmode `u` of the bond Laplacian
  (in weak form over oriented bonds) and one spin component `k₀`,
  `E[(Σ_x u_x σ_x^{k₀})²] ≤ (2/β)/λ Σ_x u_x²`.

Bonds are oriented, so every unordered nearest-neighbour pair is counted twice. Not
covered: the Fourier form of the infrared bound, the thermodynamic limit and long-range
order.

Statement mirror awaiting review: the theorem headers are copied verbatim from
`Coelestis/CriticalPhenomena/FSSGaussianDominationInfrared.lean`, the proofs are `sorry`, and
this file is never part of the default build.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena

variable {d L N : ℕ}

theorem fssTorusGibbs_bondSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (h : (Fin d → ZMod L) → Fin N → ℝ) :
    (∫ ω, fssBondObservable (fun e : fssGDTorusBond d L => e.1.1) (fun e => e.1.2)
        (fun ω x k => σ (ω x) k) (fun e k => h e.1.2 k - h e.1.1 k) ω ^ 2
        ∂(fssGDGibbsMeasure μ₀ σ (fssGDTorusCoupling β))) ≤
      2 / β * ∑ e : fssGDTorusBond d L, ∑ k, (h e.1.2 k - h e.1.1 k) ^ 2 := by
  sorry

theorem fssTorusGibbs_modeSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k₀ : Fin N) (u : (Fin d → ZMod L) → ℝ)
    {eigenvalue : ℝ} (hEigenvalue : 0 < eigenvalue)
    (hMode : ∀ v : (Fin d → ZMod L) → ℝ, (∑ e : fssGDTorusBond d L,
      (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1)) = eigenvalue * ∑ x, u x * v x) :
    (∫ ω, (∑ x, u x * σ (ω x) k₀) ^ 2
        ∂(fssGDGibbsMeasure μ₀ σ (fssGDTorusCoupling β))) ≤
      2 / β / eigenvalue * ∑ x, u x ^ 2 := by
  sorry

end Coelestis.CriticalPhenomena
