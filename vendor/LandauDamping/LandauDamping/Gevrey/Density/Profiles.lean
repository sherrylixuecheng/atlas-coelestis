/-
# `lem:P11-profiles` — the flat profile is controlled by the energy (P11 item 19's bound)

`def:P11-profiles`'s objects (`Phisharp`, `varrho`, `gfun`, `Phiflat`) live in
`Gevrey/Density/Easy.lean`. This file carries the one **estimate** attached to them:

    Φ^♭(τ) ≤ C_sup(d, m, λ̄, s, σ+1) · Ener_ε(T),      0 ≤ τ ≤ T,

with a constant that does not depend on `τ`. That `τ`-independence is the whole content, and it is
bought by `FieldTrace.Csup_mono_mu`: item 11b produces the constant at the *running* Gevrey radius
`λ(τ)`, and monotonicity in `μ` replaces it by `λ̄ = λ(0) ≥ λ(τ)`. `lem:P11-profiles` says in its own
text that this is "the only reason a single `τ`-independent constant exists; a formalization must
carry it".

**The moment order and the Sobolev order are the same integer here**, namely `⌊m⌋₊`. That is the
source's own reading of `lem:P11-sup` in this application — `eq:P11-Csup` subscripts *every* factor
of its constant with `m` — and it is what makes item 11b's `α`-sum literally `Ener_ε`'s `α`-sum
rather than a second index set needing a comparison. The `d < 2⌊m⌋₊` gate is carried as a hypothesis
because it does **not** follow from `P.hm : d/2 < m` (at `d = 2`, `m = 1.4` it is false).
-/
import Mathlib
import LandauDamping.Gevrey.Density.Easy
import LandauDamping.Base.GevreySymbol.MomentSum

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open MultiIndex
open PeriodicBox
open scoped ENNReal
open scoped ContDiff

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## `lem:P11-profiles`

The three parameter facts this proof needs -- `0 < λ(t)`, `s ≤ 1` and `0 ≤ σ` -- are already landed as
`LandauDamping.lam_pos`, `LandauDamping.s_le_one` and `LandauDamping.sigma_nonneg` in
`LandauDamping/Parameters.lean`, and are used directly rather than re-wrapped. -/

/-- **`lem:P11-profiles` (`eq:P11-flat-bound`) — P11 item 19's bound.**

`Φ^♭(τ) ≤ C_sup(d, ⌊m⌋₊, λ(0), s, σ+1) · Ener_ε(T)` for `0 ≤ τ ≤ T`, with the constant independent
of `τ`.

Three steps: `symbolB_eq_sobolevGevreyWeight` identifies `Φ^♯` as item 11b's fiber supremum at
`Ψ = sobolevGevreyWeight (σ+1) (λ(τ)) s`; item 11b bounds the `ℓ²(k)` norm by
`C_sup(λ(τ)) · ∑_α 𝓜(Ψ·â^{(α)}(τ))^{1/2}`; and then `Ener_ε` absorbs the `α`-sum at `τ ∈ [0,T]`
while `Csup_mono_mu` freezes `λ(τ)` at `λ(0)`.

Hypotheses, and which are the source's and which are not:
* `hq`, `hvel`, `hreg` — item 11b's, i.e. the source's own quantifier ranges;
* `hL2` — item 11a's added junk-value guard (see `FieldTrace.fiber_sup_le_moment_sum`);
* `hfin` — finiteness of each weighted moment square, exactly `SmallData.finite`'s clause, needed
  because `gevreyNormB` is `√(·.toReal)` and `⊤.toReal = 0` would collapse the right side;
* `hbddE` — `BddAbove` of `Ener_ε`'s image. `Ener_ε` is a **real `sSup`**, which returns the junk
  value `0` on an unbounded set, so without this the bound would be vacuous in the wrong direction.
  This is P09 item 9's `bddE` in the same role, and §Risks 4 of the P11 blueprint calls it out.
-/
theorem Phiflat_le_Ener (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {T tau : ℝ} (h0 : 0 ≤ tau) (hT : tau ≤ T)
    (A : ℝ → (Fin d → ℕ) → FieldTrace.MixedCoeffField d d)
    (hvel : IsVelocityMomentFamily (A tau))
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * A tau 0 k (xToEuclidean ζ)))
    (hL2 : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k ξ * ‖A tau α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
        (mixedCoeffUncurry (A tau α)) ≠ ⊤)
    (hbddE : BddAbove ((fun t => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (A t α))) '' Set.Icc 0 T)) :
    Phiflat P (fun t => A t 0) tau
      ≤ ENNReal.ofReal (Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1)
          * Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T) := by
  have hmu : 0 ≤ lam P tau := (lam_pos P tau).le
  have hp1 : P.s ≤ 1 := s_le_one P
  have hr : (0 : ℝ) ≤ P.sigma + 1 := by linarith [sigma_nonneg P]
  -- Step 1: `Φ^♭` is item 11b's left-hand side
  have hPhi : Phiflat P (fun t => A t 0) tau
      = (∑' k : LatticeVec d, (⨆ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s k η
            * ‖A tau 0 k η‖)) ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [Phiflat]
    refine congrArg (fun t : ℝ≥0∞ => t ^ ((1 : ℝ) / 2)) (tsum_congr fun k => ?_)
    refine congrArg (fun t : ℝ≥0∞ => t ^ 2) ?_
    rw [Phisharp]
    exact iSup_congr fun η => by rw [symbolB_eq_sobolevGevreyWeight]
  -- Step 2: item 11b
  have hstep2 := tsum_fiber_sup_le (d := d) (Nat.floor P.m) hq hmu hp1 (A tau) hvel hreg hL2
  -- Step 3: the `α`-sum is a value of `Ener_ε`'s image, and the constant is frozen at `λ(0)`
  have hsum : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P tau) P.s)
          (mixedCoeffUncurry (A tau α)) ^ ((1 : ℝ) / 2)
      = ENNReal.ofReal (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          gevreyNormB P tau (mixedCoeffUncurry (A tau α))) := by
    have hnn : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        0 ≤ gevreyNormB P tau (mixedCoeffUncurry (A tau α)) := fun α _ => Real.sqrt_nonneg _
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    exact Finset.sum_congr rfl fun α hα => (ofReal_sqrt_toReal _ (hfin α hα)).symm
  have hEner : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        gevreyNormB P tau (mixedCoeffUncurry (A tau α))
      ≤ Ener_eps P (fun t α => mixedCoeffUncurry (A t α)) T := by
    rw [Ener_eps]
    exact le_csSup hbddE ⟨tau, ⟨h0, hT⟩, rfl⟩
  have hCsup : Csup d (Nat.floor P.m) (lam P tau) P.s (P.sigma + 1)
      ≤ Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1) :=
    Csup_mono_mu d (Nat.floor P.m) hmu (lam_le_lam_zero P h0) P.s hr
  have hC0 : (0 : ℝ) ≤ Csup d (Nat.floor P.m) (lam P tau) P.s (P.sigma + 1) :=
    (Csup_pos d (Nat.floor P.m) hq (lam P tau) P.s (P.sigma + 1)).le
  have hX0 : (0 : ℝ) ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P tau (mixedCoeffUncurry (A tau α)) :=
    Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  rw [hPhi]
  refine le_trans hstep2 ?_
  rw [hsum, ← ENNReal.ofReal_mul hC0]
  refine ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul hCsup hEner hX0
    ((Csup_pos d (Nat.floor P.m) hq (lam P 0) P.s (P.sigma + 1)).le)

end LandauDamping.Density
