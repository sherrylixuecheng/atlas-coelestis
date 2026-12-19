import LandauDamping.Limit.GlobalData.PtwiseInitial
import LandauDamping.Limit.GlobalData.PtwiseBackground

/-!
# R6/R7 Stage A — the pointwise-in-time density bound (`lem:Ptwise`)

BMM (arXiv:1311.2870) `lem:Ptwise` bounds the density **at each fixed time**, summed over all
lattice modes, with only a linear-in-`t` polynomial loss:

    ‖Aρ̂(t)‖²_{ℓ²_k} ≤ K₄·⟨t⟩·ε² ,        t ∈ [0,T★] ,

`K₄ ≈ 1 + K₃ + K₂K₃ + K₃K₁` (source line 1911). Its proof substitutes the density's own Duhamel
decomposition and estimates the five resulting terms *pointwise*, consuming the already-proved
`L²`-in-time bound `ctrl:Mid` as an input. This module ports that argument into this project's
vocabulary. It is the replacement input for R6 (scattering) and R7 (field estimate), in place of
`Limit.damping_modewise`, whose generic Lipschitz-plus-weighted-`L²` mechanism costs a cube root
and forces a `λ₁ > (3/2)λ₂` constraint on the public theorem
(`_formalization/r7_scoping.md`); nothing here goes through that mechanism, and
`damping_modewise` is untouched.

## The three layers

This file is the **assembly only**: `Limit.K4Pt` and `Limit.ptwise_density_bound`. The three
seams of the argument were split out at R11 (the module had reached 836 lines, over this
repository's 800-line hard cap) and are re-exported through the imports above:

* `Limit/GlobalData/PtwiseSplit.lean` — the quantity `Limit.rhoPtSq`, its identification with
  `Rho_ε`'s own integrand, and the five-term Cauchy-Schwarz split (item 1);
* `Limit/GlobalData/PtwiseInitial.lean` — the constants `Limit.CinPtAt`/`Limit.CinPt` and the
  initial-data term `Limit.rhoPtSq_Hin_le` (item 2);
* `Limit/GlobalData/PtwiseBackground.lean` — the generic causal-convolution Cauchy-Schwarz
  `Limit.ofReal_wAbs_sq_le_of_causal_major`, the constant `Limit.KbgPt`, the resolvent kernel's
  `L²` mass and the linear/background term `Limit.rhoPtSq_resConv_le` (item 3).

No declaration was renamed and no statement changed in the split; every importer of this module
still sees all three layers.

## The decomposition, located

This project already has BMM's decomposition, under different names. `Limit.hvolt_of_solution`
(`Limit/GlobalData/VoltEqn.lean`, `eq:P11-D-exact-flat`) proves at the constructed solution

    ρ̂_ε(t,k) = (H^in + T_HL + T_nl + H^def)(t,k) + ∫_{(0,t]} K(t−τ,k)·ρ̂_ε(τ,k) dτ ,

and `Volterra.Resolvent.volterra_solve` (`prop:P10-volterra`) turns the Volterra form into the
resolvent form `ρ̂ = H + R∗H`. Term for term against `lem:Ptwise`'s own five (line 1813):

| BMM                                | here                | proved by |
| ---------------------------------- | ------------------- | --------- |
| `A_k(t,kt)ĥ_in(k,kt)` (initial data)| `Density.Hin`      | `Limit.rhoPtSq_Hin_le` (item 2) |
| `∫₀ᵗ ρ̂_k|k|²Ŵ(k)(t−τ)f̂⁰(k(t−τ))` | `R∗H`               | `Limit.rhoPtSq_resConv_le` (item 3) |
| `R_k(t)` (reaction)                 | `Density.THL`       | hypothesis — see "What is open" |
| `T_k(t)` (transport)                | `Density.Tnl`       | hypothesis — see "What is open" |
| `𝓡_k(t)` (remainder)                | `Density.Tnl`       | hypothesis — see "What is open" |
| —                                   | `H^def` (regularization defect, no BMM term) | hypothesis |

The quantity itself is `Limit.rhoPtSq`, and `Limit.rhoPtSq_eq_rhoIntegrand` records that it is
**exactly** `LandauDamping.Rho_eps`'s own integrand read at a fixed time — so the conclusion is
literally "the time-slice of the landed `L²`-in-time density functional is bounded pointwise".
It carries this repository's extra `⟨t⟩^{2b}` weight, which BMM's `A` does not: the statement is
therefore *stronger* than `ctrl:MidPt` on that axis, not weaker.

## What is open, precisely

Items 4 and 5 (reaction, transport/remainder) and the defect term are carried as **explicitly
shaped hypotheses** of `Limit.ptwise_density_bound`. BMM's reaction estimate (lines 1843-1850)
needs two kernel masses: a **row** mass `sup_{t,k} ∑_ℓ ∫₀^∞ K̄_{k,ℓ}(t,τ)dτ`, and a
**pointwise-in-time column** mass `sup_{τ ≤ t, ℓ} ∑_k K̄_{k,ℓ}(t,τ)` — the second with *no*
`t`-integration; the source calls it `lem:ptwiseTimeResponse` and says outright that it "results
in the power of `⟨t⟩` loss". The row mass is `Echo.nonres_row_bound` / `Echo.echo_row_bound`,
exactly what BMM's first factor needs. The column one is **not** `Echo.res_col_bound` /
`Echo.echo_col_bound`: those bound `∑_k ∫_{[0,∞)} K̄_{k,ℓ}(t,τ)dt`, the mass *integrated over
`t`*, which is what `SchurTest.ColBound` is by definition (`Base/SchurTest.lean`) and what the
`L²`-in-time Schur test `SchurTest.lintegral_TKbarE_sq_le` consumes. The two are different
suprema of the same kernel and neither implies the other.

The missing one is now landed — `Echo.exists_colBoundPt_SchC` and
`Density.exists_colBoundPt_RemK`, in `SchurTest.ColBoundPt` shape — together with the fixed-time
Schur test `SchurTest.tsum_TKbarE_sq_le` that consumes it, and **all three terms**:

* `Limit.rhoPtSq_THL_le` (`PtwiseReaction.lean`) — `thm:P12-main` at a fixed time. The only term
  that pays a `⟨t⟩`, and it pays exactly one: the kernel's own `t − τ` factor, BMM's own loss;
* `Limit.rhoPtSq_Tnl_le` (`PtwiseTransport.lean`) — `thm:P11-easy` at a fixed time. No `⟨t⟩`: its
  two Schur kernels are `k`-diagonal with a bounded sup;
* `Limit.rhoPtSq_Hdef_le` (`PtwiseDefect.lean`) — `thm:P11-defect-repaired` at a fixed time. No
  `⟨t⟩`: a genuine causal convolution, so a plain Cauchy-Schwarz in `τ`.

`Limit.hreac_of_bounds`, `Limit.htr_of_bounds` and `Limit.hdef_of_bounds` put the three
conclusions in `hreac`'s, `htr`'s and `hdef`'s exact shapes, from the two bootstrap inputs
`N_b[ρ̂](T) ≤ B·ε₀` and `Ener_ε(T) ≤ E`. The three therefore stay hypotheses *here* **by design,
not by obstruction**: discharging them inside this statement would import P11's and P12's entire
standing bundles into a statement meant to be applied at the constructed solution, where those
hypotheses are already in hand.

The wiring is landed: `Limit.exists_ptwise_density_bound_of_globalData`
(`Limit/GlobalData/PtwiseInstance.lean`) instantiates this theorem at `LandauDamping.GlobalData`
with all three supplied, and `Limit.ptwise_density_and_field_bound_of_classes`
(`PtwiseHeadline.lean`) removes the bundle hypothesis. One divergence enters there and nowhere
else — the instantiated conclusion holds for **a.e.** `t ∈ (0,T]`, because `GlobalData13.hvolt`
states the Duhamel identity only `∀ᵐ t`. Register entry
`_formalization/deferrals.yaml#MATH-R6R7-ptwise-column`.

## Interval and regime

Every `0 < t ≤ T`. Item 2 needs `d < 2⌊m⌋` and `0 < ε ≤ 1`; item 3 needs `γ > 0` and a resolvent
obeying `ass:P10-resolvent` (`Volterra.Resolvent.ResDecay`). No hypothesis on the ratio
`λ₁/λ₂` appears anywhere in this module.

## Source

BMM, *Landau damping: paraproducts and Gevrey regularity* (arXiv:1311.2870), `lem:Ptwise`
(`:1802-1807`) and its proof (`:1808-1912`); `ctrl:Mid` is the input, and lives here as
`LandauDamping.Rho_eps` / `Volterra.Resolvent.Nb`.

## Main definitions

* `Limit.K4Pt` — BMM's `K₄`, with this repository's fifth (defect) slot.

## Main theorems

* `Limit.ptwise_density_bound` — Checkpoint A: `‖Aρ̂(t)‖² ≤ K₄·⟨t⟩·ε²`.
-/

open MeasureTheory CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

open scoped ENNReal ContDiff

namespace LandauDamping

namespace Limit

noncomputable section

variable {d : ℕ}

/-! ## Checkpoint A — the assembly -/

/-- **BMM's `K₄`** (line 1911: `K₄ ≈ 1 + K₃ + K₂K₃ + K₃K₁`), with this repository's fifth,
regularization-defect slot and the explicit `5` of the five-term Cauchy-Schwarz. -/
def K4Pt (Cid Kbg Kreac Ktr Kdef : ℝ) : ℝ := 5 * (Cid + Kbg + Kreac + Ktr + Kdef)

/-- **Checkpoint A — `lem:Ptwise` (`ctrl:MidPt`) in this project's vocabulary.**

    ‖Aρ̂(t)‖²_{ℓ²_k} ≤ K₄·⟨t⟩·ε₀² ,   for every `t ∈ (0,T]`,

with `K₄ = 5(C^pt_in² + K^pt_bg·B² + K_reac + K_tr + K_def)` — BMM's `1 + K₃ + K₂K₃ + K₃K₁`
term for term, plus this project's defect slot. A **pointwise-in-time, summed-over-all-modes**
density bound with a linear-in-`t` polynomial loss only: no cube root, and no constraint relating
`λ₁` and `λ₂` anywhere in the hypotheses.

Items 2 and 3 are proved (`rhoPtSq_Hin_le`, `rhoPtSq_resConv_le`); items 4 and 5 and the defect
enter as `hreac`, `htr`, `hdef`, whose exact shapes are the pointwise analogues of the landed
`Density.Nb_THL_le`, `Density.Nb_easy_flat_le` and `Density.Nb_defect_le`. See the module
docstring for why the reaction and transport ones are not derivable from the landed Schur
machinery (`MATH-R6R7-ptwise-column`).

`hNbH` is BMM's `ctrl:Mid` input, in the `N_b[H]` form the resolvent step consumes; at the
constructed solution it is supplied by `Density.assembly_flat`'s four summand bounds. -/
theorem ptwise_density_bound (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {lam' mu : ℝ} (hlamlo : lam P 0 ≤ lam') (hlamhi : lam' ≤ mu)
    (hmuhi : mu ≤ P.lam1)
    {ε C_R gamma eps0 Bh Kreac Ktr Kdef T t : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hg : 0 < gamma) (heps0 : 0 ≤ eps0)
    (hBh : 0 ≤ Bh) (hKreac : 0 ≤ Kreac) (hKtr : 0 ≤ Ktr) (hKdef : 0 ≤ Kdef)
    {Res : ℝ → LatticeVec d → ℂ} (hRd : Volterra.Resolvent.ResDecay Res C_R gamma)
    {rho H Hin THL Tnl Hdef : ℝ → LatticeVec d → ℂ}
    (fin : (Fin d → ℕ) → FieldTrace.MixedCoeffField d d)
    (hsmall : SmallDataAt P mu (fun α => mixedCoeffUncurry (fin α)) eps0)
    (hvel : FieldTrace.IsVelocityMomentFamily fin)
    (hreg : ∀ k : LatticeVec d, FieldTrace.S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * fin 0 k (xToEuclidean ζ)))
    (hL2 : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin α k ξ‖) ^ 2))
    (hintin : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        FieldTrace.thetaepsHeat ε (η - ξ) * ‖fin 0 k ξ‖) volume)
    (hbdd : ∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖fin 0 k ξ‖)))
    (m : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (hm : ∀ k ξ, |m k ξ| ≤ 1)
    (hHin : ∀ (s : ℝ) (k : LatticeVec d), Hin s k
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
          (FieldTrace.thetaepsHeat ε (s • latticeToEuclidean k - ξ) : ℂ) * (m k ξ : ℂ)
            * fin 0 k ξ)
    (hHmeas : ∀ k : LatticeVec d, Measurable fun s => H s k)
    (hHfin : ∀ k : LatticeVec d, k ≠ 0 → Volterra.Resolvent.NbSqMode P T H k ≠ (⊤ : ℝ≥0∞))
    (hNbH : Volterra.Resolvent.Nb P T H ≤ ENNReal.ofReal (Bh * eps0))
    (hstep : ∀ k : LatticeVec d, k ≠ 0 →
      rho t k = H t k + Volterra.Resolvent.resConv Res H t k)
    (hHsplit : ∀ k : LatticeVec d, k ≠ 0 →
      H t k = Hin t k + THL t k + Tnl t k + Hdef t k)
    (hreac : rhoPtSq P THL t ≤ ENNReal.ofReal (Kreac * jbr t * eps0 ^ 2))
    (htr : rhoPtSq P Tnl t ≤ ENNReal.ofReal (Ktr * jbr t * eps0 ^ 2))
    (hdef : rhoPtSq P Hdef t ≤ ENNReal.ofReal (Kdef * jbr t * eps0 ^ 2))
    (ht : t ∈ Set.Ioc (0 : ℝ) T) :
    rhoPtSq P rho t
      ≤ ENNReal.ofReal (K4Pt (CinPt d (Nat.floor P.m) P ^ 2)
          (KbgPt P C_R gamma * Bh ^ 2) Kreac Ktr Kdef * jbr t * eps0 ^ 2) := by
  classical
  have hjbr0 : (0 : ℝ) ≤ jbr t := (jbr_pos t).le
  have hjbr1 : (1 : ℝ) ≤ jbr t := one_le_jbr t
  have heps2 : (0 : ℝ) ≤ eps0 ^ 2 := sq_nonneg _
  have hmu : (0 : ℝ) ≤ lam' := le_trans (lam_pos P 0).le hlamlo
  have hCin0 : (0 : ℝ) ≤ CinPt d (Nat.floor P.m) P := (CinPt_pos d (Nat.floor P.m) P hq).le
  have hKbg0 : (0 : ℝ) ≤ KbgPt P C_R gamma := KbgPt_nonneg P hg
  -- the five-term split of `ρ̂(t)`
  have hsplit5 : ∀ k : LatticeVec d, k ≠ 0 →
      rho t k = Hin t k + THL t k + Tnl t k + Hdef t k
        + Volterra.Resolvent.resConv Res H t k := by
    intro k hk
    rw [hstep k hk, hHsplit k hk]
  -- item 2, relaxed to the `⟨t⟩`-weighted shape
  have hA : rhoPtSq P Hin t
      ≤ ENNReal.ofReal (CinPt d (Nat.floor P.m) P ^ 2 * jbr t * eps0 ^ 2) := by
    refine le_trans (rhoPtSq_Hin_le P hq hε0 hε1 hlamlo hlamhi hmuhi fin hsmall hvel hreg hL2 hintin
      hbdd m hm Hin hHin ht.1.le heps0) (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (CinPt d (Nat.floor P.m) P)) heps2)
      (by linarith : (0 : ℝ) ≤ jbr t - 1)]
  -- item 3, fed by `ctrl:Mid`
  have hNb2 : Volterra.Resolvent.Nb P T H ^ 2 ≤ ENNReal.ofReal ((Bh * eps0) ^ 2) := by
    have h := pow_le_pow_left' hNbH 2
    rwa [← ENNReal.ofReal_pow (mul_nonneg hBh heps0)] at h
  have hB : rhoPtSq P (Volterra.Resolvent.resConv Res H) t
      ≤ ENNReal.ofReal (KbgPt P C_R gamma * Bh ^ 2 * jbr t * eps0 ^ 2) := by
    refine le_trans (le_trans (rhoPtSq_resConv_le P hg hRd hHmeas hHfin ht)
      (mul_le_mul' le_rfl hNb2)) ?_
    rw [← ENNReal.ofReal_mul hKbg0]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hKbg0 (sq_nonneg Bh)) heps2)
      (by linarith : (0 : ℝ) ≤ jbr t - 1)]
  -- the five real constants and their nonnegativity
  have ha1 : (0 : ℝ) ≤ CinPt d (Nat.floor P.m) P ^ 2 * jbr t * eps0 ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hjbr0) heps2
  have ha2 : (0 : ℝ) ≤ Kreac * jbr t * eps0 ^ 2 :=
    mul_nonneg (mul_nonneg hKreac hjbr0) heps2
  have ha3 : (0 : ℝ) ≤ Ktr * jbr t * eps0 ^ 2 := mul_nonneg (mul_nonneg hKtr hjbr0) heps2
  have ha4 : (0 : ℝ) ≤ Kdef * jbr t * eps0 ^ 2 := mul_nonneg (mul_nonneg hKdef hjbr0) heps2
  have ha5 : (0 : ℝ) ≤ KbgPt P C_R gamma * Bh ^ 2 * jbr t * eps0 ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hKbg0 (sq_nonneg Bh)) hjbr0) heps2
  calc rhoPtSq P rho t
      ≤ 5 * (rhoPtSq P Hin t + rhoPtSq P THL t + rhoPtSq P Tnl t + rhoPtSq P Hdef t
          + rhoPtSq P (Volterra.Resolvent.resConv Res H) t) := rhoPtSq_le_five P hsplit5
    _ ≤ 5 * (ENNReal.ofReal (CinPt d (Nat.floor P.m) P ^ 2 * jbr t * eps0 ^ 2)
          + ENNReal.ofReal (Kreac * jbr t * eps0 ^ 2)
          + ENNReal.ofReal (Ktr * jbr t * eps0 ^ 2)
          + ENNReal.ofReal (Kdef * jbr t * eps0 ^ 2)
          + ENNReal.ofReal (KbgPt P C_R gamma * Bh ^ 2 * jbr t * eps0 ^ 2)) :=
        mul_le_mul' le_rfl
          (add_le_add (add_le_add (add_le_add (add_le_add hA hreac) htr) hdef) hB)
    _ = ENNReal.ofReal (K4Pt (CinPt d (Nat.floor P.m) P ^ 2)
          (KbgPt P C_R gamma * Bh ^ 2) Kreac Ktr Kdef * jbr t * eps0 ^ 2) := by
        rw [← ENNReal.ofReal_add ha1 ha2, ← ENNReal.ofReal_add (by linarith) ha3,
          ← ENNReal.ofReal_add (by linarith) ha4, ← ENNReal.ofReal_add (by linarith) ha5,
          show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by simp,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
        congr 1
        rw [K4Pt]
        ring

end

end Limit

end LandauDamping
