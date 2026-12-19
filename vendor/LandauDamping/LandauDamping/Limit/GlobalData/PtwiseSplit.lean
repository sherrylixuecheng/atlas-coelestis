import LandauDamping.Gevrey.Density.InitialNb
import LandauDamping.Gevrey.BootstrapContinuity.Density
import LandauDamping.Volterra.Resolvent.Reduction

/-!
# R6/R7 Stage A, item 1 — the pointwise quantity and its five-term split

Layer 1 of the split of `Limit/GlobalData/PtwiseDensity.lean` (BMM `lem:Ptwise`): the fixed-time
`ℓ²_k` density mass `Limit.rhoPtSq`, its identification with `LandauDamping.Rho_eps`'s own
integrand, and the Cauchy-Schwarz split of a five-term decomposition. Nothing here is an estimate
in `t`; the three estimates live in `PtwiseInitial.lean`, `PtwiseBackground.lean` and the landed
`PtwiseReaction.lean`/`PtwiseTransport.lean`/`PtwiseDefect.lean`, and the assembly in
`PtwiseDensity.lean`.

## Interval and regime

Every `t : ℝ` and every `P`, `u`: `rhoPtSq` is an `ℝ≥0∞`-valued `tsum`, so no summability or
positivity hypothesis appears, and `rhoPtSq_le_five` needs only the pointwise decomposition at the
single time `t`, at every nonzero mode.

## Source

BMM, *Landau damping: paraproducts and Gevrey regularity* (arXiv:1311.2870), `lem:Ptwise`
(`:1802-1807`); the split is `ineq:RhoPtwiseBd` (`:1813`), with the source's `≲` pinned to the
Cauchy-Schwarz constant `5`. The full source correspondence is recorded on
`Docs/formalization_map/modules/landaudamping_limit_globaldata_ptwisedensity.md`.

## Main definitions

* `Limit.rhoPtSq` — `‖Aρ̂(t)‖²_{ℓ²_k}` at a fixed time, in this project's weight.

## Main theorems

* `Limit.rhoPtSq_eq_rhoIntegrand` — the quantity is `Rho_eps`'s integrand at a fixed time.
* `Limit.rhoPtSq_le_five` — the five-term split (item 1).
-/

open MeasureTheory CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

open scoped ENNReal ContDiff

namespace LandauDamping

namespace Limit

noncomputable section

variable {d : ℕ}

/-! ## Item 1 — the pointwise quantity and the five-term split -/

/-- **`‖Aρ̂(t)‖²_{ℓ²_k}` at a fixed time**, in this project's own weight: the punctured-lattice
sum of the squared weighted moduli `⟨t⟩^b·𝒜(t;k,kt)·‖ρ̂(t,k)‖`.

This is BMM's `lem:Ptwise` left-hand side (`ctrl:MidPt`), *plus* the `⟨t⟩^{2b}` factor this
repository carries in `Rho_ε` and `N_b` and BMM does not — see `rhoPtSq_eq_rhoIntegrand`.

Regime: every `P`, `u`, `t`; totality comes from the `ℝ≥0∞` codomain, so no summability
hypothesis appears. -/
def rhoPtSq (P : LDParameters d) (u : ℝ → LatticeVec d → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑' k : {k : LatticeVec d // k ≠ 0},
    ENNReal.ofReal (Volterra.Resolvent.wAbs P u k.1 t ^ 2)

/-- `rhoPtSq` **is** `Rho_ε`'s integrand read at a fixed time. Unconditional. -/
theorem rhoPtSq_eq_rhoIntegrand (P : LDParameters d) (u : ℝ → LatticeVec d → ℂ) (t : ℝ) :
    rhoPtSq P u t = rhoIntegrand P u t := by
  rw [rhoPtSq, rhoIntegrand, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (jbr_pos t).le _)]
  congr 1
  rw [Volterra.Resolvent.wAbs_def, Density.jbr_rpow_two_mul]
  ring

/-- **Item 1 — the five-term split.** If `ρ̂` splits into five pieces at every nonzero mode at
time `t`, its pointwise mass is at most `5` times the sum of the five pieces'. The `5` is the
Cauchy-Schwarz constant `(∑_{i≤5}x_i)² ≤ 5∑x_i²`; BMM writes the same step as `≲`. -/
theorem rhoPtSq_le_five (P : LDParameters d) {t : ℝ}
    {u u₁ u₂ u₃ u₄ u₅ : ℝ → LatticeVec d → ℂ}
    (hsplit : ∀ k : LatticeVec d, k ≠ 0 →
      u t k = u₁ t k + u₂ t k + u₃ t k + u₄ t k + u₅ t k) :
    rhoPtSq P u t
      ≤ 5 * (rhoPtSq P u₁ t + rhoPtSq P u₂ t + rhoPtSq P u₃ t + rhoPtSq P u₄ t
          + rhoPtSq P u₅ t) := by
  classical
  have hmode : ∀ k : {k : LatticeVec d // k ≠ 0},
      ENNReal.ofReal (Volterra.Resolvent.wAbs P u k.1 t ^ 2)
        ≤ 5 * (ENNReal.ofReal (Volterra.Resolvent.wAbs P u₁ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₂ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₃ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₄ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₅ k.1 t ^ 2)) := by
    intro k
    have hWnn : (0 : ℝ) ≤ jbr t ^ P.b * streamSymbolA P t k.1 :=
      (Volterra.Resolvent.jbr_rpow_mul_streamSymbolA_pos P t k.1).le
    -- the five-fold triangle inequality on the mode value
    have hn : ‖u t k.1‖ ≤ ‖u₁ t k.1‖ + ‖u₂ t k.1‖ + ‖u₃ t k.1‖ + ‖u₄ t k.1‖ + ‖u₅ t k.1‖ := by
      rw [hsplit k.1 k.2]
      have h4 := norm_add_le (u₁ t k.1 + u₂ t k.1 + u₃ t k.1 + u₄ t k.1) (u₅ t k.1)
      have h3 := norm_add_le (u₁ t k.1 + u₂ t k.1 + u₃ t k.1) (u₄ t k.1)
      have h2 := norm_add_le (u₁ t k.1 + u₂ t k.1) (u₃ t k.1)
      have h1 := norm_add_le (u₁ t k.1) (u₂ t k.1)
      linarith
    have htri : Volterra.Resolvent.wAbs P u k.1 t
        ≤ Volterra.Resolvent.wAbs P u₁ k.1 t + Volterra.Resolvent.wAbs P u₂ k.1 t
          + Volterra.Resolvent.wAbs P u₃ k.1 t + Volterra.Resolvent.wAbs P u₄ k.1 t
          + Volterra.Resolvent.wAbs P u₅ k.1 t := by
      simp only [Volterra.Resolvent.wAbs_def]
      have hmul := mul_le_mul_of_nonneg_left hn hWnn
      linarith
    have h0 : (0 : ℝ) ≤ Volterra.Resolvent.wAbs P u k.1 t := Volterra.Resolvent.wAbs_nonneg _ _ _ _
    have hsq : Volterra.Resolvent.wAbs P u k.1 t ^ 2
        ≤ 5 * (Volterra.Resolvent.wAbs P u₁ k.1 t ^ 2 + Volterra.Resolvent.wAbs P u₂ k.1 t ^ 2
            + Volterra.Resolvent.wAbs P u₃ k.1 t ^ 2 + Volterra.Resolvent.wAbs P u₄ k.1 t ^ 2
            + Volterra.Resolvent.wAbs P u₅ k.1 t ^ 2) := by
      have hstep1 : Volterra.Resolvent.wAbs P u k.1 t ^ 2
          ≤ (Volterra.Resolvent.wAbs P u₁ k.1 t + Volterra.Resolvent.wAbs P u₂ k.1 t
              + Volterra.Resolvent.wAbs P u₃ k.1 t + Volterra.Resolvent.wAbs P u₄ k.1 t
              + Volterra.Resolvent.wAbs P u₅ k.1 t) ^ 2 := pow_le_pow_left₀ h0 htri 2
      nlinarith [hstep1,
        sq_nonneg (Volterra.Resolvent.wAbs P u₁ k.1 t - Volterra.Resolvent.wAbs P u₂ k.1 t),
        sq_nonneg (Volterra.Resolvent.wAbs P u₁ k.1 t - Volterra.Resolvent.wAbs P u₃ k.1 t),
        sq_nonneg (Volterra.Resolvent.wAbs P u₁ k.1 t - Volterra.Resolvent.wAbs P u₄ k.1 t),
        sq_nonneg (Volterra.Resolvent.wAbs P u₁ k.1 t - Volterra.Resolvent.wAbs P u₅ k.1 t),
        sq_nonneg (Volterra.Resolvent.wAbs P u₂ k.1 t - Volterra.Resolvent.wAbs P u₃ k.1 t),
        sq_nonneg (Volterra.Resolvent.wAbs P u₂ k.1 t - Volterra.Resolvent.wAbs P u₄ k.1 t),
        sq_nonneg (Volterra.Resolvent.wAbs P u₂ k.1 t - Volterra.Resolvent.wAbs P u₅ k.1 t),
        sq_nonneg (Volterra.Resolvent.wAbs P u₃ k.1 t - Volterra.Resolvent.wAbs P u₄ k.1 t),
        sq_nonneg (Volterra.Resolvent.wAbs P u₃ k.1 t - Volterra.Resolvent.wAbs P u₅ k.1 t),
        sq_nonneg (Volterra.Resolvent.wAbs P u₄ k.1 t - Volterra.Resolvent.wAbs P u₅ k.1 t)]
    refine le_trans (ENNReal.ofReal_le_ofReal hsq) (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num
  calc rhoPtSq P u t
      ≤ ∑' k : {k : LatticeVec d // k ≠ 0},
          5 * (ENNReal.ofReal (Volterra.Resolvent.wAbs P u₁ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₂ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₃ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₄ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₅ k.1 t ^ 2)) :=
        ENNReal.tsum_le_tsum hmode
    _ = 5 * ∑' k : {k : LatticeVec d // k ≠ 0},
          (ENNReal.ofReal (Volterra.Resolvent.wAbs P u₁ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₂ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₃ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₄ k.1 t ^ 2)
            + ENNReal.ofReal (Volterra.Resolvent.wAbs P u₅ k.1 t ^ 2)) :=
        ENNReal.tsum_mul_left
    _ = 5 * (rhoPtSq P u₁ t + rhoPtSq P u₂ t + rhoPtSq P u₃ t + rhoPtSq P u₄ t
          + rhoPtSq P u₅ t) := by
        congr 1
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add]
        rfl

end

end Limit

end LandauDamping
