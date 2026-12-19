import LandauDamping.Limit.GlobalData.Envelope
import LandauDamping.Limit.GlobalData.ModulusSameExponent
import LandauDamping.Limit.GlobalData.GevWindow

/-!
# P23 Layer J item J1 — the three transcription fields of the `GlobalData` assembly

Blueprint item J1 of `_formalization/p23_globaldata_assembly.blueprint.md` §4. Three small facts
that the assembly needs and that no landed declaration supplies, all of them consequences of data
the assembly already carries:

* **J1(b)** — `GlobalData13.hW'`, one of the two shapes in which `thm:P13-main` uses
  `ass:P00-potential`'s decay `|Ŵ(k)| ≤ C_W|k|^{-1-γ_W}`. The single hypothesis
  `‖W k‖ ≤ C_W·latticeNorm k ^ (-(1+γ))` that every existence-side theorem carries yields it at
  `C_W' := C_W`, using only `1 ≤ γ` and `1 ≤ latticeNorm l` off the zero mode
  (`Limit.one_le_latticeNorm`).
* **J1(c)** — `GlobalDataEner.hfin`, the finiteness of the weighted square at the **`t = 0`**
  Gevrey radius `lam P 0`.

⚠ **J1(a) is not here: it was already landed.** The blueprint prices `GlobalData13.hW`
(`latticeNorm l · ‖W l‖ ≤ C_W`) at ~25 lines; `Limit.latticeNorm_mul_norm_W_le`
(`Limit/Existence/Envelope.lean`) is exactly that statement and has been in the tree since the
existence layer. The assembly cites it directly.

⚠ **J1(c) does not follow from `GlobalData13.hfinA`, and the umbrella blueprint's monotonicity step
runs the wrong way** (`DEBT-P23-enermodulus-hfin-direction`). `hfinA` supplies finiteness at the
weight radius `lam P tau`, `LandauDamping.lam` is antitone on the half-line
(`LandauDamping.antitone_lam`), so `lam P tau ≤ lam P 0` and the radius asked for carries the
*larger* weight; a finiteness statement does not transfer up a weight. The correct supplier is
`Limit.weightedCoeffSq_ne_top_of_gevBound_sameExponent`, whose weight radius is admissible because
the envelope's radius `Limit.gevWindowRadius P` strictly exceeds it — a **radius** gap, at the
single Gevrey exponent `P.s`.

⚠ **J1(d) is not here.** The blueprint's fourth transcription, `GlobalData13.hinit`, is
`congrArg mixedCoeffUncurry` of the datum pinning and is already discharged inside
`Limit.globalData13_of_solution` (`Limit/GlobalData/Data13.lean`).

## Interval and regime

`Set.Ici (0 : ℝ)` for J1(c) and the truncated range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`; the
punctured lattice `l ≠ 0` for J1(a)/(b), at `1 ≤ γ` and `0 ≤ C_W`. Every `d`, every `ε`, every `W`.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `ass:P00-potential` (`:120`,
`eq:P00-potential-decay` at `:122`) for J1(a)/(b);
`IntakeTex/P14_global_bootstrap_closure_pedantic.tex`, `lem:P14-pointwise-cont` (`:532`), whose
standing data `LandauDamping.GlobalDataEner` transcribes, for J1(c).

## Main theorems

* `norm_W_le_rpow_neg_two` — J1(b), `GlobalData13.hW'` at `C_W' := C_W`.
* `hfin_of_solution` — J1(c), `GlobalDataEner.hfin` at the constructed solution.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## J1(b) — `ass:P00-potential` at the exponent `−2` -/

/-- **P23 item J1(b) — `GlobalData13.hW'` at `C_W' := C_W`.**

    ‖W l‖ ≤ C_W · latticeNorm l ^ (-2)   for every l ≠ 0 .

`-(1+γ) ≤ -2` is `1 ≤ γ`, and `Real.rpow_le_rpow_of_exponent_le` at base `1 ≤ latticeNorm l`
raises the exponent. This is what pins the bundle's fourth constant slot to `C_W` rather than
leaving it free.

Interval and regime: the punctured lattice, `0 ≤ C_W`, `1 ≤ γ`. Every `d`, every `W`.

Faithfulness: exact — `eq:P00-potential-decay` coarsened to the exponent `−2` that
`GlobalData13.hW'` states, which is the source's own Coulomb reading. -/
theorem norm_W_le_rpow_neg_two {C_W gamma : ℝ} (hCW : 0 ≤ C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma))) :
    ∀ l : LatticeVec d, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-2 : ℝ) := by
  intro l hl
  have h1 : (1 : ℝ) ≤ latticeNorm l := one_le_latticeNorm hl
  have hexp : latticeNorm l ^ (-(1 + gamma)) ≤ latticeNorm l ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  exact le_trans (hW l hl) (mul_le_mul_of_nonneg_left hexp hCW)

/-! ## J1(c) — `GlobalDataEner.hfin` at the base-time radius -/

/-- **P23 item J1(c) — `LandauDamping.GlobalDataEner.hfin` at the constructed solution.**

    weightedCoeffSq (sobolevGevreyWeight (σ+1) (lam P 0) P.s) (𝖡 f_ε(t)_α) ≠ ⊤ ,   t ≥ 0 .

⚠ **Not `GlobalData13.hfinA` transported.** `hfinA` gives the same finiteness at the *moving*
radius `lam P tau`, and `LandauDamping.lam` is antitone, so `lam P tau ≤ lam P 0` and the weight
asked for here is the larger one; finiteness does not transfer up a weight
(`DEBT-P23-enermodulus-hfin-direction`, filed against the umbrella blueprint's own table). The
route taken instead spends the *Gevrey* envelope, at the **same** exponent `P.s` as the Sobolev
weight and against a strictly larger **radius** — `lam P 0 < lam'`, which
`Limit.gevWindow_of_solution` supplies at `Limit.gevWindowRadius P`. That radius gap is what
`Limit.weightedCoeffSq_ne_top_of_gevBound_sameExponent` spends; the exponent gap the pinned
`Limit.weightedCoeffSq_ne_top_of_gevBound_order` used is gone with `MATH-MAIN-same-exponent`.

`hgev` is the window-uniform envelope `Limit.gevWindow_of_solution` supplies; it is read here at
the single window `Set.Icc 0 t`, so a per-time envelope would do equally well.

Interval and regime: `Set.Ici (0 : ℝ)`, the truncated range `multiIndexLeDeg d ⌊P.m⌋`, at the
energy Sobolev order `P.sigma + 1` and the base-time radius `lam P 0`. Every `d`, `ε`, `W`.

Faithfulness: exact — `GlobalDataEner.hfin` character for character. -/
theorem hfin_of_solution (P : LDParameters d) {ε : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s)
        (mixedCoeffUncurry (S.a t α)) ≠ ⊤ := by
  intro t ht α hα
  obtain ⟨lam', G, hlam', hb⟩ := hgev t
  exact weightedCoeffSq_ne_top_of_gevBound_sameExponent P hlam' (hb t ⟨ht, le_rfl⟩ α hα)

end

end Limit

end LandauDamping
