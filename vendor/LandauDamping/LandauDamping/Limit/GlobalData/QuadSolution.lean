import LandauDamping.Limit.GlobalData.QuadEst
import LandauDamping.Limit.GlobalData.Solution

/-!
# P22 moment-cancellation Layer E, part 7 — the two bundles at a constructed solution

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §7, item E5. This module is what
the register entry `MATH-P22-quad-pairing-licences` names as its trigger.)

`Limit.regQuadLicence_of_gevBound` and `Limit.quadEstLicence_of_gevBound` discharge the two licence
bundles at an *arbitrary* moment family carrying the four inputs. This module reads those inputs off
a genuine `Limit.RegProfileSolution` and quantifies over `Set.Ici (0 : ℝ)`, which is the interval
every consumer downstream (`Limit.forcingPreQ_of_solution`,
`Limit.energy_inequality_of_solution`) uses.

## Where each input comes from

* **polynomial order-`0` envelope on the whole family** —
  `Limit.exists_regProfileSolution_globalData13_unconditional`'s third conclusion, at
  `EnvBound.mono_order`.
* **Gevrey envelope on the truncated range** — its *eighth* conclusion, the per-`(τ, α)` envelope
  at `Limit.gevUpgradeRadius` (`DEC-P22-layerA-gevrey-constant-graded`: the constant is `τ`-graded
  and no uniform one exists). ⚠ Read **only** by `quadEstLicence_of_solution`, and there only by
  `Limit.QuadEstLicence`'s two finiteness fields; it is stated at the single exponent `P.s` with a
  radius strictly above `lam P τ` (`MATH-MAIN-same-exponent`). `regQuadLicence_of_solution` needs
  no Gevrey hypothesis on the raw family at all.
* **fibrewise measurability** — `Limit.RegProfileSolution.hmeas`, through
  `Limit.aestronglyMeasurable_fibre_of_coeffMeasure`: the solution states it on `coeffMeasure` and
  every licence reads it on the velocity fibre.
* **`ass:P08-R` square-summability** — hypothesis, as everywhere in `Limit/Forcing/`.
* **`MATH-P08-Wreal` conjugate symmetry** — hypothesis `hconj`, or `Limit.fieldCoeff_conj` from
  `hWconj` and the reflection symmetry of the order-`0` field.

The last two are *pre-existing* registered licences of this project, not new debt: `hρ` is a
hypothesis of `Limit.forcingPre_of_solution` and of `Limit.forcingPreQ_of_solution` already, and
`hconj` is `MATH-P08-Wreal` / `MATH-P08-conjsym-open`.

## Interval and regime

`Set.Ici (0 : ℝ)` — but only because the hypotheses are stated there; the single-time content
(`Limit.regQuadLicence_of_gevBound`) holds at **every** real `t`. Every `d`, `P`, `ε > 0`, and
`ass:P00-potential` at `0 < C_W`, `γ_W ≥ 1`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `prop:P08-decomp` and `lem:P08-V` /
`lem:P08-S` — their standing analytic assumptions, discharged. No displayed equation corresponds to
a declaration here.

## Main declarations

* `regQuadLicence_of_solution` -- `Limit.RegQuadLicence` at a `Limit.RegProfileSolution`.
* `quadEstLicence_of_solution` -- `Limit.QuadEstLicence` at the same.
* `regQuadLicence_of_solution_of_conj` -- the same with `hconj` supplied from `ass:P08-W`'s
  reflection symmetry rather than assumed at the field.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The two bundles, at a solution -/

/-- **`Limit.RegQuadLicence` at a constructed `Limit.RegProfileSolution`** — the declaration whose
landing closes `MATH-P22-quad-pairing-licences`.

`Limit.re_coeffPairing_regQuadMoment_decomp` (`eq:P08-decomp`) is thereby a statement about a
solution, not only about a vanishing field.

Interval and regime: `Set.Ici (0 : ℝ)`, the truncated multi-index range, every `d`, `P`, `ε > 0`,
`ass:P00-potential` at `0 < C_W` and `γ_W ≥ 1`.

Faithfulness: exact — the five fields are discharged, not assumed, at the family P22 Layer A
constructs. -/
theorem regQuadLicence_of_solution (P : LDParameters d) {ε C_W gamma : ℝ} (hε : 0 < ε)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) {W : LatticeVec d → ℂ}
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (S : RegProfileSolution P ε W) {q0 : ℝ} (hq0 : 0 ≤ q0) {Sb : ℝ → (Fin d → ℕ) → ℝ}
    (henv : ∀ (τ : ℝ) (β : Fin d → ℕ), EnvBound q0 (Sb τ β) (S.a τ β))
    (hρ : ∀ τ ∈ Set.Ici (0 : ℝ),
      Summable fun l : {l : LatticeVec d // l ≠ 0} =>
        densityWeighted P (Jeps ε (S.a τ 0)) τ l.1 ^ 2)
    (hconj : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ (l : LatticeVec d) (j : Fin d),
      fieldCoeff ε W (S.a τ 0) τ (-l) j
        = (starRingEnd ℂ) (fieldCoeff ε W (S.a τ 0) τ l j)) :
    ∀ τ ∈ Set.Ici (0 : ℝ), RegQuadLicence P ε W τ (S.a τ) := by
  intro τ hτ
  exact regQuadLicence_of_gevBound P hε hCW hgam W hW τ (S.a τ)
    (fun β => (henv τ β).mono_order hq0)
    (fun β k => aestronglyMeasurable_fibre_of_coeffMeasure (S.hmeas τ β) k)
    (hρ τ hτ) (hconj τ hτ)

/-- **`Limit.QuadEstLicence` at a constructed `Limit.RegProfileSolution`.**

The estimate half; together with `regQuadLicence_of_solution` it makes
`Limit.sum_abs_re_pairing_regQuadMoment_le` (`eq:P08-main` at the true nonlinearity) a theorem about
the constructed solution. **`hconj` does not appear** — the estimates carry no cancellation clause.

Interval and regime: as `regQuadLicence_of_solution`.

Faithfulness: exact. -/
theorem quadEstLicence_of_solution (P : LDParameters d) {ε C_W gamma : ℝ} (hε : 0 < ε)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) {W : LatticeVec d → ℂ}
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (S : RegProfileSolution P ε W) {q0 : ℝ} (hq0 : 0 ≤ q0) {Sb : ℝ → (Fin d → ℕ) → ℝ}
    (henv : ∀ (τ : ℝ) (β : Fin d → ℕ), EnvBound q0 (Sb τ β) (S.a τ β))
    (hgev : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∃ lam' G : ℝ, lam P τ < lam' ∧ GevBound lam' P.s G (S.a τ α))
    (hρ : ∀ τ ∈ Set.Ici (0 : ℝ),
      Summable fun l : {l : LatticeVec d // l ≠ 0} =>
        densityWeighted P (Jeps ε (S.a τ 0)) τ l.1 ^ 2) :
    ∀ τ ∈ Set.Ici (0 : ℝ), QuadEstLicence P ε W τ (S.a τ) := by
  intro τ hτ
  exact quadEstLicence_of_gevBound P hε hCW hgam W hW τ (S.a τ)
    (fun β => (henv τ β).mono_order hq0) (hgev τ hτ)
    (fun β k => aestronglyMeasurable_fibre_of_coeffMeasure (S.hmeas τ β) k)
    (hρ τ hτ)

/-- **`regQuadLicence_of_solution` with `hconj` supplied rather than assumed at the field.**

`Limit.fieldCoeff_conj` turns `ass:P08-W`'s reflection symmetry of the potential (`hWconj`,
a hypothesis of `Limit.exists_regProfileSolution_globalData13_unconditional` itself) together with
the reflection symmetry of the order-`0` moment (`hcconj`) into the field row's conjugate
symmetry. This form exists so that the two source-level facts are visible where they are spent
rather than restated at the field.

⚠ `hcconj` **is no longer a licence at the constructed solution**: it is clause 12 of
`Limit.exists_regProfileSolution_globalData13_unconditional`, propagated from the datum by ODE
uniqueness, and `Limit.exists_globalData_of_classes` feeds it from there. The hypothesis is kept on
this generic helper because the helper is stated at an arbitrary `Limit.RegProfileSolution`. Its
earlier attribution to `MATH-P08-conjsym-open` was too pessimistic — that entry is the *equivalence*
"real a.e. ⟺ conjugate-symmetric transform", not bare symmetry of one constructed object — and that
entry itself stands.

Interval and regime: as `regQuadLicence_of_solution`. Faithfulness: exact. -/
theorem regQuadLicence_of_solution_of_conj (P : LDParameters d) {ε C_W gamma : ℝ} (hε : 0 < ε)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) {W : LatticeVec d → ℂ}
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (S : RegProfileSolution P ε W) {q0 : ℝ} (hq0 : 0 ≤ q0) {Sb : ℝ → (Fin d → ℕ) → ℝ}
    (henv : ∀ (τ : ℝ) (β : Fin d → ℕ), EnvBound q0 (Sb τ β) (S.a τ β))
    (hρ : ∀ τ ∈ Set.Ici (0 : ℝ),
      Summable fun l : {l : LatticeVec d // l ≠ 0} =>
        densityWeighted P (Jeps ε (S.a τ 0)) τ l.1 ^ 2)
    (hcconj : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      S.a τ 0 (-k) (-η) = (starRingEnd ℂ) (S.a τ 0 k η)) :
    ∀ τ ∈ Set.Ici (0 : ℝ), RegQuadLicence P ε W τ (S.a τ) := by
  refine regQuadLicence_of_solution P hε hCW hgam hW S hq0 henv hρ fun τ hτ l j => ?_
  exact fieldCoeff_conj ε W (S.a τ 0) hWconj (hcconj τ hτ) τ l j

end

end Limit

end LandauDamping
