import LandauDamping.Limit.Existence.Gevrey.Terms
import LandauDamping.Limit.Forcing.QuadRhs
import LandauDamping.Limit.GlobalData.Background
import LandauDamping.Limit.GlobalData.QuadPairingSameExponent

/-!
# P23 Layer J item J2(b) — `(E)`'s forcing slot, discharged at the constructed solution

`Limit.energy_inequality_of_solution` (`LandauDamping.GlobalData09.energy`) takes its forcing as a
slot `hG`:

    Re Σ_{|α| ≤ ⌊m⌋} ⟪𝖡 f_ε(τ)_α , 𝖡 R_ε(τ, f_ε(τ))_α⟫  ≤  G(τ) ,   τ ≥ 0 ,

and `Limit.re_pairing_regProfileRhs_le_forcingGQ` discharges it at `G := Limit.forcingGQ …`
**given two `Limit.PairingSplit` licences** — one for the background row `Limit.regBg`, one for the
quadratic row `Limit.regQuadMoment`. This module supplies both at a `Limit.RegProfileSolution` and
composes them, so that `GlobalData09.G` can be pinned at `forcingGQ`
(`DEC-P22-quadratic-forcing-constants`).

## The two splits come from different places, and that is the content

* **The background row** goes through `Limit.pairingSplit_gevreyMul_of_gevBound_sameExponent`: a `PairingSplit`
  is free between two Gevrey-bounded, fibrewise-measurable data, and `Limit.gevBound_regBg` bounds
  `regBg` off the solution's *polynomial* envelope together with the fixed equilibrium's gradient
  envelope (`Limit.gevBound_gradVCoeff_total` at `GD.hf0gev`). Its radius is chosen as
  `LandauDamping.lam P t`, admissible because `lam P t < P.lam1` on the forward half-line; the
  solution's own radius is whatever `hgevA` produces, and the two need not agree —
  `pairingSplit_gevreyMul_of_gevBound_sameExponent` takes one radius per slot.
* **The quadratic row is already a licence field.** `Limit.RegQuadLicence.hSplitO` is the split of
  the *outer* `S_ε` Leibniz expansion, one summand at a time, and `Limit.regQuadMoment` is by
  definition that expansion's sum (`Limit.sepsMoment_eq_finsetSum_term`), so
  `Limit.PairingSplit.finsetSum` assembles it after `Limit.gevreyMul_finsetSum` distributes the
  weight. **No new estimate and no measurability of `regQuadMoment` is needed** — which matters,
  because the fibrewise measurability of that object costs the whole `Limit.ClosureTable` chain.

⚠ `hf0meas` — the fibrewise measurability of *every* equilibrium moment — appears here as a
hypothesis. It is one of the four undischargeable licences GATE P23-B carries on the headline
(`MATH-P22-equilibrium-fibre-measurability`): `Limit.EquilibriumClass.hf0meas` supplies it at
`β = 0` only, and no bridge from `Limit.IsVelocityMomentFamily` to fibrewise measurability exists
in either repository.

## Interval and regime

`Set.Ici (0 : ℝ)` and the truncated range `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`, which are the
structure's own; every `d`, every `0 < ε`, `ass:P00-potential` at `0 < C_W` and `γ_W ≥ 1`.

## Source

`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, `eq:P09-E` (`:401`, the `\tag{E}`
equation inside the standing assumption) — the inequality whose forcing this is.

## Main theorems

* `pairingSplit_gevreyMul_regQuadMoment` — the quadratic row's split, off `RegQuadLicence.hSplitO`.
* `pairingSplit_gevreyMul_regBg_of_solution` — the background row's split.
* `hG_of_solution` — J2(b): `(E)`'s forcing slot at `G := Limit.forcingGQ …`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The quadratic row -/

/-- **The quadratic row's slot split is a licence field, not an estimate.**

`Limit.regQuadMoment ε W t a α` is by definition `Limit.sepsMoment` of the sheared family, i.e. the
`Finset.Iic α` sum of `Limit.sepsMomentTerm`s (`Limit.sepsMoment_eq_finsetSum_term`, `rfl`), and
`Limit.RegQuadLicence.hSplitO` is exactly the split of one such summand against the weighted datum.
`Limit.gevreyMul_finsetSum` moves the weight inside and `Limit.PairingSplit.finsetSum` adds the
splits up.

Interval and regime: every real `t`, every `d`, `P`, `ε`, `W`; the truncated range.

Faithfulness: exact (helper; no source label). -/
theorem pairingSplit_gevreyMul_regQuadMoment (P : LDParameters d) {ε : ℝ}
    (W : LatticeVec d → ℂ) (t : ℝ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hL : RegQuadLicence P ε W t a) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    PairingSplit (gevreyMul P t (P.sigma + 1) (a α))
      (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t a α)) := by
  classical
  have hexp : regQuadMoment ε W t a α
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) => ∑ γ ∈ Finset.Iic α,
          sepsMomentTerm ε α γ
            (shearDot t (fieldCoeff ε W (a 0) t) (dtMoment t (sepsMoment ε a) (α - γ))) k η := by
    rw [regQuadMoment]
    exact sepsMoment_eq_finsetSum_term ε _ α
  rw [hexp, gevreyMul_finsetSum]
  exact PairingSplit.finsetSum (Finset.Iic α) _ _ fun γ hγ => hL.hSplitO α hα γ hγ

/-! ## The background row -/

/-- **The background row's slot split**, at a `Limit.RegProfileSolution`.

Both slots are Gevrey-bounded and fibrewise measurable, which is all
`Limit.pairingSplit_gevreyMul_of_gevBound_sameExponent` asks — plus, at the single exponent `P.s`,
a **radius gap** over the weight's own radius `λ(t)` in each slot (`MATH-MAIN-same-exponent`; the
exponent gap the pinned form spent is gone). The first slot's gap is the hypothesis `hlam1`, which
`Limit.gevWindowRadius P` supplies; the second slot's is built here at
`λ₂ = (λ(t) + λ₁)/2`, free because `Limit.gevBound_gradVCoeff_total` admits **every** radius below
`P.lam1` and `λ(t) < λ₁` at `t ≥ 0`.

Interval and regime: `0 ≤ t` (through `LandauDamping.lam_lt_lam1`), the truncated range; every
`d`, `0 < ε`, `0 ≤ q₀`, `0 < C_W`, `γ ≥ 1`.

Faithfulness: exact (helper; no source label). -/
theorem pairingSplit_gevreyMul_regBg_of_solution (P : LDParameters d) {ε q0 C_W gamma Gf0 Gin : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) {W : LatticeVec d → ℂ}
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0hom : ∀ (β : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β k η = 0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ)
    (S : RegProfileSolution P ε W) {Sb : ℝ → ℝ}
    (henv : ∀ t : ℝ, EnvBound q0 (Sb t) (S.a t 0))
    {t : ℝ} (ht : 0 ≤ t) {lam1 G1 : ℝ} (hlam1 : lam P t < lam1)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m))
    (hgevA : GevBound lam1 P.s G1 (S.a t α)) :
    PairingSplit (gevreyMul P t (P.sigma + 1) (S.a t α))
      (gevreyMul P t (P.sigma + 1) (regBg ε W t (S.a t 0) (gradVCoeff f0 α))) := by
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hlampos : (0 : ℝ) < lam P t := lam_pos P t
  have hlamlt : lam P t < P.lam1 := lam_lt_lam1 P ht
  -- the background slot's own radius, strictly above the weight's `λ(t)` and strictly below `λ₁`:
  -- `gevBound_gradVCoeff_total` admits every radius below `λ₁`, so this gap is free
  set lam2 : ℝ := (lam P t + P.lam1) / 2 with hlam2def
  have hgap2 : lam P t < lam2 := by rw [hlam2def]; linarith
  have hlt2 : lam2 < P.lam1 := by rw [hlam2def]; linarith
  have hg : ∀ j : Fin d,
      GevBound lam2 P.s (gevGradConst P.s P.lam1 lam2 (∑ i, α i) Gf0)
        (gradVCoeff f0 α j) := fun j => gevBound_gradVCoeff_total GD hlt2 hα j
  have hbg : GevBound lam2 P.s
      (shearEnvGevConst d hε lam2 P.s |t|
        * (C_W * Sb t * gevGradConst P.s P.lam1 lam2 (∑ i, α i) Gf0))
      (regBg ε W t (S.a t 0) (gradVCoeff f0 α)) :=
    gevBound_regBg hε hs0.le (s_le_one P) (by linarith) hq0 le_rfl hCW hgam W hW (henv t)
      (gradVCoeff f0 α) hg
  exact pairingSplit_gevreyMul_of_gevBound_sameExponent P t (P.sigma + 1) hlam1 hgap2 hgevA hbg
    (fun k => aestronglyMeasurable_fibre_of_coeffMeasure (S.hmeas t α) k)
    (fun k => aestronglyMeasurable_fibre_of_coeffMeasure
      (aestronglyMeasurable_regBg ε W t (S.a t 0) hf0hom hf0meas α) k)

/-! ## J2(b) — the forcing slot -/

/-- **P23 item J2(b) — `eq:P09-E`'s forcing slot at the constructed solution.**

    Re Σ_{|α| ≤ ⌊m⌋} ⟪𝖡 f_ε(τ)_α , 𝖡 R_ε(τ, f_ε(τ))_α⟫  ≤  G^Q(τ) ,   τ ≥ 0 ,

with `G^Q = Limit.forcingGQ P ε W (fun s α => regBg ε W s (S.a s 0) (gradVCoeff S.f0 α)) S.a` — the
pinning `Limit.re_pairing_regProfileRhs_le_forcingGQ`'s conclusion forces, and the one
`DEC-P22-quadratic-forcing-constants` records for `GlobalData09.G`.

`Limit.energy_inequality_of_solution` is **not** edited: this is its `hG` hypothesis, discharged.

Interval and regime: `Set.Ici (0 : ℝ)`, the truncated range `multiIndexLeDeg d ⌊P.m⌋`; every `d`,
`0 < ε`, `0 ≤ q₀`, `ass:P00-potential` at `0 < C_W`, `γ_W ≥ 1`.

Faithfulness: exact — `eq:P09-E`'s slot, at `eq:reg-profile`'s own nonlinearity, with the two
`PairingSplit` licences discharged rather than assumed. -/
theorem hG_of_solution (P : LDParameters d) {ε q0 C_W gamma Gf0 Gin : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) {W : LatticeVec d → ℂ}
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (GD : GevData d P Gf0 Gin f0 f_in)
    (hf0hom : ∀ (β : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β k η = 0)
    (hf0meas : ∀ β : Fin d → ℕ, Measurable fun ξ : EuclideanSpace ℝ (Fin d) => f0 β 0 ξ)
    (S : RegProfileSolution P ε W) (hSf0 : S.f0 = f0) {Sb : ℝ → ℝ}
    (henv : ∀ t : ℝ, EnvBound q0 (Sb t) (S.a t 0))
    (hgevA : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∃ lam' G : ℝ, lam P τ < lam' ∧ GevBound lam' P.s G (S.a τ α))
    (hLic : ∀ τ ∈ Set.Ici (0 : ℝ), RegQuadLicence P ε W τ (S.a τ)) :
    ∀ τ ∈ Set.Ici (0 : ℝ),
      (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          coeffPairing (gevreyMul P τ (P.sigma + 1) (S.a τ α))
            (gevreyMul P τ (P.sigma + 1) (regProfileRhs ε W S.f0 τ (S.a τ) α))).re
        ≤ forcingGQ P ε W (fun s α => regBg ε W s (S.a s 0) (gradVCoeff S.f0 α)) S.a τ := by
  intro τ hτ
  have hτ0 : (0 : ℝ) ≤ τ := hτ
  rw [hSf0]
  refine re_pairing_regProfileRhs_le_forcingGQ P ε W f0 S.a τ (fun α hα => ?_)
    (fun α hα => pairingSplit_gevreyMul_regQuadMoment P W τ (S.a τ) (hLic τ hτ) hα)
  obtain ⟨lam', G', hlam', hgb⟩ := hgevA τ hτ α hα
  exact pairingSplit_gevreyMul_regBg_of_solution P hε hq0 hCW hgam hW GD hf0hom hf0meas S henv
    hτ0 hlam' hα hgb

end

end Limit

end LandauDamping
