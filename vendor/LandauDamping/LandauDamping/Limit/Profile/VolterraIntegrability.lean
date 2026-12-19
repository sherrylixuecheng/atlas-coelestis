import LandauDamping.Limit.Profile.VolterraIntegrability.Clauses
import LandauDamping.Limit.Profile.Volterra

/-!
# P22 Layer E item E3 — `volterra_hprofile_of_solution`'s eight analytic licences, discharged

`Limit.volterra_hprofile_of_solution` (`Limit/Profile/Volterra.lean`) proves `eq:P11-Hdef-flat`
for a `Limit.RegProfileSolution` **from eight named integrability hypotheses**: `hint`, `hi1`,
`hi2`, `hFubini`, `hbgξ`, `hnlξ`, `hbgt`, `hnlt`. This module discharges all eight at once, from
the barrier data the constructed solution actually carries, and then composes them to obtain that
theorem's conclusion with `hf0hat` as its only remaining named hypothesis.

## What the discharge costs

Three inputs, and nothing else:

1. **the pointwise envelope** `Limit.EnvBound q0 (S s) (A(s))` at `q0 > d`, at every time, with a
   budget that is bounded on compact time windows (`hSloc`) — this is exactly what
   `Limit.exists_globalData_of_barrierHi_unconditional`'s barrier produces, whose constant is
   graded by the horizon `⌈|t|⌉`, so no single constant serves all of `ℝ` and none is asked for;
2. **the equilibrium's envelope one order higher**, `EnvBound (q0+1) S_{f⁰} (f̂⁰_0)` — literally
   `Limit.MomentData.hf0env` at `α = 0`, plus continuity of its velocity fibre;
3. **joint continuity of the solution's fibres**, `Continuous fun (s, η) ↦ A(s)(m, η)` — the
   statement blueprint item E6 (`Limit.continuous_solution_in_time`) is there to produce.

⚠ **Deviation from the blueprint's dependency list, disclosed.** P22's blueprint lists E3's deps
as `[A3, C1, Gaussian integrability, finite_support_Pieps, Integrable.prod_mul]` and does **not**
list E6. That list is short by one: `hbgt`/`hnlt`/`hFubini`/`hint` are statements about *time*
regularity of an integrand in which `s` moves the Gaussian's centre, the sheared lattice argument
**and** the field, and no amount of fibrewise data supplies it. Rather than assert it, this module
takes it as the named hypothesis `hcont`, in exactly E6's shape, so that E6 discharges it verbatim
when it lands. (`DEC-P22-volterra-integrability-needs-E6`.) Two smaller blueprint defects are
recorded in the same entry: the Mathlib name is `Integrable.mul_prod`, not `Integrable.prod_mul`,
and the equilibrium fibre needs continuity (`hf0cont`), which `RegProfileSolution` does not carry
but `MomentData.hf0sm` supplies.

## Interval and regime

`0 ≤ t`, every mode `k`, every `0 < ε`, every `q0 > d`, every kernel symbol `W` obeying
`ass:P00-potential` with `C_W > 0` and `γ ≥ 1`. Every `d`. The two fibre clauses `hbgξ`/`hnlξ` are
proved at **every** real time, as the landed signature asks; only the four window clauses see
`[0, t]`.

## Source

`IntakeTex/P11_*`: the `hprofile` slot of `LandauDamping.Density.volterra_flat`, i.e.
`eq:P11-Hdef-flat`. This module states no new mathematics of the source's own and carries no
source label; its content is the analytic licence of the landed statement it feeds.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- **P22 item E3 — the eight analytic licences of `Limit.volterra_hprofile_of_solution`,
discharged at a `Limit.RegProfileSolution` carrying the barrier envelope.**

The conjuncts are in the landed theorem's own order: `hint`, `hi1`, `hi2`, `hFubini`, `hbgξ`,
`hnlξ`, `hbgt`, `hnlt`.

Each is one of two engines applied to one of two bounds:
`Limit.integrable_thetaepsHeat_shift_mul` (fibre) and `Limit.integrable_prod_thetaepsHeat_mul`
(Fubini), against `Limit.norm_regBg_le_envBound` and `Limit.norm_regQuad_le_envBound`. The two
time clauses are the Fubini clause's own partial integrals
(`MeasureTheory.Integrable.integral_prod_right`), and `hi2` is the other partial integral
(`MeasureTheory.Integrable.integral_prod_left`) with the Gaussian pulled back out.

Faithfulness: exact — the conclusion is the landed hypothesis list verbatim, no clause weakened.
See the module docstring for the disclosed `hcont`/`hf0cont` dependency. -/
theorem volterra_integrability_of_solution {P : LDParameters d} {ε q0 C_W gamma : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (D : RegProfileSolution P ε W) {S : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (S s) (D.a s 0))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => D.a p.1 0 m p.2)
    {Sf0 : ℝ} (hf0env : EnvBound (q0 + 1) Sf0 (D.f0 0))
    (hf0cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => D.f0 0 0 ξ)
    {t : ℝ} (ht : 0 ≤ t) (k : LatticeVec d) :
    (∀ ξ : EuclideanSpace ℝ (Fin d), IntervalIntegrable
      (fun s => regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
        + regQuad ε W s (D.a s 0) k ξ) volume 0 t)
    ∧ Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * D.a 0 0 k ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
    ∧ Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * ∫ s in Set.Ioc (0 : ℝ) t,
              (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                + regQuad ε W s (D.a s 0) k ξ))
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
    ∧ Integrable (Function.uncurry
        (fun (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) =>
          (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
            * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
                + regQuad ε W s (D.a s 0) k ξ)))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
          ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t)))
    ∧ (∀ s : ℝ, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    ∧ (∀ s : ℝ, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * regQuad ε W s (D.a s 0) k ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    ∧ IntervalIntegrable (fun s => (Pieps ε k : ℂ)
        * ∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
              * regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ) volume 0 t
    ∧ IntervalIntegrable (fun s => (Pieps ε k : ℂ)
        * ∫ ξ : EuclideanSpace ℝ (Fin d),
            (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
              * regQuad ε W s (D.a s 0) k ξ) volume 0 t := by
  classical
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hSf00 : (0 : ℝ) ≤ Sf0 := hf0env.nonneg
  obtain ⟨M, hM⟩ := hSloc t
  -- the two terms, jointly continuous in `(s, ξ)`
  have hcbg : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      regBg ε W p.1 (D.a p.1 0) (gradVCoeff D.f0 0) k p.2 :=
    continuous_regBg_of_envBound (A := fun s => D.a s 0) hε hd W henv hSloc hcont
      D.hf0hom hf0cont k
  have hcnl : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      regQuad ε W p.1 (D.a p.1 0) k p.2 :=
    continuous_regQuad_of_envBound (A := fun s => D.a s 0) hε hd W henv hSloc hcont k
  -- the two pointwise bounds, at every time
  have hbbg : ∀ (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)),
      ‖regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ‖ ≤ volterraBgBound d C_W (S s) Sf0 :=
    fun s ξ => norm_regBg_le_envBound hε hq0 hCW hgam W hW (henv s) D.hf0hom hf0env s k ξ
  have hbnl : ∀ (s : ℝ) (ξ : EuclideanSpace ℝ (Fin d)),
      ‖regQuad ε W s (D.a s 0) k ξ‖ ≤ volterraNlBound d hε C_W (S s) s :=
    fun s ξ => norm_regQuad_le_envBound hε hq0 hCW hgam W hW (henv s) s k ξ
  -- the window constants
  have hwin : ∀ s ∈ Set.Ioc (0 : ℝ) t, S s ≤ M := by
    intro s hs
    exact hM s (by rw [abs_of_pos hs.1]; exact hs.2)
  have hwbg : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ‖ ≤ volterraBgBound d C_W M Sf0 := by
    intro s hs ξ
    exact le_trans (hbbg s ξ) (volterraBgBound_le hCW.le hSf00 (hwin s hs))
  have hwnl : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖regQuad ε W s (D.a s 0) k ξ‖ ≤ volterraNlBound d hε C_W M t := by
    intro s hs ξ
    refine le_trans (hbnl s ξ) (volterraNlBound_le hε hCW.le (henv s).nonneg (hwin s hs) ?_)
    rw [abs_of_pos hs.1, abs_of_nonneg ht]
    exact hs.2
  -- the three product-integrability facts
  have hprodbg : Integrable (Function.uncurry
      (fun (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) =>
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))) :=
    integrable_prod_thetaepsHeat_mul hε _ hcbg.measurable (C := volterraBgBound d C_W M Sf0) hwbg
  have hprodnl : Integrable (Function.uncurry
      (fun (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) =>
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ) * regQuad ε W s (D.a s 0) k ξ))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))) :=
    integrable_prod_thetaepsHeat_mul hε _ hcnl.measurable (C := volterraNlBound d hε C_W M t) hwnl
  have hprodsum : Integrable (Function.uncurry
      (fun (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) =>
        (thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℂ)
          * (regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
              + regQuad ε W s (D.a s 0) k ξ)))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))) := by
    refine integrable_prod_thetaepsHeat_mul hε _ (hcbg.add hcnl).measurable
      (C := volterraBgBound d C_W M Sf0 + volterraNlBound d hε C_W M t) ?_
    intro s hs ξ
    exact le_trans (norm_add_le _ _) (add_le_add (hwbg s hs ξ) (hwnl s hs ξ))
  -- the two terms on each fibre. ⚠ Every specialization of a joint continuity statement below
  -- is written as a **two-step** `have` (build the composite first, `exact` it second). Writing
  -- `hcbg.comp (…)` against the fibre's expected type makes the elaborator solve the
  -- flexible-flexible `?g (?f ξ) =?= regBg …`, which it attacks by unfolding `regBg` through
  -- `shearDot`'s `tsum`; measured at P22 E3, that alone exhausts a 10x heartbeat budget.
  have hpairR : ∀ s : ℝ, Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
      ((s, ξ) : ℝ × EuclideanSpace ℝ (Fin d)) := fun s => continuous_const.prodMk continuous_id
  have hpairL : ∀ ξ : EuclideanSpace ℝ (Fin d), Continuous fun s : ℝ =>
      ((s, ξ) : ℝ × EuclideanSpace ℝ (Fin d)) := fun ξ => continuous_id.prodMk continuous_const
  have hfibbg : ∀ s : ℝ, Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
      regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ := by
    intro s
    have h := hcbg.comp (hpairR s)
    exact h
  have hfibnl : ∀ s : ℝ, Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
      regQuad ε W s (D.a s 0) k ξ := by
    intro s
    have h := hcnl.comp (hpairR s)
    exact h
  have htimebg : ∀ ξ : EuclideanSpace ℝ (Fin d), Continuous fun s : ℝ =>
      regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ := by
    intro ξ
    have h := hcbg.comp (hpairL ξ)
    exact h
  have htimenl : ∀ ξ : EuclideanSpace ℝ (Fin d), Continuous fun s : ℝ =>
      regQuad ε W s (D.a s 0) k ξ := by
    intro ξ
    have h := hcnl.comp (hpairL ξ)
    exact h
  refine ⟨?_, ?_, ?_, hprodsum, ?_, ?_, ?_, ?_⟩
  · -- `hint`: the sum is continuous in `s` at each fibre
    intro ξ
    exact ((htimebg ξ).add (htimenl ξ)).intervalIntegrable 0 t
  · -- `hi1`
    exact integrable_thetaepsHeat_shift_mul hε _
      (((hcont k).comp (continuous_const.prodMk continuous_id)).measurable)
      (fun ξ => (henv 0).norm_le hq0 k ξ)
  · -- `hi2`: the Fubini clause's `ξ`-side partial integral, Gaussian pulled back out
    refine (hprodsum.integral_prod_left).congr (Filter.Eventually.of_forall fun ξ => ?_)
    exact integral_const_mul (μ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) t))
      ((thetaepsHeat ε (t • latticeToEuclidean k - ξ) : ℝ) : ℂ)
      (fun s => regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ
        + regQuad ε W s (D.a s 0) k ξ)
  · -- `hbgξ`
    intro s
    exact integrable_thetaepsHeat_shift_mul
      (g := fun ξ : EuclideanSpace ℝ (Fin d) => regBg ε W s (D.a s 0) (gradVCoeff D.f0 0) k ξ)
      (C := volterraBgBound d C_W (S s) Sf0) hε _ (hfibbg s).measurable (hbbg s)
  · -- `hnlξ`
    intro s
    exact integrable_thetaepsHeat_shift_mul
      (g := fun ξ : EuclideanSpace ℝ (Fin d) => regQuad ε W s (D.a s 0) k ξ)
      (C := volterraNlBound d hε C_W (S s) s) hε _ (hfibnl s).measurable (hbnl s)
  · -- `hbgt`: the Fubini clause's `s`-side partial integral, times the mode cutoff
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (hprodbg.integral_prod_right).const_mul _
  · -- `hnlt`
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (hprodnl.integral_prod_right).const_mul _

/-- **P22 item E3's deliverable** — `eq:P11-Hdef-flat` at a `Limit.RegProfileSolution` with the
barrier envelope, carrying **no** analytic licence: all eight of
`Limit.volterra_hprofile_of_solution`'s named hypotheses are supplied by
`Limit.volterra_integrability_of_solution`, leaving only `hf0hat`, the equilibrium's naming
equation, which an `Limit.EquilibriumClass` carries as `hf0hat`.

Faithfulness: exact — the conclusion is `Limit.volterra_hprofile_of_solution`'s verbatim. -/
theorem volterra_hprofile_of_solution_of_envBound {P : LDParameters d} {ε q0 C_W gamma : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (D : RegProfileSolution P ε W) {S : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (S s) (D.a s 0))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => D.a p.1 0 m p.2)
    {Sf0 : ℝ} (hf0env : EnvBound (q0 + 1) Sf0 (D.f0 0))
    (hf0cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => D.f0 0 0 ξ)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : ∀ v, f0hat v = D.f0 0 0 v)
    {t : ℝ} (ht : 0 ≤ t) (k : LatticeVec d) :
    densityTrace ε (D.a t 0) t k
      = profileHin ε (D.a 0 0) t k + profileHnl ε W D.a t k
        - ∫ τ in Set.Ioc (0 : ℝ) t, Density.bgTrace ε W f0hat
            (fun s => densityTrace ε (D.a s 0) s) t τ k := by
  obtain ⟨hint, hi1, hi2, hFubini, hbgξ, hnlξ, hbgt, hnlt⟩ :=
    volterra_integrability_of_solution hε hd hCW hgam hW D henv hSloc hcont hf0env hf0cont ht k
  exact volterra_hprofile_of_solution D hf0hat ht k hint hi1 hi2 hFubini hbgξ hnlξ hbgt hnlt

end

end Limit

end LandauDamping
