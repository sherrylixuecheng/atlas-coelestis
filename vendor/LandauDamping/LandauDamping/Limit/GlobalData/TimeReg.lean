import LandauDamping.Limit.Profile.VolterraIntegrability.Continuity
import LandauDamping.Limit.GlobalData.Integrability
import LandauDamping.Limit.GlobalData.Density
import LandauDamping.Limit.Existence.Duhamel
import LandauDamping.Limit.Existence.HiClass

/-!
# P23 Layer H — time regularity of a `Limit.RegProfileSolution`

Blueprint items H1–H4 of `_formalization/p23_globaldata_assembly.blueprint.md` §4. One idea:
**the order-`0` moment field is jointly continuous in `(t, η)`**, and everything the `GlobalData13`
assembly needs about the density in time follows from that one statement.

## Why joint continuity is the whole content (H1)

Separate continuity in `t` and in `η` gives **neither** joint continuity **nor** joint
measurability — a separately continuous function is Borel only by a Baire-class argument Mathlib
does not have. What makes the joint statement true here is a **modulus of continuity in `t` that is
uniform in `η`**, and that modulus has to be *proved*:

* `Limit.RegProfileSolution.heqn` differentiates `t ↦ â_0(t, k, η)` with derivative
  `Limit.regProfileRhs`, whose order-`0` slice is bounded **uniformly in `(k, η)`** —
  `Limit.norm_regBg_le_envBound` and `Limit.norm_regQuad_le_envBound` turn the pointwise envelope
  `Limit.EnvBound q₀ (S t) (S.a t 0)` into the `(k, η)`-free `Limit.volterraBgBound` and
  `Limit.volterraNlBound`, because `⟨k,η⟩^{q₀} ≥ 1` at `q₀ ≥ 0`;
* the budget `S t` is bounded on every compact time window (`hSloc`, which P23 item G2′
  `Limit.envWindow_of_solution` supplies at the constructed solution), and
  `Limit.volterraNlBound` is monotone in `|t|`, so **one** constant `L` serves the whole window;
* the mean value theorem (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `Set.Icc (-T) T`)
  turns that into an `L`-Lipschitz estimate in `t`, with `L` **independent of `η`**.

The `δ/2` argument then closes: the `η`-leg is `hsm` through
`Limit.continuous_of_contDiff_chart`, the `t`-leg is the Lipschitz estimate.

## ⚠ Why `heqnR`, and what it is not

`Limit.RegProfileSolution.heqn` records `eq:reg-profile` **only for `0 ≤ t`**, and no other field
of that structure says anything about `S.a t` at `t < 0`: `hvel` is an algebraic identity satisfied
by the zero family, `hmeas` is measurability, `hf0hom`/`hf0vel` are about the equilibrium. A bundle
whose moment family is arbitrary and bounded on `t < 0` therefore satisfies every hypothesis the
blueprint lists for H1 while failing its conclusion, so the joint statement
`Continuous fun p : ℝ × E => S.a p.1 0 k p.2` is **not** derivable from `RegProfileSolution`
alone. Every theorem in this module that touches the
time variable on all of `ℝ` therefore takes the equation at every real `t` as the named hypothesis

    heqnR : ∀ t k η, HasDerivAt (fun s => S.a s 0 k η) (regProfileRhs ε W S.f0 t (S.a t) 0 k η) t

At `t ≥ 0` this is `RegProfileSolution.heqn` verbatim (`Limit.regProfileRhs_apply` is `rfl`); its
entire content is the extension to `t < 0`. It is **not** an open conditionality: the construction
proves it — `Limit.regProfileSolution_of_glue`'s own `heqn` argument is global in `t`, and the
eleventh conclusion of `Limit.exists_regProfileSolution_globalData13_unconditional` now returns it
instead of discarding it. `DEC-P23-regprofilesolution-heqn-one-sided` records the finding and the
repair.

## What H2/H3 buy, and what they discharge

`Limit.continuous_densityTrace_of_envBound` (P22 Layer E) already does the dominated-convergence
work; it asks for the joint statement and nothing else about the solution. So H2 is H1 fed to it,
and it lands the fact that **four distinct landed binders** take as a hypothesis and no theorem
supplied: `Limit.hI_of_traceRreg`'s `hmeas`, `Limit.measurable_traceRreg`'s `hmeas`,
`Limit.integrable_of_solution_scalars`'s `hrho`, and `GlobalData13.hrhomeas` (P13 H15) at the §3
pinning `rho := fun t k => densityTrace ε (S.a t 0) t k`. All four are the *same* statement,
`Limit.measurable_densityTrace_of_solution`.

H3 upgrades `Limit.measurable_traceRreg` to **continuity**, which is free once one notices that the
mode sum is finite: `Limit.Jeps` carries `Π_ε` as an outer factor, so the summand vanishes off the
`Finset` `Limit.regModes` (P23 item G4's mechanism) and the `tsum` is a `Finset.sum` of continuous
functions. The `Limit.rhoIntegrand` spelling needs no new declaration — the landed
`Limit.measurable_rhoIntegrand_of_solution` takes exactly `measurable_densityTrace_of_solution`.

## H4 — `GlobalData13.hfinRho`

`Limit.ofReal_jbr_rpow_mul_traceRreg_sq_le_rhoIntegrand` (`Limit/GlobalData/Trace.lean`) is one
inequality; the *reverse* needs the mode sum to be finite, which is again G4's finite support. So at
the **regularized** density the two are equal (`rhoIntegrand_eq_ofReal_traceRreg_sq`), and the
window integral is finite for a soft reason: `𝖱 ≤ C_T·𝖤` (`Limit.traceRreg_le_enerFun`), `𝖤` is
continuous on `Set.Ici 0` (`Limit.continuousOn_enerFun_of_solution`), so `⟨t⟩^{2b}(C_T·𝖤)²` attains
a maximum on the compact `Set.Icc 0 T` and a constant has finite lower integral over a bounded
window. **No measurability hypothesis on `rhoIntegrand` is used** — and none is needed, since
`MeasureTheory.lintegral_mono_ae` does not ask for one — which is why H4 is independent of H1/H2
and of `heqnR`.

## Interval and regime

Every `d`, every `0 < ε`; `q₀ ≥ 0` for H1 and `q₀ > d` for H2/H3 (the threshold is spent in
`Limit.continuous_densityTrace_of_envBound`'s fibre majorant, nowhere else); `C_W > 0`, `γ ≥ 1`, a
potential obeying `ass:P00-potential`. H1–H3 hold at **every real time**, with no sign condition;
H4 is stated on the forward window `Set.Ioc 0 T` at `0 ≤ T`, and needs `ε ≤ 1` and
`d < 2⌊P.m⌋` because `Limit.traceRreg_le_enerFun` does. Only the multi-index `α = 0` appears
anywhere in this module except in H4's inherited `Set`-indexed hypotheses, which range over
`multiIndexLeDeg d ⌊P.m⌋`.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, hypotheses H15 and H23 of
`thm:P13-main` as transcribed in `LandauDamping/Gevrey/GlobalClosure/Data.lean` — the per-mode
measurability of `ρ̂_ε` and the finiteness of the density integrand — for the shape the assembly
asks. The regularity statements themselves are class constructs of the formalization and carry no
source label; the blueprint assigns items H1–H4 none.

## Main theorems

* `norm_regProfileRhs_zero_le_of_envBound` — the `(k, η)`-uniform size of the order-`0` vector
  field, the estimate the Lipschitz modulus is built from.
* `continuous_solution_in_time` — **H1**, joint continuity in `(t, η)`.
* `continuous_densityTrace_of_solution`, `measurable_densityTrace_of_solution` — **H2**.
* `continuous_traceRreg_of_densityTrace`, `continuous_traceRreg_of_solution` — **H3**.
* `rhoIntegrand_eq_ofReal_traceRreg_sq`, `hfinRho_of_solution` — **H4**.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The uniform-in-`(k, η)` size of the vector field at order `0` -/

/-- **`eq:reg-profile`'s right-hand side at order `0` is bounded uniformly in the mode `k` and in
the velocity frequency `η`.**

    ‖R_ε[f⁰](s, b)_0 (k, η)‖  ≤  d·C_W·S·S_{f⁰}  +  #supp Π_ε·d·C_W·S²·(1 + |s|)·ε⁻¹ .

This is the *whole* reason `Limit.continuous_solution_in_time` is provable: the modulus of
continuity in `t` it produces does not see `η`. Both legs are landed —
`Limit.norm_regBg_le_envBound` and `Limit.norm_regQuad_le_envBound` (P22 Layer E,
`Limit/Profile/VolterraIntegrability/Bounds.lean`) — and both read the family only through its
zeroth moment, which is why a *single* envelope `EnvBound q₀ S (A 0)` suffices and no graded budget
appears.

The `η`-uniformity is `Limit.EnvBound`'s own: `⟨k, η⟩^{q₀} ≥ 1` at `q₀ ≥ 0`, so a bound on the
weighted quantity is a bound on the bare one at every `(k, η)`.

Interval and regime: every real `s` (**no** sign condition), every `q₀ ≥ 0`, `C_W > 0`, `γ ≥ 1`, a
spatially homogeneous equilibrium with an envelope one order higher. The `s`-dependence is entirely
in `Limit.volterraNlBound`, affine in `|s|`.

Faithfulness: exact (a bridge; no source label). -/
theorem norm_regProfileRhs_zero_le_of_envBound {ε q0 C_W gamma S Sf0 : ℝ} (hε : 0 < ε)
    (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    {A : (Fin d → ℕ) → MixedCoeffField d d} (henv : EnvBound q0 S (A 0))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β m η = 0)
    (hf0env : EnvBound (q0 + 1) Sf0 (f0 0))
    (s : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖regProfileRhs ε W f0 s A 0 k η‖
      ≤ volterraBgBound d C_W S Sf0 + volterraNlBound d hε C_W S s := by
  rw [regProfileRhs_apply, regQuadMoment_zero]
  have hsplit : -(regBg ε W s (A 0) (gradVCoeff f0 0) k η) - regQuad ε W s (A 0) k η
      = -(regBg ε W s (A 0) (gradVCoeff f0 0) k η + regQuad ε W s (A 0) k η) := by ring
  rw [hsplit, norm_neg]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · exact norm_regBg_le_envBound hε hq0 hCW hgam W hW henv hf0hom hf0env s k η
  · exact norm_regQuad_le_envBound hε hq0 hCW hgam W hW henv s k η

/-! ## H1 — joint continuity of the order-`0` moment field -/

/-- **P23 item H1 (umbrella item E6) — `(t, η) ↦ â_0(t, k, η)` is jointly continuous.**

⚠ **Separate continuity in `t` and in `η` gives neither joint continuity nor joint
measurability.** The content of this theorem is the **uniform-in-`η` Lipschitz modulus in `t`**,
and it is proved, not assumed:

1. `heqnR` differentiates the time fibre with derivative `Limit.regProfileRhs … 0 k η`;
2. `norm_regProfileRhs_zero_le_of_envBound` bounds that derivative by a constant free of `(k, η)`,
   given the envelope `henv` at the time in question;
3. `hSloc` replaces the time-graded budget by one constant `M` on the window `[-T, T]`, and
   `Limit.volterraNlBound_le` reads the remaining `|s|` at the window's endpoint. The resulting
   `L` depends on `T` alone;
4. `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on the convex `Set.Icc (-T) T` turns that
   into `‖â_0(y) − â_0(x)‖ ≤ L|y − x|`, at **every** `η` with the same `L`.

The `δ/2` argument then splits `‖â_0(t, η) − â_0(t₀, η₀)‖` into a time leg (step 4) and a frequency
leg (`hsm` through `Limit.continuous_of_contDiff_chart`), with the window taken to be
`[-(|t₀| + 1), |t₀| + 1]` so that every competitor `t` within distance `1` of `t₀` lies in it.

⚠ **`heqnR` is not `RegProfileSolution.heqn`.** The structure records the equation only for
`0 ≤ t` and constrains `S'.a t` for `t < 0` **not at all**, so the conclusion is not derivable from
the bundle; see the module docstring's "Why `heqnR`" section. At the constructed solution it is the
eleventh conclusion of `Limit.exists_regProfileSolution_globalData13_unconditional`
(`DEC-P23-regprofilesolution-heqn-one-sided`).

Interval and regime: every real `t` and every `η`, at a single mode `k` and the multi-index `0`;
`q₀ ≥ 0` (the threshold `q₀ > d` is **not** needed here — it enters only at H2), `C_W > 0`,
`γ ≥ 1`, `0 < ε`.

Faithfulness: exact — the joint statement, with the Lipschitz constant bound outside the `η`
quantifier. -/
theorem continuous_solution_in_time (P : LDParameters d) {ε q0 C_W gamma : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (S' : RegProfileSolution P ε W) {S : ℝ → ℝ}
    (henv : ∀ t : ℝ, EnvBound q0 (S t) (S'.a t 0))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => S'.a t 0 k (xToEuclidean ζ)))
    {Sf0 : ℝ} (hf0env : EnvBound (q0 + 1) Sf0 (S'.f0 0))
    (heqnR : ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => S'.a s 0 k η) (regProfileRhs ε W S'.f0 t (S'.a t) 0 k η) t)
    (k : LatticeVec d) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => S'.a p.1 0 k p.2 := by
  -- continuity in the velocity frequency, at each fixed time
  have hfib : ∀ t : ℝ, Continuous fun η : EuclideanSpace ℝ (Fin d) => S'.a t 0 k η :=
    fun t => continuous_of_contDiff_chart (hsm t k)
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨t₀, η₀⟩ := p₀
  -- the window, and the budget it admits
  set T : ℝ := |t₀| + 1 with hTdef
  have hT0 : (0 : ℝ) ≤ T := by positivity
  obtain ⟨M, hM⟩ := hSloc T
  have hM0 : (0 : ℝ) ≤ M := by
    refine le_trans (henv 0).nonneg (hM 0 ?_)
    rw [abs_zero]
    exact hT0
  -- the uniform-in-`η` Lipschitz constant on the window
  set L : ℝ := volterraBgBound d C_W M Sf0 + volterraNlBound d hε C_W M T with hLdef
  have hL0 : (0 : ℝ) ≤ L := by
    have h1 : (0 : ℝ) ≤ volterraBgBound d C_W M Sf0 :=
      volterraBgBound_nonneg hCW.le hM0 hf0env.nonneg
    have h2 : (0 : ℝ) ≤ volterraNlBound d hε C_W M T :=
      volterraNlBound_nonneg hε hCW.le hM0
    rw [hLdef]; linarith
  have hbound : ∀ s ∈ Set.Icc (-T) T, ∀ η : EuclideanSpace ℝ (Fin d),
      ‖regProfileRhs ε W S'.f0 s (S'.a s) 0 k η‖ ≤ L := by
    intro s hs η
    have habs : |s| ≤ T := abs_le.mpr ⟨hs.1, hs.2⟩
    have hMs : EnvBound q0 M (S'.a s 0) := (henv s).mono (hM s habs)
    have hb := norm_regProfileRhs_zero_le_of_envBound hε hq0 hCW hgam W hW hMs S'.hf0hom
      hf0env s k η
    have hmono : volterraNlBound d hε C_W M s ≤ volterraNlBound d hε C_W M T :=
      volterraNlBound_le hε hCW.le hM0 le_rfl (by rw [abs_of_nonneg hT0]; exact habs)
    rw [hLdef]
    linarith
  -- the mean value theorem on the window, uniformly in `η`
  have hlip : ∀ (η : EuclideanSpace ℝ (Fin d)) (x : ℝ), x ∈ Set.Icc (-T) T →
      ∀ y ∈ Set.Icc (-T) T, ‖S'.a y 0 k η - S'.a x 0 k η‖ ≤ L * |y - x| := by
    intro η x hx y hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => S'.a s 0 k η)
      (f' := fun s : ℝ => regProfileRhs ε W S'.f0 s (S'.a s) 0 k η)
      (s := Set.Icc (-T) T) (C := L)
      (fun z _ => (heqnR z k η).hasDerivWithinAt)
      (fun z hz => hbound z hz η) (convex_Icc _ _) hx hy
    rwa [Real.norm_eq_abs] at hmvt
  -- the `δ/2` argument
  rw [Metric.continuousAt_iff]
  intro δ hδ
  obtain ⟨r, hr, hrle⟩ := Metric.continuousAt_iff.mp ((hfib t₀).continuousAt (x := η₀))
    (δ / 2) (by linarith)
  have hL1 : (0 : ℝ) < L + 1 := by linarith
  set c : ℝ := δ / (2 * (L + 1)) with hcdef
  have hc0 : (0 : ℝ) < c := by rw [hcdef]; positivity
  have hceq : (L + 1) * c = δ / 2 := by
    rw [hcdef]; field_simp
  have hcL : L * c < δ / 2 := by
    have := mul_lt_mul_of_pos_right (show L < L + 1 by linarith) hc0
    linarith [hceq]
  refine ⟨min (min r 1) c, by positivity, ?_⟩
  intro p hp
  obtain ⟨t, η⟩ := p
  have hdt : |t - t₀| < min (min r 1) c := by
    have hle : dist t t₀
        ≤ dist ((t, η) : ℝ × EuclideanSpace ℝ (Fin d)) (t₀, η₀) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt hle hp
  have hdη : dist η η₀ < min (min r 1) c := by
    have hle : dist η η₀
        ≤ dist ((t, η) : ℝ × EuclideanSpace ℝ (Fin d)) (t₀, η₀) := by
      rw [Prod.dist_eq]
      exact le_max_right _ _
    exact lt_of_le_of_lt hle hp
  -- both times lie in the window
  have ht₀mem : t₀ ∈ Set.Icc (-T) T := by
    have : |t₀| ≤ T := by rw [hTdef]; linarith
    exact abs_le.mp this
  have htmem : t ∈ Set.Icc (-T) T := by
    have h1 : |t - t₀| < 1 :=
      lt_of_lt_of_le hdt (le_trans (min_le_left _ _) (min_le_right _ _))
    have h2 : |t| - |t₀| ≤ |t - t₀| := abs_sub_abs_le_abs_sub t t₀
    have : |t| ≤ T := by rw [hTdef]; linarith
    exact abs_le.mp this
  -- the time leg and the frequency leg
  have hleg1 : dist (S'.a t 0 k η) (S'.a t₀ 0 k η) < δ / 2 := by
    have hle := hlip η t₀ ht₀mem t htmem
    have hlt : L * |t - t₀| ≤ L * c :=
      mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hdt (min_le_right _ _))) hL0
    rw [dist_eq_norm]
    linarith
  have hleg2 : dist (S'.a t₀ 0 k η) (S'.a t₀ 0 k η₀) < δ / 2 :=
    hrle (lt_of_lt_of_le hdη (le_trans (min_le_left _ _) (min_le_left _ _)))
  calc dist (S'.a t 0 k η) (S'.a t₀ 0 k η₀)
      ≤ dist (S'.a t 0 k η) (S'.a t₀ 0 k η) + dist (S'.a t₀ 0 k η) (S'.a t₀ 0 k η₀) :=
        dist_triangle _ _ _
    _ < δ := by linarith

/-! ## H2 — the regularized density trace, continuous and measurable in time -/

/-- **P23 item H2 — `t ↦ ρ̂_ε(t, k)` is continuous**, at every mode, at a solution carrying the
a-priori envelope.

`Limit.continuous_densityTrace_of_envBound` (P22 Layer E) already contains the analysis: the trace
is `Π_ε(k)` times a `Θ_ε`-convolution in which `t` moves **both** the Gaussian's centre and the
integrand, and dominated convergence closes it with the majorant `Θ_ε^max·M·⟨k, ζ⟩^{-q₀}`,
integrable exactly at `q₀ > d`. That lemma asks for the joint statement `hcont` and for nothing else
about the solution, so this theorem is item H1 fed to it at every mode.

**`d < q₀` is spent here and nowhere else in this module.** H1 needs only `0 ≤ q₀`.

Interval and regime: every real `t`, every mode; `q₀ > d`, `C_W > 0`, `γ ≥ 1`, `0 < ε`.

Faithfulness: exact (a composition; no source label). -/
theorem continuous_densityTrace_of_solution (P : LDParameters d) {ε q0 C_W gamma : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (S' : RegProfileSolution P ε W) {S : ℝ → ℝ}
    (henv : ∀ t : ℝ, EnvBound q0 (S t) (S'.a t 0))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => S'.a t 0 k (xToEuclidean ζ)))
    {Sf0 : ℝ} (hf0env : EnvBound (q0 + 1) Sf0 (S'.f0 0))
    (heqnR : ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => S'.a s 0 k η) (regProfileRhs ε W S'.f0 t (S'.a t) 0 k η) t)
    (k : LatticeVec d) :
    Continuous fun t : ℝ => densityTrace ε (S'.a t 0) t k := by
  have hq0 : (0 : ℝ) ≤ q0 := le_of_lt (lt_of_le_of_lt (Nat.cast_nonneg d) hd)
  exact continuous_densityTrace_of_envBound (A := fun s => S'.a s 0) hε hd henv hSloc
    (fun m => continuous_solution_in_time P hε hq0 hCW hgam hW S' henv hSloc hsm hf0env heqnR m) k

/-- **P23 item H2 in the shape its four consumers ask for** — per-mode measurability of the
regularized density trace in time.

⚠ **This one statement discharges four distinct landed binders**, each of which had been carried as
a hypothesis because no theorem in either repository produced it:

* `Limit.hI_of_traceRreg`'s `hmeas` (`Limit/GlobalData/Trace.lean`);
* `Limit.measurable_traceRreg`'s `hmeas` (`Limit/GlobalData/Integrability.lean`);
* `Limit.integrable_of_solution_scalars`'s `hrho` (item D3, same file);
* `GlobalData13.hrhomeas` (P13 H15) at the §3 pinning
  `rho := fun t k => densityTrace ε (S.a t 0) t k`.

They are the same proposition, so landing it once closes all four. It is `Continuous` underneath
(`continuous_densityTrace_of_solution`); the measurable form is stated separately because that is
the form every consumer's binder has.

Interval and regime and faithfulness: as `continuous_densityTrace_of_solution`. -/
theorem measurable_densityTrace_of_solution (P : LDParameters d) {ε q0 C_W gamma : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (S' : RegProfileSolution P ε W) {S : ℝ → ℝ}
    (henv : ∀ t : ℝ, EnvBound q0 (S t) (S'.a t 0))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => S'.a t 0 k (xToEuclidean ζ)))
    {Sf0 : ℝ} (hf0env : EnvBound (q0 + 1) Sf0 (S'.f0 0))
    (heqnR : ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => S'.a s 0 k η) (regProfileRhs ε W S'.f0 t (S'.a t) 0 k η) t) :
    ∀ k : LatticeVec d, Measurable fun t : ℝ => densityTrace ε (S'.a t 0) t k := fun k =>
  (continuous_densityTrace_of_solution P hε hd hCW hgam hW S' henv hSloc hsm hf0env heqnR
    k).measurable

/-! ## H3 — the density scalar `𝖱`, packaged for its consumers -/

/-- **P23 item H3 — `Limit.traceRreg` is continuous in time**, not merely measurable, as soon as
every mode's density trace is.

`Limit.measurable_traceRreg` routes around the real `tsum`'s discontinuity at the summability
boundary by passing through `ℝ≥0∞`. At the **regularized** density that detour is unnecessary: the
cutoff `Π_ε` is an outer factor of `Limit.Jeps`, so the summand vanishes off the `Finset`
`Limit.regModes` (`Limit.bareTrace_Jeps_eq_zero_of_not_mem_regModes`, P23 item G4's mechanism) and
`tsum_eq_sum` turns the sum into a **finite** sum of continuous functions. The weight's
time-dependence is continuous through two slots at once — the Gevrey radius `lam P t` and the
streaming line `t • k` — exactly as in `Limit.measurable_traceRreg`.

⚠ The blueprint names this item `continuousOn_traceRreg_of_solution` on `Set.Ici 0`; the argument
needs no sign condition, so it is stated on all of `ℝ` (a strengthening) and at a general family
rather than at a solution, `continuous_traceRreg_of_solution` being the solution-level instance.

Interval and regime: every real `t`, every `P`, every `ε > 0`, every family. Faithfulness: exact
(a helper; no source label). -/
theorem continuous_traceRreg_of_densityTrace (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hcont : ∀ k : LatticeVec d, Continuous fun t : ℝ => densityTrace ε (A t 0) t k) :
    Continuous (traceRreg P ε A) := by
  classical
  have hline : ∀ l : LatticeVec d, Continuous fun t : ℝ => t • latticeToEuclidean l :=
    fun l => continuous_id.smul continuous_const
  have hw : ∀ l : LatticeVec d, Continuous fun t : ℝ =>
      sobolevGevreyWeight P.sigma (lam P t) P.s l (t • latticeToEuclidean l) := by
    intro l
    have h1 : Continuous fun t : ℝ => mixedBracket l (t • latticeToEuclidean l) ^ P.s :=
      (continuous_mixedBracket_rpow P.s l).comp (hline l)
    have h2 : Continuous fun t : ℝ => mixedBracket l (t • latticeToEuclidean l) ^ P.sigma :=
      (continuous_mixedBracket_rpow P.sigma l).comp (hline l)
    exact h2.mul (((continuous_lam P).mul h1).rexp)
  have hzero : ∀ (t : ℝ) (l : {l : LatticeVec d // l ≠ 0}),
      l ∉ Finset.subtype (fun l : LatticeVec d => l ≠ 0) (regModes (d := d) hε) →
      (sobolevGevreyWeight P.sigma (lam P t) P.s l.1 (t • latticeToEuclidean l.1)
        * ‖densityTrace ε (A t 0) t l.1‖) ^ 2 = 0 := by
    intro t l hl
    have hnot : (l : LatticeVec d) ∉ regModes (d := d) hε := fun hmem =>
      hl (Finset.mem_subtype.mpr hmem)
    rw [densityTrace_eq_bareTrace, bareTrace_Jeps_eq_zero_of_not_mem_regModes hε (A t 0) t hnot]
    simp
  have hrw : traceRreg P ε A = fun t : ℝ => Real.sqrt
      (∑ l ∈ Finset.subtype (fun l : LatticeVec d => l ≠ 0) (regModes (d := d) hε),
        (sobolevGevreyWeight P.sigma (lam P t) P.s l.1 (t • latticeToEuclidean l.1)
          * ‖densityTrace ε (A t 0) t l.1‖) ^ 2) := by
    funext t
    rw [traceRreg_eq, punctStreamNormA]
    congr 1
    exact tsum_eq_sum fun l hl => hzero t l hl
  rw [hrw]
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun l _ => (((hw l.1).mul (hcont l.1).norm).pow 2))

/-- **P23 item H3 at the solution** — the previous theorem composed with H2, which is the form
`Limit.integrable_of_solution_scalars` and `Limit.hI_of_traceRreg` reach for. `Measurable
(traceRreg P ε S'.a)` is `.measurable` of this.

Interval and regime and faithfulness: as `continuous_densityTrace_of_solution`. -/
theorem continuous_traceRreg_of_solution (P : LDParameters d) {ε q0 C_W gamma : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (hW : ∀ m : LatticeVec d, m ≠ 0 → ‖W m‖ ≤ C_W * latticeNorm m ^ (-(1 + gamma)))
    (S' : RegProfileSolution P ε W) {S : ℝ → ℝ}
    (henv : ∀ t : ℝ, EnvBound q0 (S t) (S'.a t 0))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → S s ≤ M)
    (hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => S'.a t 0 k (xToEuclidean ζ)))
    {Sf0 : ℝ} (hf0env : EnvBound (q0 + 1) Sf0 (S'.f0 0))
    (heqnR : ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => S'.a s 0 k η) (regProfileRhs ε W S'.f0 t (S'.a t) 0 k η) t) :
    Continuous (traceRreg P ε S'.a) :=
  continuous_traceRreg_of_densityTrace P hε S'.a
    (fun k => continuous_densityTrace_of_solution P hε hd hCW hgam hW S' henv hSloc hsm hf0env
      heqnR k)

/-! ## H4 — `GlobalData13.hfinRho` -/

/-- **`LandauDamping.rhoIntegrand` *is* `⟨t⟩^{2b}·𝖱(t)²`, at the regularized density.**

`Limit.ofReal_jbr_rpow_mul_traceRreg_sq_le_rhoIntegrand` (`Limit/GlobalData/Trace.lean`) proves the
`≤` direction unconditionally, and it is only an inequality because on a non-summable mode family
the real `tsum` inside `𝖱` takes Mathlib's junk value `0` while the `ℝ≥0∞` one is `⊤`. At the
**`J_ε`-regularized** density that branch cannot occur: `Limit.summable_densityWeighted_Jeps`
(P23 item G4) gives summability with no hypothesis on the datum, on `W`, on the time or on `P`, so
`ENNReal.ofReal_tsum_of_nonneg` applies and the two sides are equal.

⚠ **False at the bare density**, where the mode support is infinite and the summability is a genuine
assumption — the same narrowing `Limit.summable_densityWeighted_Jeps`'s own row records. Do not
generalize the `ε`-free statement out of this one.

Interval and regime: every real `τ` (no sign condition), every `P`, every `ε > 0`, every family.
Faithfulness: exact (a helper; no source label). -/
theorem rhoIntegrand_eq_ofReal_traceRreg_sq (P : LDParameters d) {ε : ℝ} (hε : 0 < ε)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (τ : ℝ) :
    rhoIntegrand P (fun t k => densityTrace ε (A t 0) t k) τ
      = ENNReal.ofReal (jbr τ ^ (2 * P.b) * traceRreg P ε A τ ^ 2) := by
  classical
  have hFnn : ∀ k : {k : LatticeVec d // k ≠ 0},
      (0 : ℝ) ≤ streamSymbolA P τ k.1 ^ 2 * ‖densityTrace ε (A τ 0) τ k.1‖ ^ 2 := by
    intro k
    positivity
  have hsum : Summable fun k : {k : LatticeVec d // k ≠ 0} =>
      streamSymbolA P τ k.1 ^ 2 * ‖densityTrace ε (A τ 0) τ k.1‖ ^ 2 := by
    refine (summable_densityWeighted_Jeps P hε (A τ 0) τ).congr fun l => ?_
    rw [densityWeighted, Background.streamSymbolA_eq_sobolevGevreyWeight,
      ← densityTrace_eq_bareTrace]
    ring
  have hsq : traceRreg P ε A τ ^ 2
      = ∑' k : {k : LatticeVec d // k ≠ 0},
          streamSymbolA P τ k.1 ^ 2 * ‖densityTrace ε (A τ 0) τ k.1‖ ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑' k : {k : LatticeVec d // k ≠ 0},
        (sobolevGevreyWeight P.sigma (lam P τ) P.s k.1 (τ • latticeToEuclidean k.1)
          * ‖densityTrace ε (A τ 0) τ k.1‖) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    rw [traceRreg_eq, punctStreamNormA, Real.sq_sqrt hnn]
    refine tsum_congr fun k => ?_
    rw [Background.streamSymbolA_eq_sobolevGevreyWeight]
    ring
  have hjnn : (0 : ℝ) ≤ jbr τ ^ (2 * P.b) := Real.rpow_nonneg (jbr_pos τ).le _
  rw [rhoIntegrand, ← ENNReal.ofReal_tsum_of_nonneg hFnn hsum, ← hsq,
    ← ENNReal.ofReal_mul hjnn]

/-- **P23 item H4 (umbrella item E7) — `GlobalData13.hfinRho`**: the density integrand has finite
lower integral over every forward window.

    ∀ T ≥ 0,  ∫⁻_{(0, T]} ⟨t⟩^{2b}·∑_{k ≠ 0} 𝖠(t, k)²‖ρ̂_ε(t, k)‖² dt  ≠  ⊤ .

Four landed facts and no new analysis:

* `rhoIntegrand_eq_ofReal_traceRreg_sq` identifies the integrand with `ofReal (⟨t⟩^{2b}·𝖱(t)²)`;
* `Limit.traceRreg_le_enerFun` gives `𝖱 ≤ C_T^reg·𝖤` on `Set.Ici 0` — this is the slot whose
  `hvel` argument P23 item G3 supplies as the ninth conclusion of
  `Limit.exists_regProfileSolution_globalData13_unconditional`;
* `Limit.continuousOn_enerFun_of_solution` makes `t ↦ ⟨t⟩^{2b}(C_T^reg·𝖤(t))²` continuous on
  `Set.Ici 0`, so `IsCompact.exists_isMaxOn` gives it a maximum on `Set.Icc 0 T` — the `hgev`
  hypothesis is P23 item G2 `Limit.gevWindow_of_solution` at the constructed solution;
* a constant has finite lower integral over a bounded window.

⚠ **No measurability hypothesis appears**, and none is needed: `MeasureTheory.lintegral_mono_ae`
does not ask for one, so H4 is independent of H1/H2 and in particular of `heqnR`. The blueprint
prints an `hmeas` binder for this item; it is dropped rather than carried, which strengthens the
statement. The `Limit.rhoIntegrand` measurability the *other* consumers want is the landed
`Limit.measurable_rhoIntegrand_of_solution` at `measurable_densityTrace_of_solution`.

Interval and regime: `Set.Ioc 0 T` at every `0 ≤ T`; `0 < ε ≤ 1` and `d < 2⌊P.m⌋`, both inherited
verbatim from `Limit.traceRreg_le_enerFun` and neither removable here; the truncated range
`multiIndexLeDeg d ⌊P.m⌋` in the four inherited hypotheses.

Faithfulness: exact — `GlobalData13.hfinRho`'s statement (P13 H23) at the pinning
`rho := fun t k => densityTrace ε (S.a t 0) t k`. -/
theorem hfinRho_of_solution (P : LDParameters d) (hq : d < 2 * Nat.floor P.m) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {W : LatticeVec d → ℂ} (S : RegProfileSolution P ε W)
    (hvel : ∀ t : ℝ, IsVelocityMomentFamily (S.a t))
    (hreg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun ζ : X d =>
        ((sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * S.a t 0 k (xToEuclidean ζ)))
    (hL2 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
          (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k ξ * ‖S.a t α k ξ‖) ^ 2) volume)
    (hfinA : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
        (mixedCoeffUncurry (S.a t α)) ≠ ⊤)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)) :
    ∀ T : ℝ, 0 ≤ T →
      (∫⁻ t in Set.Ioc 0 T,
        rhoIntegrand P (fun t k => densityTrace ε (S.a t 0) t k) t) ≠ ⊤ := by
  intro T hT
  set fc : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ :=
    fun τ α => mixedCoeffUncurry (S.a τ α) with hfc
  -- the trace is dominated by the energy on the forward half-line
  have hCT : ∀ t ∈ Set.Ici (0 : ℝ), traceRreg P ε S.a t
      ≤ CTreg d (Nat.floor P.m) P * EnergyBootstrap.enerFun P fc t :=
    traceRreg_le_enerFun P hq hε0 hε1 S.a (fun t _ => hvel t) hreg hL2 hfinA
  -- the majorant, continuous on the forward half-line
  set G : ℝ → ℝ := fun t => jbr t ^ (2 * P.b)
    * (CTreg d (Nat.floor P.m) P * EnergyBootstrap.enerFun P fc t) ^ 2 with hG
  have hjcont : Continuous fun t : ℝ => jbr t ^ (2 * P.b) :=
    continuous_jbr.rpow_const fun t => Or.inl (jbr_pos t).ne'
  have hGcont : ContinuousOn G (Set.Ici 0) := by
    rw [hG]
    exact hjcont.continuousOn.mul
      (((continuousOn_const.mul (continuousOn_enerFun_of_solution P S hgev)).pow 2))
  -- its maximum on the compact window
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun x hx => hx.1
  obtain ⟨tmax, htmax, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr hT⟩ (hGcont.mono hsub)
  -- the pointwise bound on the window
  have hbd : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
      rhoIntegrand P (fun t k => densityTrace ε (S.a t 0) t k) t ≤ ENNReal.ofReal (G tmax) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have htI : t ∈ Set.Ici (0 : ℝ) := le_of_lt ht.1
    have htc : t ∈ Set.Icc (0 : ℝ) T := ⟨le_of_lt ht.1, ht.2⟩
    have hR0 : (0 : ℝ) ≤ traceRreg P ε S.a t := traceRreg_nonneg P ε S.a t
    have hsq : traceRreg P ε S.a t ^ 2
        ≤ (CTreg d (Nat.floor P.m) P * EnergyBootstrap.enerFun P fc t) ^ 2 := by
      nlinarith [hR0, hCT t htI]
    have hjnn : (0 : ℝ) ≤ jbr t ^ (2 * P.b) := Real.rpow_nonneg (jbr_pos t).le _
    have hstep : jbr t ^ (2 * P.b) * traceRreg P ε S.a t ^ 2 ≤ G t := by
      rw [hG]
      exact mul_le_mul_of_nonneg_left hsq hjnn
    rw [rhoIntegrand_eq_ofReal_traceRreg_sq P hε0 S.a t]
    exact ENNReal.ofReal_le_ofReal (le_trans hstep (hmax htc))
  -- integrate the constant majorant over a bounded window
  have hle : (∫⁻ t in Set.Ioc 0 T,
        rhoIntegrand P (fun t k => densityTrace ε (S.a t 0) t k) t)
      ≤ ENNReal.ofReal (G tmax) * volume (Set.Ioc (0 : ℝ) T) :=
    le_trans (lintegral_mono_ae hbd) (le_of_eq (setLIntegral_const _ _))
  refine ne_top_of_le_ne_top ?_ hle
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

end

end Limit

end LandauDamping
