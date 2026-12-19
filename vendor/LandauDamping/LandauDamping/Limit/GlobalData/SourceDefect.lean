import LandauDamping.Limit.GlobalData.SourceHin
import LandauDamping.Limit.GlobalData.SourceReact

/-!
# P23 Layer I items I5 and I6 — the kernel defect, and the two window integrabilities

Blueprint items I5 and I6 of `_formalization/p23_globaldata_assembly.blueprint.md` §4. One idea:
the kernel defect

    H^{def}(t,k) = ∫_{(0,t]} (K^♭_ε − K)(t−τ, k)·ρ̂_ε(τ,k) dτ

is measurable in `t` **without any regularity statement about `Density.Kflat`**, and once it is,
`GlobalData13.hHmeas`, `hrhoint` and `hHint` are three short consequences.

## ⚠ `Density.Kflat` is never differentiated, integrated or estimated here

`K^♭_ε` is a Gaussian convolution against a moving centre and nothing in the tree says it is
continuous in its time slot. It is not needed: `Density.bgTrace_eq_neg_Kflat_mul` (unconditional)
identifies `K^♭_ε(t−τ,k)·ρ̂_ε(τ,k)` with `−Density.bgTrace`, and item I2's
`Limit.pieps_integral_regBg_eq_bgTrace` rewrites *that* as

    −Π_ε(k)·∫ Θ_ε(tk − ξ)·(∇_v-paired background)(τ,k,ξ) dξ ,

whose integrand is jointly continuous in `(τ, ξ)` (`Limit.continuous_regBg_of_envBound`) and
jointly continuous in `(t, ξ)` through the heat kernel. So the product is measurable on
`(ℝ × ℝ) × ℝ^d` and the two Fubini measurability steps of item I4 apply verbatim. This is the same
observation that made item I2's step 4 free, used one derivative-order lower.

## Why `hHint` goes through the Volterra equation and not through the four pieces

`H = H^{in} + T_HL + T_nl + H^{def}` is only *measurable* in `t` (items I3–I5, and I4 is
measurability for a reason: the region indicator jumps), so window integrability cannot be read off
continuity of the four summands. It can be read off the equation: `eq:P11-D-exact-flat` gives

    H(t,k) = ρ̂_ε(t,k) − ∫_{(0,t]} K(t−τ,k)·ρ̂_ε(τ,k) dτ   a.e. on the window,

and **both** right-hand terms are integrable for soft reasons — `ρ̂_ε` is continuous (P23 item H2)
and the Volterra term is measurable with a bound obtained from continuity of `K·ρ̂_ε` on the compact
square `[0,T]²`. Item I6's `hvolt` binder is item I2's conclusion, so at the assembly (item I8) it
is discharged, not assumed.

## Interval and regime

`0 < ε`, `q₀ > d`; a coefficient family with the pointwise envelope
`Limit.EnvBound q₀ (Sb s) (b s)`, a window-bounded budget (`hSloc`, P23 item G2′) and jointly
continuous fibres (`hcont`, P23 item H1); the equilibrium spatially homogeneous with a continuous
order-`0` fibre. Measurability holds at
every real `t`; the integrability statements are on `Set.Ioc 0 T` for every `0 < T`, at every
`k ≠ 0` — the shape `GlobalData13.hrhoint` (P13 H21) and `hHint` (P13 H22) ask for. Neither
restriction is used.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, `thm:P13-main` H16/H20/H21/H22, at the
source pinning of `eq:P11-D-exact-flat` (`IntakeTex/P11_density_source_easy_terms_pedantic.tex`).

## Main theorems

* `measurable_bgConv_prod`, `measurable_Kflat_mul_densityTrace_prod`,
  `continuous_Kern_mul_densityTrace_prod` — the two halves of the defect, jointly in `(t, τ)`.
* `measurable_Hdef_of_solution` — **I5**, `GlobalData13.hHdefmeas`.
* `measurable_H_of_solution` — **I5**, `GlobalData13.hHmeas` at the four-way pinning.
* `integrableOn_volterraTerm`, `integrableOn_rho_H_of_solution` — **I6**, `GlobalData13.hrhoint`
  and `hHint`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The two halves of the defect, jointly in `(t, τ)` -/

/-- **The background convolution is jointly measurable in `(t, τ)`.**

`(t, τ, ξ) ↦ Θ_ε(tk − ξ)·(∇_v-paired background)(τ,k,ξ)` is measurable — continuous in `(t, ξ)` on
the kernel leg and jointly continuous in `(τ, ξ)` on the background leg — and integrating out `ξ`
preserves measurability (`MeasureTheory.StronglyMeasurable.integral_prod_right'`).

Faithfulness: exact (no source label). -/
theorem measurable_bgConv_prod {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β m η = 0)
    (hf0cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ)
    (k : LatticeVec d) :
    Measurable fun p : ℝ × ℝ => ∫ xi : EuclideanSpace ℝ (Fin d),
      (thetaepsHeat ε (p.1 • latticeToEuclidean k - xi) : ℂ)
        * regBg ε W p.2 (b p.2) (gradVCoeff f0 0) k xi := by
  have hker : Measurable fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) =>
      ((thetaepsHeat ε (z.1.1 • latticeToEuclidean (d := d) k - z.2) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_thetaepsHeat_comp ε
      (((continuous_fst.comp continuous_fst).smul continuous_const).sub
        continuous_snd))).measurable
  have hpair : Measurable fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin d) =>
      ((z.1.2, z.2) : ℝ × EuclideanSpace ℝ (Fin d)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hbg := (continuous_regBg_of_envBound hε hd W henv hSloc hcont hf0hom hf0cont k).measurable
  have hprod := hker.mul (hbg.comp hpair)
  exact (hprod.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))).measurable

/-- **`K^♭_ε(t−τ,k)·ρ̂_ε(τ,k)` is jointly measurable in `(t, τ)`** — through `Density.bgTrace`, not
through any regularity of `Density.Kflat`. See the module docstring.

Faithfulness: exact. -/
theorem measurable_Kflat_mul_densityTrace_prod {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β m η = 0)
    (hf0cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : ∀ v, f0hat v = f0 0 0 v)
    (k : LatticeVec d) :
    Measurable fun p : ℝ × ℝ =>
      Density.Kflat ε W f0hat (p.1 - p.2) k * densityTrace ε (b p.2) p.2 k := by
  have hconv := measurable_bgConv_prod hε hd W henv hSloc hcont hf0hom hf0cont k
  have hmain := (hconv.const_mul ((Pieps ε k : ℝ) : ℂ)).neg
  have heq : (fun p : ℝ × ℝ =>
        Density.Kflat ε W f0hat (p.1 - p.2) k * densityTrace ε (b p.2) p.2 k)
      = fun p : ℝ × ℝ => -(((Pieps ε k : ℝ) : ℂ) * ∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (p.1 • latticeToEuclidean k - xi) : ℂ)
            * regBg ε W p.2 (b p.2) (gradVCoeff f0 0) k xi) := by
    funext p
    rw [pieps_integral_regBg_eq_bgTrace ε W f0 hf0hom hf0hat b p.2 p.1 k,
      Density.bgTrace_eq_neg_Kflat_mul ε W f0hat (fun s => densityTrace ε (b s) s) p.1 p.2 k,
      neg_neg]
  rw [heq]
  exact hmain

/-- **`K(t−τ,k)·ρ̂_ε(τ,k)` is jointly continuous in `(t, τ)`.** `Density.Kern` is a polynomial in
its time slot against `f̂⁰` at a moving point, and `ρ̂_ε` is continuous in time (P23 item H2).

Faithfulness: exact. -/
theorem continuous_Kern_mul_densityTrace_prod {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hatc : Continuous f0hat)
    (k : LatticeVec d) :
    Continuous fun p : ℝ × ℝ =>
      Density.Kern W f0hat (p.1 - p.2) k * densityTrace ε (b p.2) p.2 k := by
  have hu : Continuous fun p : ℝ × ℝ => p.1 - p.2 := continuous_fst.sub continuous_snd
  have hKern : Continuous fun p : ℝ × ℝ => Density.Kern W f0hat (p.1 - p.2) k := by
    simp only [Density.Kern_def]
    exact ((((Complex.continuous_ofReal.comp hu).neg.mul continuous_const).mul
      continuous_const).mul (hf0hatc.comp (hu.smul continuous_const)))
  have hrho : Continuous fun p : ℝ × ℝ => densityTrace ε (b p.2) p.2 k :=
    (continuous_densityTrace_of_envBound hε hd henv hSloc hcont k).comp continuous_snd
  exact hKern.mul hrho

/-! ## I5 — the kernel defect and the whole source -/

/-- **P23 item I5 — `GlobalData13.hHdefmeas` (P13 H20)**: the kernel defect is measurable in time,
at every mode.

Interval and regime: every real `t`, every mode. Faithfulness: exact — the statement is the field
at the `GlobalData13.hHdeff_eq` pinning. -/
theorem measurable_Hdef_of_solution {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β m η = 0)
    (hf0cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : ∀ v, f0hat v = f0 0 0 v)
    (k : LatticeVec d) :
    Measurable fun t : ℝ => ∫ tau in Set.Ioc (0 : ℝ) t,
      (Density.Kflat ε W f0hat (t - tau) k - Density.Kern W f0hat (t - tau) k)
        * densityTrace ε (b tau) tau k := by
  have hf0hatc : Continuous f0hat := by
    have hfun : f0hat = fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ := funext hf0hat
    rw [hfun]
    exact hf0cont
  have hflat := measurable_Kflat_mul_densityTrace_prod hε hd W henv hSloc hcont hf0hom hf0cont
    hf0hat k
  have hkern := (continuous_Kern_mul_densityTrace_prod hε hd W henv hSloc hcont hf0hatc
    k).measurable
  have heq : (fun p : ℝ × ℝ =>
        (Density.Kflat ε W f0hat (p.1 - p.2) k - Density.Kern W f0hat (p.1 - p.2) k)
          * densityTrace ε (b p.2) p.2 k)
      = fun p : ℝ × ℝ =>
        Density.Kflat ε W f0hat (p.1 - p.2) k * densityTrace ε (b p.2) p.2 k
          - Density.Kern W f0hat (p.1 - p.2) k * densityTrace ε (b p.2) p.2 k := by
    funext p
    ring
  have hdiff : Measurable fun p : ℝ × ℝ =>
      (Density.Kflat ε W f0hat (p.1 - p.2) k - Density.Kern W f0hat (p.1 - p.2) k)
        * densityTrace ε (b p.2) p.2 k := by
    rw [heq]
    exact hflat.sub hkern
  exact measurable_setIntegral_Ioc_zero hdiff

/-- **P23 item I5 — `GlobalData13.hHmeas` (P13 H16)** at the four-way source pinning
`H = H^{in} + T_HL + T_nl + H^{def}` of GATE P23-A branch (A-i).

Nothing but `Measurable.add` on items I3, I4 and the previous theorem; it is stated because the
`GlobalData13.hHsplit` field is `rfl` at that pinning, so this *is* the field.

Faithfulness: exact. -/
theorem measurable_H_of_solution (P : LDParameters d) {ε q0 : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0hom : ∀ (β : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ η : EuclideanSpace ℝ (Fin d), f0 β m η = 0)
    (hf0cont : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => f0 0 0 ξ)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hat : ∀ v, f0hat v = f0 0 0 v)
    {lam' : ℝ} (IC : InitialClassAt P lam' f_in) (k : LatticeVec d) :
    Measurable fun t : ℝ =>
      (∫ xi : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (t • latticeToEuclidean k - xi) : ℂ) * (Pieps ε k : ℂ) * f_in 0 k xi)
        + Density.THL P ε W (fun tau k' => densityTrace ε (b tau) tau k') b
            (fun k' xi => ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)) t k
        + Density.Tnl P ε W (fun tau k' => densityTrace ε (b tau) tau k') b
            (fun k' xi => ((Pieps ε k' * sepsSymbol ε k' xi : ℝ) : ℂ)) t k
        + ∫ tau in Set.Ioc (0 : ℝ) t,
            (Density.Kflat ε W f0hat (t - tau) k - Density.Kern W f0hat (t - tau) k)
              * densityTrace ε (b tau) tau k := by
  have hHin := measurable_Hin_of_initialClass P hε IC k
  have hreact := measurable_THL_Tnl_of_solution P hε hd W henv hSloc hcont k
  have hdef := measurable_Hdef_of_solution hε hd W henv hSloc hcont hf0hom hf0cont hf0hat k
  exact ((hHin.add hreact.1).add hreact.2).add hdef

/-! ## I6 — the two window integrabilities -/

/-- **The Volterra term is integrable on every finite window.**

`t ↦ ∫_{(0,t]} K(t−τ,k)·ρ̂_ε(τ,k) dτ` is measurable (`Limit.measurable_setIntegral_Ioc_zero` at the
jointly continuous integrand) and bounded on `Set.Ioc 0 T` by `C·T`, where `C` bounds the integrand
on the compact square `Set.Icc 0 T ×ˢ Set.Icc 0 T`. A bounded measurable function on a finite
measure is integrable.

Faithfulness: exact. -/
theorem integrableOn_volterraTerm {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hatc : Continuous f0hat)
    (k : LatticeVec d) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ => ∫ tau in Set.Ioc (0 : ℝ) t,
      Density.Kern W f0hat (t - tau) k * densityTrace ε (b tau) tau k) (Set.Ioc 0 T) := by
  classical
  set F : ℝ × ℝ → ℂ := fun p =>
    Density.Kern W f0hat (p.1 - p.2) k * densityTrace ε (b p.2) p.2 k with hF
  have hFcont : Continuous F :=
    continuous_Kern_mul_densityTrace_prod hε hd W henv hSloc hcont hf0hatc k
  have hVmeas : Measurable fun t : ℝ => ∫ tau in Set.Ioc (0 : ℝ) t, F (t, tau) :=
    measurable_setIntegral_Ioc_zero hFcont.measurable
  -- the integrand is bounded on the compact square
  have hcompact : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T) :=
    (isCompact_Icc).prod (isCompact_Icc)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hFcont.continuousOn
  have hmem00 : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T :=
    ⟨⟨le_refl 0, hT⟩, ⟨le_refl 0, hT⟩⟩
  have hC0 : (0 : ℝ) ≤ C := le_trans (norm_nonneg _) (hC _ hmem00)
  -- hence so is the window integral
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖∫ tau in Set.Ioc (0 : ℝ) t, F (t, tau)‖ ≤ C * T := by
    intro t ht
    have hfin : (volume (Set.Ioc (0 : ℝ) t)) < ⊤ := measure_Ioc_lt_top
    have hpt : ∀ tau ∈ Set.Ioc (0 : ℝ) t, ‖F (t, tau)‖ ≤ C := by
      intro tau htau
      refine hC (t, tau) ⟨⟨ht.1.le, ht.2⟩, ⟨htau.1.le, le_trans htau.2 ht.2⟩⟩
    have h := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ)) hfin hpt
    have hvol : (volume : Measure ℝ).real (Set.Ioc (0 : ℝ) t) ≤ T := by
      rw [Real.volume_real_Ioc_of_le ht.1.le]
      linarith [ht.2]
    exact le_trans h (mul_le_mul_of_nonneg_left hvol hC0)
  haveI hfinm : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.mono' (integrable_const (C * T))
    (hVmeas.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
  exact hbound t ht

/-- **P23 item I6 — `GlobalData13.hrhoint` (P13 H21) and `hHint` (P13 H22).**

The density is continuous, hence integrable on the compact window. The source is
`ρ̂_ε − (Volterra term)` almost everywhere on the window by `eq:P11-D-exact-flat` (item I2, the
`hvolt` binder), and both of those are integrable — which is how a merely *measurable* `H` acquires
window integrability. See the module docstring.

Interval and regime: every `0 < T`, every `k ≠ 0`, exactly as the two fields ask; `k ≠ 0` is used
only to feed `hvolt`.

Faithfulness: exact — the two conjuncts are the `GlobalData13` fields verbatim. -/
theorem integrableOn_rho_H_of_solution {ε q0 : ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0)
    (W : LatticeVec d → ℂ) {b : ℝ → MixedCoeffField d d} {Sb : ℝ → ℝ}
    (henv : ∀ s : ℝ, EnvBound q0 (Sb s) (b s))
    (hSloc : ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T → Sb s ≤ M)
    (hcont : ∀ m : LatticeVec d,
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) => b p.1 m p.2)
    {f0hat : EuclideanSpace ℝ (Fin d) → ℂ} (hf0hatc : Continuous f0hat)
    (H : ℝ → LatticeVec d → ℂ)
    (hvolt : ∀ T : ℝ, 0 < T → ∀ k : LatticeVec d, k ≠ 0 →
      ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)),
        densityTrace ε (b t) t k = H t k
          + ∫ tau in Set.Ioc (0 : ℝ) t,
              Density.Kern W f0hat (t - tau) k * densityTrace ε (b tau) tau k) :
    (∀ T : ℝ, 0 < T → ∀ k : LatticeVec d, k ≠ 0 →
        IntegrableOn (fun t : ℝ => densityTrace ε (b t) t k) (Set.Ioc 0 T))
      ∧ (∀ T : ℝ, 0 < T → ∀ k : LatticeVec d, k ≠ 0 →
        IntegrableOn (fun t : ℝ => H t k) (Set.Ioc 0 T)) := by
  have hrho : ∀ k : LatticeVec d,
      Continuous fun t : ℝ => densityTrace ε (b t) t k :=
    fun k => continuous_densityTrace_of_envBound hε hd henv hSloc hcont k
  refine ⟨fun T _hT k _hk => (hrho k).integrableOn_Ioc, fun T hT k hk => ?_⟩
  have hV := integrableOn_volterraTerm hε hd W henv hSloc hcont hf0hatc k hT.le
  have hsub := (hrho k).integrableOn_Ioc (a := (0 : ℝ)) (b := T) |>.sub hV
  refine hsub.congr ?_
  filter_upwards [hvolt T hT k hk] with t ht
  simp only [Pi.sub_apply]
  rw [ht]
  ring

end

end Limit

end LandauDamping
