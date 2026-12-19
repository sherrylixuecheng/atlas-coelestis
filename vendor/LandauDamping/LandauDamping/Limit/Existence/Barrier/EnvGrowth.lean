import LandauDamping.Limit.Existence.Barrier.Gronwall

/-!
# P20 barrier, item 10 — `eq:P00-continuation`, the envelope bound

`_formalization/p20_apriori_barrier.blueprint.md` §6 item 10, `label:eq:P00-continuation`.

    sup_{[−σ,σ]} ‖f_ε‖_{X_*}  ≤  ( ‖f_{ε,in}‖_{X_*} + C_{ε,σ} ) · exp( C_{ε,σ} ) ,

with `C_{ε,σ}` built from the `L²` size of the datum. This is the second of the packet's two
Grönwalls and the one `prop:P00-continuation` actually displays.

## Why it closes, in one line

Item 9 bounds the solution's **low** norm by a quantity that does not see its envelope. Item 4's
closure constant `Limit.rhsEnvConstLin` is **affine** in the envelope with the field factor spent in
the low norm. Substituting the first into the second gives a differential inequality
`Y' ≤ a + b·Y` whose coefficients are numbers fixed in advance by the parameters
`(ε, q₀, σ, C_W, γ, S_{f⁰}, N_in)`, and `Limit.le_mul_exp_of_integral_le` integrates it. The landed
high-norm closure `Limit.rhsEnvConst` is quadratic in the envelope and gives `Y' ≤ A·Y + D·Y²`,
which the blueprint's `sympy` check measured as blowing up at `t* = A⁻¹log(1 + A/(D·Y₀))` —
exactly the gap the two-norm architecture exists to cross.

## The supremum, and how it is avoided being `⊤`

The blueprint flags this as *"the one item whose Lean shape I am least confident about"*: `Y(t)`
is a supremum over `(k, η)` and may a priori be `+∞`, so the statement must be a per-`(k, η)`
bound with the constant fixed in advance. `Limit.envSup` is that supremum as a real number, and it
is meaningful **because the hypothesis `henv` supplies a bound**; the whole item is then an honest
Grönwall for a genuine real-valued, Lipschitz function of time, with no continuous induction
anywhere.

⚠ **The blueprint's proposed continuous induction on `{t | ∀ s ∈ [0,t], EnvBound q0 (Bσ) (w s)}`
is not what is done, and cannot be.** That set is closed — `Limit.envSup q0 (w ·)` is a supremum of
continuous functions, hence lower semicontinuous — which is the half the blueprint names. The other
half fails: nothing makes it *upper* semicontinuous, and GATE C(C-i)'s slots are pointwise in
`(k, η)` and therefore supply no modulus uniform in the frequency, so a bound on `[0, t]` gives no
bound on `[t, t + δ]`. What replaces the induction is the hypothesis `henv` — one uniform envelope
bound on the window, with an arbitrary constant `S` that **does not appear in the conclusion**. See
`Limit/Existence/Barrier/Main.lean` and `DEC-P20-barrier-local-boundedness`.

## Both directions of time, and the endpoints

The scalar Grönwall runs forward from `0`; the window is two-sided, so it is applied twice — once to
`Y` and once to `s ↦ Y(−s)`, the reflected integral inequality coming from
`intervalIntegral.integral_comp_neg`. The conclusion is first obtained on the **open** window, where
item 9's `L²` bound lives, and carried to `±σ` by `Limit.envBound_of_envBound_interior`, whose
uniform time modulus is the class's `hlip`.

## Interval and regime

`Set.Icc (-σ) σ` with `0 < σ`; every `d`, every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`
(`MATH-P20-barrier-q0-threshold`), every `W` with `C_W > 0`, `γ ≥ 1`, `Ŵ` conjugate-symmetric.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:P00-continuation` /
`prop:P00-continuation`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## The constants of `eq:P00-Y-ode` and `eq:P00-continuation` -/

/-- **The horizon's `L²` budget**, `N̄ = N_in·exp(κ_ε·σ)`: the largest `L²` norm item 9 permits the
solution on `[−σ, σ]`. Everything else in this module is item 4 evaluated at it. -/
def barrierL2Bound (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 σ C_W gamma Sf0 Nin : ℝ) : ℝ :=
  Nin * Real.exp (l2GrowthRate d hε q0 σ C_W gamma Sf0 * σ)

theorem barrierL2Bound_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 σ C_W gamma Sf0 Nin : ℝ}
    (hNin : 0 ≤ Nin) : 0 ≤ barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin :=
  mul_nonneg hNin (Real.exp_nonneg _)

/-- **The forcing `a` of `eq:P00-Y-ode`**, `Σ_ε·C_fld·N̄·S_{f⁰}`: item 4's `S`-free summand at the
horizon's `L²` budget. -/
def barrierForcing (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 σ C_W gamma Sf0 Nin : ℝ) : ℝ :=
  rhsLinForcing d hε q0 σ C_W gamma Sf0 (barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin)

/-- **The rate `b` of `eq:P00-Y-ode`**, `Σ_ε·C_fld·N̄·(1+σ)·ε⁻¹`: item 4's coefficient of the
envelope, at the horizon's `L²` budget. -/
def barrierRate (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 σ C_W gamma Sf0 Nin : ℝ) : ℝ :=
  rhsLinRate d hε q0 σ C_W gamma (barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin)

theorem barrierForcing_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 σ C_W gamma Sf0 Nin : ℝ}
    (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hNin : 0 ≤ Nin) :
    0 ≤ barrierForcing d hε q0 σ C_W gamma Sf0 Nin :=
  rhsLinForcing_nonneg d hε hCW hSf0 (barrierL2Bound_nonneg d hε hNin)

theorem barrierRate_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 σ C_W gamma Sf0 Nin : ℝ}
    (hσ : 0 ≤ σ) (hCW : 0 ≤ C_W) (hNin : 0 ≤ Nin) :
    0 ≤ barrierRate d hε q0 σ C_W gamma Sf0 Nin :=
  rhsLinRate_nonneg d hε hσ hCW (barrierL2Bound_nonneg d hε hNin)

/-- **The barrier constant of `eq:P00-continuation`:**

    B(σ)  =  ( S_in + a(ε,q₀,σ,C_W,γ,S_{f⁰},N_in)·σ ) · exp( b(ε,q₀,σ,C_W,γ,S_{f⁰},N_in)·σ ) .

It is built only from the parameters and the **datum** — its envelope `S_in` and its `L²` budget
`N_in` — and in particular **not** from the a-priori envelope `S` the solution is assumed to have on
the window. That independence is what makes the statement a barrier rather than a tautology.

⚠ **It grows with the horizon `σ`**, through `Σ_ε(q₀,σ)`, through the `(1 + σ)` of the streaming
factor, and again through the two explicit `·σ`. That is GATE P20-A branch (A-i)
(`DEC-P20-barrier-horizon-uniform`): `prop:P00-continuation`'s constant is horizon-graded and the
landed single-`B` shape was strictly stronger than the source. -/
def barrierConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 σ C_W gamma Sf0 Sin Nin : ℝ) : ℝ :=
  (Sin + barrierForcing d hε q0 σ C_W gamma Sf0 Nin * σ)
    * Real.exp (barrierRate d hε q0 σ C_W gamma Sf0 Nin * σ)

theorem barrierConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 σ C_W gamma Sf0 Sin Nin : ℝ}
    (hσ : 0 ≤ σ) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hSin : 0 ≤ Sin) (hNin : 0 ≤ Nin) :
    0 ≤ barrierConst d hε q0 σ C_W gamma Sf0 Sin Nin := by
  have ha := barrierForcing_nonneg d hε (q0 := q0) (σ := σ) (gamma := gamma) hCW hSf0 hNin
  rw [barrierConst]
  have h1 : (0 : ℝ) ≤ Sin + barrierForcing d hε q0 σ C_W gamma Sf0 Nin * σ :=
    add_nonneg hSin (mul_nonneg ha hσ)
  positivity

/-! ## Item 10 — the envelope Grönwall -/

/-- **Blueprint item 10 / `eq:P00-continuation`: a Duhamel solution that stays in the envelope space
on the window obeys the barrier bound, with a constant fixed in advance from the datum alone.**

    ∀ t ∈ [−σ, σ],   EnvBound q₀ (B σ) (w t) ,
    B σ  =  (S_in + a·σ)·exp(b·σ)   —   **independent of `S`**.

The hypothesis `henv : ∀ t ∈ [−σ, σ], EnvBound q0 S (w t)` is what makes the argument possible at
all and, because `S` does not occur in the conclusion, what makes the result a genuine a-priori
estimate rather than a restatement of the hypothesis: any solution in the envelope space, however
large its own bound, is bounded by `B σ`.

**The proof, step by step.** (i) `Limit.regIterZero_of_duhamel` turns the hypotheses into a
`Limit.RegIterZero` class, whose `hlip` makes `Limit.envSup q0 (w ·)` Lipschitz, hence continuous.
(ii) Item 9 bounds the low norm on the open window by `N̄`, with no reference to `S`.
(iii) Item 4 at `N := N̄` bounds the vector field's envelope by `a + b·Y(u)`. (iv) The Duhamel
identity, read through `intervalIntegral.norm_integral_le_of_norm_le` at each frozen `(k, η)` and
then supremised, gives `Y ≤ S_in + ∫(a + b·Y)`. (v) `Limit.le_mul_exp_of_integral_le` closes it —
once forward, once after the reflection `s ↦ −s`. (vi)
`Limit.envBound_of_envBound_interior` carries the result from the open window to `±σ`.

Interval and regime: `Set.Icc (-σ) σ` with `0 < σ`; every `d`, every `0 < ε`, every `q₀` with
`(d : ℝ) < q₀`, every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ` conjugate-symmetric. Nonvacuous: at
`W = 0`, `c_in = 0`, `w ≡ 0` every hypothesis holds.

Faithfulness: **weaker: the constant is horizon-graded (`σ` appears), which is faithful to
`eq:P00-continuation` but is GATE P20-A's departure from the landed hypothesis shape; the estimate
is two-sided in time where the source states `[0, T]`; it inherits item 7's conjugate-symmetry
hypotheses on `Ŵ` and on the solution (`MATH-P08-Wreal`); it needs `q₀ > d`
(`MATH-P20-barrier-q0-threshold`); and it assumes the solution already lies in the envelope space
on the window with some constant `S`, which the source obtains from `f_ε ∈ C([0,T]; X_*)` and which
GATE P20-C branch (C-i) does not supply (`DEC-P20-barrier-local-boundedness`).** -/
theorem envBound_le_of_duhamel {ε q0 Sf0 S Sin Nin C_W gamma σ : ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (hσ : 0 < σ) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = conj (W k))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    {c_in : MixedCoeffField d d} (hin : EnvBound q0 Sin c_in) (hNin : mixedL2Norm c_in ≤ Nin)
    {w : ℝ → MixedCoeffField d d}
    (hcont : ∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k))
    (hconj : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      w t (-k) (-η) = conj (w t k η))
    (hint : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t)
    (hduh : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η)
    (henv : ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) :
    ∀ t ∈ Set.Icc (-σ) σ,
      EnvBound q0 (barrierConst d hε q0 σ C_W gamma Sf0 Sin Nin) (w t) := by
  classical
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hSin0 : (0 : ℝ) ≤ Sin := hin.nonneg
  have hNin0 : (0 : ℝ) ≤ Nin := le_trans (mixedL2Norm_nonneg c_in) hNin
  have h0mem : (0 : ℝ) ∈ Set.Icc (-σ) σ := ⟨by linarith, by linarith⟩
  have hS0 : (0 : ℝ) ≤ S := (henv 0 h0mem).nonneg
  set Nbar : ℝ := barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin with hNbardef
  set a : ℝ := barrierForcing d hε q0 σ C_W gamma Sf0 Nin with hadef
  set b : ℝ := barrierRate d hε q0 σ C_W gamma Sf0 Nin with hbdef
  have hNbar0 : (0 : ℝ) ≤ Nbar := barrierL2Bound_nonneg d hε hNin0
  have ha0 : (0 : ℝ) ≤ a := barrierForcing_nonneg d hε hCW.le hSf0 hNin0
  have hb0 : (0 : ℝ) ≤ b := barrierRate_nonneg d hε hσ.le hCW.le hNin0
  -- (i) the class, and the Lipschitz constant it carries
  have hclass := regIterZero_of_duhamel hε hd hSf0 hCW hgam W hW hf0 hcont hint hduh henv
  set L : ℝ := rhsEnvConstLin d hε q0 σ C_W gamma Sf0 (Real.sqrt (bracketMass d q0) * S) S
    with hLdef
  have hL0 : (0 : ℝ) ≤ L :=
    rhsEnvConstLin_nonneg d hε hσ.le hCW.le hSf0
      (mul_nonneg (Real.sqrt_nonneg _) hS0) hS0
  -- (ii) item 9: the low norm on the open window, with no reference to `S`
  have hL2bd : ∀ u ∈ Set.Ioo (-σ) σ, mixedL2Norm (w u) ≤ Nbar := by
    intro u hu
    have h9 := mixedL2Norm_le_of_duhamel hε hd hσ hSf0 hCW hgam W hW hWconj hf0 hf0cont hcont
      hconj hint hduh henv u hu
    have habs : |u| ≤ σ := abs_le.mpr ⟨hu.1.le, hu.2.le⟩
    have hκ0 : (0 : ℝ) ≤ l2GrowthRate d hε q0 σ C_W gamma Sf0 :=
      l2GrowthRate_nonneg d hε hCW.le hSf0
    have hexp : Real.exp (l2GrowthRate d hε q0 σ C_W gamma Sf0 * |u|)
        ≤ Real.exp (l2GrowthRate d hε q0 σ C_W gamma Sf0 * σ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hκ0)
    have hmul : mixedL2Norm c_in
          * Real.exp (l2GrowthRate d hε q0 σ C_W gamma Sf0 * |u|) ≤ Nbar := by
      rw [hNbardef, barrierL2Bound]
      exact mul_le_mul hNin hexp (Real.exp_pos _).le hNin0
    linarith
  -- the envelope, as a real-valued function of time
  set Y : ℝ → ℝ := fun s => envSup q0 (w s) with hYdef
  have hYval : ∀ s : ℝ, Y s = envSup q0 (w s) := fun s => rfl
  have hYenv : ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 (Y t) (w t) :=
    fun t ht => envBound_envSup (henv t ht)
  have hYnn : ∀ t ∈ Set.Icc (-σ) σ, 0 ≤ Y t := fun t ht => envSup_nonneg (henv t ht)
  have hYlip : ∀ t ∈ Set.Icc (-σ) σ, ∀ t' ∈ Set.Icc (-σ) σ, Y t ≤ Y t' + L * |t - t'| := by
    intro t ht t' ht'
    exact envSup_le_add_of_sub (henv t ht) (henv t' ht')
      (hclass.hlip t (by rw [window_zero]; exact ht) t' (by rw [window_zero]; exact ht'))
  have hYcont : ContinuousOn Y (Set.Icc (-σ) σ) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) ?_).continuousOn
    intro x hx y hy
    rw [Real.coe_toNNReal L hL0, Real.dist_eq, Real.dist_eq]
    have h1 := hYlip x hx y hy
    have h2 := hYlip y hy x hx
    have h3 : |y - x| = |x - y| := abs_sub_comm y x
    rw [h3] at h2
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  -- (iii) item 4: the vector field's envelope along the curve, affine in `Y`
  have hrhs : ∀ u ∈ Set.Ioo (-σ) σ,
      EnvBound q0 (a + b * Y u) (regProfileRhsZero ε W f0 u (w u)) := by
    intro u hu
    have huI : u ∈ Set.Icc (-σ) σ := Set.Ioo_subset_Icc_self hu
    obtain ⟨hL2, _⟩ := envBound_mixedCoeffL2 hq0 hd (hcont u huI) (henv u huI)
    have hmain := envBound_regProfileRhsZero_of_mixedL2 (T := σ) (N := Nbar) (S := Y u) hε hq0
      (abs_le.mpr ⟨huI.1, huI.2⟩) hSf0 hCW hgam W hW hf0 (hYenv u huI)
      (fun k => (hcont u huI k).aestronglyMeasurable) hL2 (hL2bd u hu)
    have heq : rhsEnvConstLin d hε q0 σ C_W gamma Sf0 Nbar (Y u) = a + b * Y u := by
      rw [rhsEnvConstLin_def, hadef, hbdef, barrierForcing, barrierRate, hNbardef]
    rwa [heq] at hmain
  -- (iv) the Duhamel identity, integrated against the affine bound
  have hnormint : ∀ p r : ℝ, p ≤ r → Set.Icc p r ⊆ Set.Ioo (-σ) σ →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      mixedBracket k η ^ q0 * ‖∫ s in p..r, regProfileRhsZero ε W f0 s (w s) k η‖
        ≤ ∫ u in p..r, (a + b * Y u) := by
    intro p r hpr hsub k η
    have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
      Real.rpow_nonneg (mixedBracket_nonneg _ _) _
    have hwc : ‖((mixedBracket k η ^ q0 : ℝ) : ℂ)‖ = mixedBracket k η ^ q0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
    have hsubI : Set.uIcc p r ⊆ Set.Icc (-σ) σ := by
      rw [Set.uIcc_of_le hpr]
      exact le_trans hsub Set.Ioo_subset_Icc_self
    have hgint : IntervalIntegrable (fun u => a + b * Y u) volume p r :=
      ((continuousOn_const.add (continuousOn_const.mul hYcont)).mono hsubI).intervalIntegrable
    have hae : ∀ᵐ u : ℝ, u ∈ Set.Ioc p r →
        ‖((mixedBracket k η ^ q0 : ℝ) : ℂ) * regProfileRhsZero ε W f0 u (w u) k η‖
          ≤ a + b * Y u := by
      refine Filter.Eventually.of_forall fun u hu => ?_
      have huI : u ∈ Set.Ioo (-σ) σ := hsub (Set.Ioc_subset_Icc_self hu)
      rw [norm_mul, hwc]
      exact hrhs u huI k η
    have hpull : ((mixedBracket k η ^ q0 : ℝ) : ℂ)
          * ∫ s in p..r, regProfileRhsZero ε W f0 s (w s) k η
        = ∫ s in p..r, ((mixedBracket k η ^ q0 : ℝ) : ℂ)
            * regProfileRhsZero ε W f0 s (w s) k η :=
      (intervalIntegral.integral_const_mul _ _).symm
    calc mixedBracket k η ^ q0 * ‖∫ s in p..r, regProfileRhsZero ε W f0 s (w s) k η‖
        = ‖((mixedBracket k η ^ q0 : ℝ) : ℂ)
            * ∫ s in p..r, regProfileRhsZero ε W f0 s (w s) k η‖ := by rw [norm_mul, hwc]
      _ = ‖∫ s in p..r, ((mixedBracket k η ^ q0 : ℝ) : ℂ)
            * regProfileRhsZero ε W f0 s (w s) k η‖ := by rw [hpull]
      _ ≤ ∫ u in p..r, (a + b * Y u) :=
          intervalIntegral.norm_integral_le_of_norm_le hpr hae hgint
  -- the forward integral inequality
  have hfwdint : ∀ x : ℝ, 0 ≤ x → x < σ → Y x ≤ Sin + ∫ u in (0 : ℝ)..x, (a + b * Y u) := by
    intro x hx0 hxσ
    have hsub : Set.Icc (0 : ℝ) x ⊆ Set.Ioo (-σ) σ := by
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hxI : x ∈ Set.Icc (-σ) σ := ⟨by linarith, hxσ.le⟩
    refine envSup_le (S := Sin + ∫ u in (0 : ℝ)..x, (a + b * Y u)) ?_
    intro k η
    have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
      Real.rpow_nonneg (mixedBracket_nonneg _ _) _
    have hn : ‖w x k η‖
        ≤ ‖c_in k η‖ + ‖∫ s in (0 : ℝ)..x, regProfileRhsZero ε W f0 s (w s) k η‖ := by
      rw [hduh x hxI k η]
      exact norm_add_le _ _
    have hmul := mul_le_mul_of_nonneg_left hn hw0
    rw [mul_add] at hmul
    have hdat := hin k η
    have hintb := hnormint 0 x hx0 hsub k η
    linarith
  -- the backward integral inequality, by reflection
  have hbwdint : ∀ x : ℝ, 0 ≤ x → x < σ →
      Y (-x) ≤ Sin + ∫ u in (0 : ℝ)..x, (a + b * Y (-u)) := by
    intro x hx0 hxσ
    have hsub : Set.Icc (-x) (0 : ℝ) ⊆ Set.Ioo (-σ) σ := by
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hxI : -x ∈ Set.Icc (-σ) σ := ⟨by linarith, by linarith⟩
    have hrefl : (∫ u in (0 : ℝ)..x, (a + b * Y (-u))) = ∫ u in (-x)..(0 : ℝ), (a + b * Y u) := by
      have hcn := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
        (f := fun u : ℝ => a + b * Y u)
      rw [hcn, neg_zero]
    rw [hrefl]
    refine envSup_le (S := Sin + ∫ u in (-x)..(0 : ℝ), (a + b * Y u)) ?_
    intro k η
    have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
      Real.rpow_nonneg (mixedBracket_nonneg _ _) _
    have hn : ‖w (-x) k η‖
        ≤ ‖c_in k η‖ + ‖∫ s in (0 : ℝ)..(-x), regProfileRhsZero ε W f0 s (w s) k η‖ := by
      rw [hduh (-x) hxI k η]
      exact norm_add_le _ _
    have hmul := mul_le_mul_of_nonneg_left hn hw0
    rw [mul_add] at hmul
    have hflip : ‖∫ s in (0 : ℝ)..(-x), regProfileRhsZero ε W f0 s (w s) k η‖
        = ‖∫ s in (-x)..(0 : ℝ), regProfileRhsZero ε W f0 s (w s) k η‖ := by
      rw [intervalIntegral.integral_symm, norm_neg]
    have hdat := hin k η
    have hintb := hnormint (-x) 0 (by linarith) hsub k η
    rw [hflip] at hmul
    linarith
  -- (v) the scalar Grönwall, on each side
  have hkeyopen : ∀ t ∈ Set.Ioo (-σ) σ,
      Y t ≤ barrierConst d hε q0 σ C_W gamma Sf0 Sin Nin := by
    intro t ht
    set ρ : ℝ := |t| with hρdef
    have hρ0 : 0 ≤ ρ := abs_nonneg t
    have hρσ : ρ < σ := abs_lt.mpr ⟨ht.1, ht.2⟩
    have hmemρ : ρ ∈ Set.Icc (0 : ℝ) ρ := Set.right_mem_Icc.mpr hρ0
    have hIccsub : Set.Icc (0 : ℝ) ρ ⊆ Set.Icc (-σ) σ := by
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hIccsubn : ∀ s ∈ Set.Icc (0 : ℝ) ρ, -s ∈ Set.Icc (-σ) σ := by
      intro s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hmaj : (Sin + a * ρ) * Real.exp (b * ρ)
        ≤ barrierConst d hε q0 σ C_W gamma Sf0 Sin Nin := by
      rw [barrierConst, ← hadef, ← hbdef]
      have hexp : Real.exp (b * ρ) ≤ Real.exp (b * σ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hρσ.le hb0)
      have hlin : Sin + a * ρ ≤ Sin + a * σ := by nlinarith [hρσ.le, ha0]
      exact mul_le_mul hlin hexp (Real.exp_pos _).le
        (add_nonneg hSin0 (mul_nonneg ha0 hσ.le))
    rcases le_or_gt 0 t with hts | hts
    · have habs : ρ = t := abs_of_nonneg hts
      have hgron := le_mul_exp_of_integral_le (Y := Y) (Y0 := Sin) ha0 hb0 hSin0 hρ0
        (hYcont.mono hIccsub) (fun u hu => hYnn u (hIccsub hu))
        (fun u hu => hfwdint u hu.1 (lt_of_le_of_lt hu.2 hρσ)) ρ hmemρ
      have hat : Y t ≤ (Sin + a * ρ) * Real.exp (b * ρ) := by
        rw [← habs]
        exact hgron
      linarith
    · have habs : ρ = -t := abs_of_neg hts
      have hcontn : ContinuousOn (fun s => Y (-s)) (Set.Icc (0 : ℝ) ρ) :=
        hYcont.comp (Continuous.continuousOn continuous_neg) (fun s hs => hIccsubn s hs)
      have hgron := le_mul_exp_of_integral_le (Y := fun s => Y (-s)) (Y0 := Sin) ha0 hb0 hSin0
        hρ0 hcontn (fun u hu => hYnn (-u) (hIccsubn u hu))
        (fun u hu => hbwdint u hu.1 (lt_of_le_of_lt hu.2 hρσ)) ρ hmemρ
      have hgron2 : Y (-ρ) ≤ (Sin + a * ρ) * Real.exp (b * ρ) := hgron
      have htneg : t = -ρ := by rw [habs, neg_neg]
      have hat : Y t ≤ (Sin + a * ρ) * Real.exp (b * ρ) := by
        rw [htneg]
        exact hgron2
      linarith
  -- (vi) the open window to the closed one
  refine envBound_of_envBound_interior hσ hL0
    (fun t ht t' ht' => hclass.hlip t (by rw [window_zero]; exact ht) t'
      (by rw [window_zero]; exact ht')) ?_
  intro t ht
  exact (hYenv t (Set.Ioo_subset_Icc_self ht)).mono (hkeyopen t ht)

end

end Limit

end LandauDamping
