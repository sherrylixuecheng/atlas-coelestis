import LandauDamping.Parameters
import AnalysisBase.Analysis.QuadraticClosure

/-!
# `thm:P09-master` — the master a priori energy estimate, over abstract scalars

P09 contains no PDE estimate. It integrates the energy identity, absorbs the dissipation against
P08's second term, and closes an algebraic bootstrap: *"everything below is an inequality between
four nonnegative functions of `t`"* (`sec:P09-conv`). This module states exactly that, over
abstract real scalars

    E Q D R G dotlam : ℝ → ℝ

bundled with their hypotheses into `EnergyScalars`, and proves `eq:P09-collected`,
`eq:P09-Mineq`, `eq:P09-master` and `eq:P09-master-diss` from them.

## Why abstract scalars

`E, Q, D, R` are the source's `𝖤, 𝖰, 𝖣, 𝖱` (`eq:P09-Efun`–`eq:P09-Rfun`), `G` is
`τ ↦ |Λ(τ)| + |𝒩(τ)|` of `eq:P09-pairings`, and `dotlam` is `−λ̇`. Every hypothesis of the source
that is not an inequality between those five scalars — (W), (F0), the parameter list (P) beyond
the sign clauses — is discharged by whoever supplies the fields, exactly as the source discharges
them by naming (E), (D), (Λ), (T) as hypotheses.

Three consequences, all deliberate:

* the layer is parameterized over what varies, so **this tree is independent of the P01 `λ†`
  change** — nothing here names `lam`, only the abstract `dotlam ≥ 0`;
* the `𝖤`/`𝖰` carrier mismatch is forced into two named hypothesis fields, `QE` and `EQ`, rather
  than hidden (register entry `MATH-P09-carrier-seam`);
* the P01 quantities are reached by *instantiation*, not redefinition:
  `sSup (E '' Set.Icc 0 T)` is `Ener_eps P fcoeff T` **by `rfl`** at
  `E := fun t => ∑ α ∈ multiIndexLeDeg d ⌊P.m⌋₊, gevreyNormB P t (fcoeff t α)`.

## `bddE` is doing the work of `Ener_ε(T) < ∞`

`rem:P09-closure`(i) says `M < ∞` is where the energy bootstrap ceiling is spent, and Lean loses
that hypothesis for free at the type `ℝ`. It is re-imposed here as the field
`bddE : BddAbove (E '' Set.Icc 0 T)`, because Lean's `sSup` of an unbounded (or empty) set of
reals is the **junk value `0`** — without `bddE` every statement below would be provable and
worthless.

## `𝖣`'s `[0,∞]` values

`𝖣` is `[0,∞]`-valued in the source and the proof *subtracts* its integral from both sides, which
is illegitimate on the divergent branch. Following `rem:P09-diss-finite` and
`run_acceleration.md` §3.4, `D` here is a real function and the divergent branch is excluded by
the field `intD`; the dissipation bound is re-exported in **conclusion position**
(`EnergyScalars.dissipation_le`), so the statement is silent exactly where it would otherwise be
a claim about a junk value.

## Exponent discipline

`jbr τ ^ (2 : ℝ)` is `Real.rpow` throughout — never `2 : ℕ`. `jbr τ = Real.sqrt (1 + τ²)` by
`jbr_real`, which is how `AnalysisBase.OneDimIntegralEstimates.integral_sqrt_one_add_sq_rpow_mul_le`
(`lem:P09-timeweight`) supplies bounds on the two integrals `I₁`, `I₂` appearing below.
-/

namespace LandauDamping.EnergyBootstrap

open MeasureTheory

/-- **The scalar hypothesis bundle of `thm:P09-master`** — `ass:P09-M`, `ass:P09-E` and the sign
clauses of `ass:P09-SR`, over abstract real scalars.

* `E Q D R` are the source's `𝖤, 𝖰, 𝖣, 𝖱`;
* `G` is `τ ↦ |Λ(τ)| + |𝒩(τ)|` of `eq:P09-pairings`;
* `dotlam` is `−λ̇`;
* `Nm` is `N_m` as a real (`1 ≤ Nm` is all that is used — never `binom(m+d,d)`);
* `Cstar`, `Csharp` are P07's `C_⋆` and P08's `C_♯`.

`energy` is (E) (`eq:P09-E`) and `forcing` is the *conclusion* of `prop:P09-pointwise`
(`eq:P09-pointwise-abs`), i.e. the pointwise forcing bound **after** the absorption (D) has been
applied; `forcing_bound_absorbed` in `EnergyBootstrap/Absorption.lean` is what produces it. -/
structure EnergyScalars (T Nm Cstar Csharp : ℝ) (E Q D R G dotlam : ℝ → ℝ) : Prop where
  /-- The time horizon is nonnegative, so `0 ∈ [0,T]`. -/
  hT : 0 ≤ T
  /-- `1 ≤ N_m`: the multi-index set is nonempty. Only its cardinality is ever used. -/
  hNm : 1 ≤ Nm
  /-- P07's constant is nonnegative. -/
  hCstar : 0 ≤ Cstar
  /-- P08's first constant is nonnegative. -/
  hCsharp : 0 ≤ Csharp
  /-- `𝖤 ≥ 0` on the interval. -/
  Enn : ∀ t ∈ Set.Icc 0 T, 0 ≤ E t
  /-- `𝖰 ≥ 0` on the interval. -/
  Qnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ Q t
  /-- `𝖣 ≥ 0` on the interval (it is a sum of squared norms).

  **On the interval, not everywhere**, and that is load-bearing rather than tidiness: the source
  states the sign clauses on `[0,T]` (`ass:P09-SR`, `def:P09-scalars`), and at the substitution
  P09 must eventually support, `dotlam := fun t => -deriv (lam P) t`, the corresponding field
  `dlnn` is **false for `t < 0`** -- `deriv (lam P) t = -(δ·a·t·⟨t⟩^{-a-2})` is *positive* there,
  which is exactly why `deriv_lam_nonpos` (`Gevrey/Radius.lean`) is itself gated on `0 ≤ t`. A
  global `∀ t` here would make the bundle unbuildable at the real radius without first reshaping
  `dotlam` outside `[0,T]`, which nothing in the source asks for. -/
  Dnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ D t
  /-- `𝖱 ≥ 0` on the interval (it is a norm); same interval discipline as `Dnn`. -/
  Rnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ R t
  /-- `−λ̇ ≥ 0` on the interval: `λ` is nonincreasing there (`ass:P09-params`). See `Dnn` for why
  this is **not** stated for all `t`. -/
  dlnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ dotlam t
  /-- `lem:P09-QE`, left half: `𝖰 ≤ 𝖤²`. -/
  QE : ∀ t ∈ Set.Icc 0 T, Q t ≤ E t ^ 2
  /-- `lem:P09-QE`, right half: `𝖤² ≤ N_m 𝖰`. -/
  EQ : ∀ t ∈ Set.Icc 0 T, E t ^ 2 ≤ Nm * Q t
  /-- `ass:P09-M`: `⟨τ⟩𝖱` is integrable on `(0,T]` (this is `I₁ < ∞`). -/
  intI1 : IntegrableOn (fun τ => jbr τ * R τ) (Set.Ioc 0 T) volume
  /-- `ass:P09-M`: `⟨τ⟩²𝖱` is integrable on `(0,T]` (this is `I₂ < ∞`). -/
  intI2 : IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * R τ) (Set.Ioc 0 T) volume
  /-- `ass:P09-M`: `∫₀^T(−λ̇)𝖣 < ∞`. This is what licenses the one subtraction of the
  dissipation integral in `eq:P09-collected` (`rem:P09-diss-finite`). -/
  intD : IntegrableOn (fun τ => dotlam τ * D τ) (Set.Ioc 0 T) volume
  /-- Integrability of the background forcing integrand. -/
  intER : IntegrableOn (fun τ => jbr τ * R τ * E τ) (Set.Ioc 0 T) volume
  /-- Integrability of the nonlinear forcing integrand. -/
  intQR : IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * R τ * Q τ) (Set.Ioc 0 T) volume
  /-- Integrability of the forcing itself. -/
  intG : IntegrableOn G (Set.Ioc 0 T) volume
  /-- **`Ener_ε(T) < ∞`.** Without it `sSup (E '' [0,T])` is the junk value `0` and every
  conclusion below is true and vacuous (`rem:P09-closure`(i)). -/
  bddE : BddAbove (E '' Set.Icc 0 T)
  /-- **(E)**, `eq:P09-E`: the integrated energy inequality. -/
  energy : ∀ t ∈ Set.Icc 0 T,
    Q t + 2 * (∫ τ in Set.Ioc 0 t, dotlam τ * D τ) ≤ Q 0 + 2 * ∫ τ in Set.Ioc 0 t, G τ
  /-- **`eq:P09-pointwise-abs`**: the pointwise forcing bound with the dissipation already
  absorbed. -/
  forcing : ∀ t ∈ Set.Icc 0 T,
    2 * G t ≤ 2 * Cstar * jbr t * R t * E t + 2 * Csharp * jbr t ^ (2 : ℝ) * R t * Q t
      + dotlam t * D t

/-- **Step 2 of `thm:P09-master`, isolated.** A nonnegative weight `w` integrated against a
function bounded by `c` on `(0,t]` is at most `c` times the weight's integral over the *whole*
interval `(0,T]`:

    ∫_{(0,t]} w·f ≤ (∫_{(0,T]} w) · c ,   0 ≤ w, f ≤ c on (0,t], t ≤ T .

Both enlargements — `f ≤ c` under the integral and `(0,t] ⊆ (0,T]` — are monotonicity of the
integral against the nonnegative weight, which is why they can be done in one lemma. It is used
twice below, at `w := ⟨τ⟩𝖱, f := 𝖤, c := 𝓜` and at `w := ⟨τ⟩²𝖱, f := 𝖰, c := 𝓜²`. -/
theorem setIntegral_weight_mul_le {T t : ℝ} {w f : ℝ → ℝ} {c : ℝ}
    (htT : t ≤ T) (hwnn : ∀ τ ∈ Set.Ioc (0 : ℝ) T, 0 ≤ w τ) (hc : 0 ≤ c)
    (hf : ∀ τ ∈ Set.Ioc (0 : ℝ) t, f τ ≤ c)
    (hwi : IntegrableOn w (Set.Ioc 0 T) volume)
    (hwf : IntegrableOn (fun τ => w τ * f τ) (Set.Ioc 0 t) volume) :
    (∫ τ in Set.Ioc (0 : ℝ) t, w τ * f τ) ≤ (∫ τ in Set.Ioc (0 : ℝ) T, w τ) * c := by
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right htT
  have hwit : IntegrableOn w (Set.Ioc 0 t) volume := hwi.mono_set hsub
  have h1 : (∫ τ in Set.Ioc (0 : ℝ) t, w τ * f τ) ≤ ∫ τ in Set.Ioc (0 : ℝ) t, w τ * c :=
    setIntegral_mono_on hwf (hwit.mul_const c) measurableSet_Ioc
      fun τ hτ => mul_le_mul_of_nonneg_left (hf τ hτ) (hwnn τ (hsub hτ))
  have h2 : (∫ τ in Set.Ioc (0 : ℝ) t, w τ * c) = (∫ τ in Set.Ioc (0 : ℝ) t, w τ) * c :=
    integral_mul_const c w
  have h3 : (∫ τ in Set.Ioc (0 : ℝ) t, w τ) ≤ ∫ τ in Set.Ioc (0 : ℝ) T, w τ :=
    setIntegral_mono_set hwi (ae_restrict_of_forall_mem measurableSet_Ioc hwnn)
      (Filter.EventuallySubset.of_subset hsub)
  calc (∫ τ in Set.Ioc (0 : ℝ) t, w τ * f τ)
      ≤ ∫ τ in Set.Ioc (0 : ℝ) t, w τ * c := h1
    _ = (∫ τ in Set.Ioc (0 : ℝ) t, w τ) * c := h2
    _ ≤ (∫ τ in Set.Ioc (0 : ℝ) T, w τ) * c := mul_le_mul_of_nonneg_right h3 hc

variable {T Nm Cstar Csharp : ℝ} {E Q D R G dotlam : ℝ → ℝ}

/-- **`eq:P09-collected`, Step 1 of `thm:P09-master` (integrate and absorb).**

Chaining (E) with the pointwise forcing bound and splitting the integral, the dissipation integral
appears on **both** sides; subtracting it once — legitimate exactly because `intD` makes it a real
number — leaves

    𝖰(t) + ∫₀^t(−λ̇)𝖣 ≤ 𝖰(0) + 2C_⋆∫₀^t⟨τ⟩𝖱𝖤 + 2C_♯∫₀^t⟨τ⟩²𝖱𝖰 ,

for every `t ∈ [0,T]`. The factor `2` on the left of (E) becomes `1`: half the dissipation has
been spent absorbing P08's second term (`rem:P09-where-D`). -/
theorem EnergyScalars.integrated (hS : EnergyScalars T Nm Cstar Csharp E Q D R G dotlam) :
    ∀ t ∈ Set.Icc 0 T,
      Q t + (∫ τ in Set.Ioc 0 t, dotlam τ * D τ)
        ≤ Q 0 + 2 * Cstar * (∫ τ in Set.Ioc 0 t, jbr τ * R τ * E τ)
          + 2 * Csharp * ∫ τ in Set.Ioc 0 t, jbr τ ^ (2 : ℝ) * R τ * Q τ := by
  intro t ht
  obtain ⟨ht0, htT⟩ := ht
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right htT
  have hmem : ∀ τ ∈ Set.Ioc (0 : ℝ) t, τ ∈ Set.Icc (0 : ℝ) T :=
    fun τ hτ => ⟨hτ.1.le, hτ.2.trans htT⟩
  -- integrability, transported to the shorter interval
  have iER : IntegrableOn (fun τ => jbr τ * R τ * E τ) (Set.Ioc 0 t) volume :=
    hS.intER.mono_set hsub
  have iQR : IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * R τ * Q τ) (Set.Ioc 0 t) volume :=
    hS.intQR.mono_set hsub
  have iD : IntegrableOn (fun τ => dotlam τ * D τ) (Set.Ioc 0 t) volume :=
    hS.intD.mono_set hsub
  have iG : IntegrableOn G (Set.Ioc 0 t) volume := hS.intG.mono_set hsub
  -- the majorant, in the *scaled* shape the forcing field states
  have hmajeq : (fun τ => 2 * Cstar * jbr τ * R τ * E τ
        + 2 * Csharp * jbr τ ^ (2 : ℝ) * R τ * Q τ + dotlam τ * D τ)
      = fun τ => 2 * Cstar * (jbr τ * R τ * E τ)
        + 2 * Csharp * (jbr τ ^ (2 : ℝ) * R τ * Q τ) + dotlam τ * D τ := by
    funext τ; ring
  have iAdd1 : IntegrableOn (fun τ => 2 * Cstar * (jbr τ * R τ * E τ)) (Set.Ioc 0 t) volume :=
    iER.const_mul _
  have iAdd2 : IntegrableOn (fun τ => 2 * Csharp * (jbr τ ^ (2 : ℝ) * R τ * Q τ))
      (Set.Ioc 0 t) volume := iQR.const_mul _
  have iSum : IntegrableOn (fun τ => 2 * Cstar * (jbr τ * R τ * E τ)
      + 2 * Csharp * (jbr τ ^ (2 : ℝ) * R τ * Q τ)) (Set.Ioc 0 t) volume := iAdd1.add iAdd2
  have iMaj : IntegrableOn (fun τ => 2 * Cstar * (jbr τ * R τ * E τ)
      + 2 * Csharp * (jbr τ ^ (2 : ℝ) * R τ * Q τ) + dotlam τ * D τ) (Set.Ioc 0 t) volume :=
    iSum.add iD
  have iMaj' : IntegrableOn (fun τ => 2 * Cstar * jbr τ * R τ * E τ
      + 2 * Csharp * jbr τ ^ (2 : ℝ) * R τ * Q τ + dotlam τ * D τ) (Set.Ioc 0 t) volume := by
    rw [hmajeq]; exact iMaj
  -- integrate the pointwise forcing bound
  have hstep : (∫ τ in Set.Ioc (0 : ℝ) t, 2 * G τ)
      ≤ ∫ τ in Set.Ioc (0 : ℝ) t, (2 * Cstar * jbr τ * R τ * E τ
          + 2 * Csharp * jbr τ ^ (2 : ℝ) * R τ * Q τ + dotlam τ * D τ) :=
    setIntegral_mono_on (iG.const_mul 2) iMaj' measurableSet_Ioc
      fun τ hτ => hS.forcing τ (hmem τ hτ)
  -- evaluate both sides
  have hleft : (∫ τ in Set.Ioc (0 : ℝ) t, 2 * G τ) = 2 * ∫ τ in Set.Ioc (0 : ℝ) t, G τ :=
    integral_const_mul 2 G
  have hright : (∫ τ in Set.Ioc (0 : ℝ) t, (2 * Cstar * jbr τ * R τ * E τ
        + 2 * Csharp * jbr τ ^ (2 : ℝ) * R τ * Q τ + dotlam τ * D τ))
      = 2 * Cstar * (∫ τ in Set.Ioc (0 : ℝ) t, jbr τ * R τ * E τ)
        + 2 * Csharp * (∫ τ in Set.Ioc (0 : ℝ) t, jbr τ ^ (2 : ℝ) * R τ * Q τ)
        + ∫ τ in Set.Ioc (0 : ℝ) t, dotlam τ * D τ := by
    rw [hmajeq, integral_add iSum iD, integral_add iAdd1 iAdd2, integral_const_mul,
      integral_const_mul]
  rw [hleft, hright] at hstep
  have henergy := hS.energy t ⟨ht0, htT⟩
  linarith

/-- **`eq:P09-Mineq`, Steps 2–3 of `thm:P09-master`.** With `𝓜 := sSup (𝖤 '' [0,T])`,

    𝓜² ≤ N_m𝖰(0) + (2N_mC_⋆I₁)𝓜 + (2N_mC_♯I₂)𝓜² ,   I_j := ∫₀^T⟨τ⟩^j𝖱 .

Step 2 majorizes `𝖤 ≤ 𝓜` and `𝖰 ≤ 𝖤² ≤ 𝓜²` under the two integrals and enlarges `(0,t]` to
`(0,T]` (both by nonnegativity of `⟨τ⟩^j𝖱`); Step 3 drops the nonnegative dissipation term,
applies `𝖤² ≤ N_m𝖰`, and takes the supremum over `t` of a right-hand side that no longer sees
`t`. `le_csSup`/`csSup_le` both consume `bddE`. -/
theorem EnergyScalars.sq_sup_le (hS : EnergyScalars T Nm Cstar Csharp E Q D R G dotlam) :
    sSup (E '' Set.Icc 0 T) ^ 2
      ≤ Nm * Q 0 + (2 * Nm * Cstar * ∫ τ in Set.Ioc 0 T, jbr τ * R τ) * sSup (E '' Set.Icc 0 T)
        + (2 * Nm * Csharp * ∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * R τ)
          * sSup (E '' Set.Icc 0 T) ^ 2 := by
  set M : ℝ := sSup (E '' Set.Icc 0 T) with hM
  set I₁ : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, jbr τ * R τ with hI₁
  set I₂ : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, jbr τ ^ (2 : ℝ) * R τ with hI₂
  have h0T : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_refl 0, hS.hT⟩
  have hEM : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ M := fun t ht => le_csSup hS.bddE ⟨t, ht, rfl⟩
  have hMnn : (0 : ℝ) ≤ M := le_trans (hS.Enn 0 h0T) (hEM 0 h0T)
  have hNm0 : (0 : ℝ) ≤ Nm := le_trans zero_le_one hS.hNm
  -- the two nonnegative weights, on the interval where the sign clauses hold
  have hmemT : ∀ τ ∈ Set.Ioc (0 : ℝ) T, τ ∈ Set.Icc (0 : ℝ) T := fun τ hτ => ⟨hτ.1.le, hτ.2⟩
  have hw1 : ∀ τ ∈ Set.Ioc (0 : ℝ) T, (0 : ℝ) ≤ jbr τ * R τ :=
    fun τ hτ => mul_nonneg (jbr_pos τ).le (hS.Rnn τ (hmemT τ hτ))
  have hw2 : ∀ τ ∈ Set.Ioc (0 : ℝ) T, (0 : ℝ) ≤ jbr τ ^ (2 : ℝ) * R τ :=
    fun τ hτ => mul_nonneg (Real.rpow_nonneg (jbr_pos τ).le _) (hS.Rnn τ (hmemT τ hτ))
  have hI₁nn : (0 : ℝ) ≤ I₁ := setIntegral_nonneg measurableSet_Ioc hw1
  have hI₂nn : (0 : ℝ) ≤ I₂ := setIntegral_nonneg measurableSet_Ioc hw2
  -- the `t`-free right-hand side
  set A : ℝ := Nm * Q 0 + (2 * Nm * Cstar * I₁) * M + (2 * Nm * Csharp * I₂) * M ^ 2 with hA
  have hAnn : (0 : ℝ) ≤ A := by
    have h1 : (0 : ℝ) ≤ Nm * Q 0 := mul_nonneg hNm0 (hS.Qnn 0 h0T)
    have h2 : (0 : ℝ) ≤ (2 * Nm * Cstar * I₁) * M :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNm0) hS.hCstar) hI₁nn) hMnn
    have h3 : (0 : ℝ) ≤ (2 * Nm * Csharp * I₂) * M ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNm0) hS.hCsharp) hI₂nn)
        (sq_nonneg M)
    rw [hA]; linarith
  -- every `𝖤(t)` is bounded by `√A`
  have hkey : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ Real.sqrt A := by
    intro t ht
    obtain ⟨ht0, htT⟩ := ht
    have hmem : ∀ τ ∈ Set.Ioc (0 : ℝ) t, τ ∈ Set.Icc (0 : ℝ) T :=
      fun τ hτ => ⟨hτ.1.le, hτ.2.trans htT⟩
    have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right htT
    -- Step 2: majorize the two forcing integrals
    have hER : (∫ τ in Set.Ioc (0 : ℝ) t, jbr τ * R τ * E τ) ≤ I₁ * M :=
      setIntegral_weight_mul_le htT hw1 hMnn (fun τ hτ => hEM τ (hmem τ hτ)) hS.intI1
        (hS.intER.mono_set hsub)
    have hQM : ∀ τ ∈ Set.Ioc (0 : ℝ) t, Q τ ≤ M ^ 2 := by
      intro τ hτ
      exact le_trans (hS.QE τ (hmem τ hτ))
        (pow_le_pow_left₀ (hS.Enn τ (hmem τ hτ)) (hEM τ (hmem τ hτ)) 2)
    have hQR : (∫ τ in Set.Ioc (0 : ℝ) t, jbr τ ^ (2 : ℝ) * R τ * Q τ) ≤ I₂ * M ^ 2 :=
      setIntegral_weight_mul_le htT hw2 (sq_nonneg M) hQM hS.intI2 (hS.intQR.mono_set hsub)
    -- Step 3: drop the dissipation, return to `𝖤`
    have hDnn : (0 : ℝ) ≤ ∫ τ in Set.Ioc (0 : ℝ) t, dotlam τ * D τ :=
      setIntegral_nonneg measurableSet_Ioc fun τ hτ =>
        mul_nonneg (hS.dlnn τ (hmem τ hτ)) (hS.Dnn τ (hmem τ hτ))
    have hint := hS.integrated t ⟨ht0, htT⟩
    have m1 : 2 * Cstar * (∫ τ in Set.Ioc (0 : ℝ) t, jbr τ * R τ * E τ)
        ≤ 2 * Cstar * (I₁ * M) :=
      mul_le_mul_of_nonneg_left hER (by linarith [hS.hCstar])
    have m2 : 2 * Csharp * (∫ τ in Set.Ioc (0 : ℝ) t, jbr τ ^ (2 : ℝ) * R τ * Q τ)
        ≤ 2 * Csharp * (I₂ * M ^ 2) :=
      mul_le_mul_of_nonneg_left hQR (by linarith [hS.hCsharp])
    have hQt : Q t ≤ Q 0 + 2 * Cstar * (I₁ * M) + 2 * Csharp * (I₂ * M ^ 2) := by linarith
    have hEt : E t ^ 2 ≤ A := by
      have hEQ := hS.EQ t ⟨ht0, htT⟩
      have : Nm * Q t ≤ Nm * (Q 0 + 2 * Cstar * (I₁ * M) + 2 * Csharp * (I₂ * M ^ 2)) :=
        mul_le_mul_of_nonneg_left hQt hNm0
      rw [hA]; nlinarith [hEQ, this]
    calc E t = Real.sqrt (E t ^ 2) := (Real.sqrt_sq (hS.Enn t ⟨ht0, htT⟩)).symm
      _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hEt
  -- take the supremum and square
  have hMle : M ≤ Real.sqrt A := by
    rw [hM]
    refine csSup_le ⟨E 0, ⟨0, h0T, rfl⟩⟩ ?_
    rintro x ⟨t, ht, rfl⟩
    exact hkey t ht
  have : M ^ 2 ≤ Real.sqrt A ^ 2 := pow_le_pow_left₀ hMnn hMle 2
  rw [Real.sq_sqrt hAnn] at this
  exact this

/-- **`eq:P09-master`, Step 4 of `thm:P09-master` (close).**

    Ener_ε(T) = sSup (𝖤 '' [0,T]) ≤ 2√(N_m)·𝖤(0) + 4N_mC_⋆∫₀^T⟨τ⟩𝖱 ,

under the smallness `eq:P09-small2`, `4N_mC_♯∫₀^T⟨τ⟩²𝖱 ≤ 1`.

`AnalysisBase.QuadraticClosure.quadratic_closure` at `M := sSup (𝖤''[0,T])`, `A := N_m𝖰(0)`,
`θ₁ := 2N_mC_⋆I₁`, `θ₂ := 2N_mC_♯I₂` — where `θ₂ ≤ ½` **is** the smallness hypothesis — followed
by `√(N_m𝖰(0)) ≤ √(N_m)𝖤(0)` from `QE` at `t = 0`. -/
theorem EnergyScalars.sup_le (hS : EnergyScalars T Nm Cstar Csharp E Q D R G dotlam)
    (hsmall : 4 * Nm * Csharp * (∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * R τ) ≤ 1) :
    sSup (E '' Set.Icc 0 T)
      ≤ 2 * Real.sqrt Nm * E 0 + 4 * Nm * Cstar * ∫ τ in Set.Ioc 0 T, jbr τ * R τ := by
  set M : ℝ := sSup (E '' Set.Icc 0 T) with hM
  set I₁ : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, jbr τ * R τ with hI₁
  set I₂ : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, jbr τ ^ (2 : ℝ) * R τ with hI₂
  have h0T : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_refl 0, hS.hT⟩
  have hEM : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ M := fun t ht => le_csSup hS.bddE ⟨t, ht, rfl⟩
  have hMnn : (0 : ℝ) ≤ M := le_trans (hS.Enn 0 h0T) (hEM 0 h0T)
  have hNm0 : (0 : ℝ) ≤ Nm := le_trans zero_le_one hS.hNm
  have hmemT : ∀ τ ∈ Set.Ioc (0 : ℝ) T, τ ∈ Set.Icc (0 : ℝ) T := fun τ hτ => ⟨hτ.1.le, hτ.2⟩
  have hw1 : ∀ τ ∈ Set.Ioc (0 : ℝ) T, (0 : ℝ) ≤ jbr τ * R τ :=
    fun τ hτ => mul_nonneg (jbr_pos τ).le (hS.Rnn τ (hmemT τ hτ))
  have hw2 : ∀ τ ∈ Set.Ioc (0 : ℝ) T, (0 : ℝ) ≤ jbr τ ^ (2 : ℝ) * R τ :=
    fun τ hτ => mul_nonneg (Real.rpow_nonneg (jbr_pos τ).le _) (hS.Rnn τ (hmemT τ hτ))
  have hI₁nn : (0 : ℝ) ≤ I₁ := setIntegral_nonneg measurableSet_Ioc hw1
  have hI₂nn : (0 : ℝ) ≤ I₂ := setIntegral_nonneg measurableSet_Ioc hw2
  have hQ0nn : (0 : ℝ) ≤ Q 0 := hS.Qnn 0 h0T
  have hE0nn : (0 : ℝ) ≤ E 0 := hS.Enn 0 h0T
  -- the closure's four inputs
  have hAnn : (0 : ℝ) ≤ Nm * Q 0 := mul_nonneg hNm0 hQ0nn
  have hθ₁nn : (0 : ℝ) ≤ 2 * Nm * Cstar * I₁ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNm0) hS.hCstar) hI₁nn
  have hθ₂nn : (0 : ℝ) ≤ 2 * Nm * Csharp * I₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNm0) hS.hCsharp) hI₂nn
  have hθ₂half : 2 * Nm * Csharp * I₂ ≤ 1 / 2 := by linarith
  have hclose := QuadraticClosure.quadratic_closure hMnn hAnn hθ₁nn hθ₂nn hθ₂half hS.sq_sup_le
  -- `√(N_m 𝖰(0)) ≤ √(N_m) 𝖤(0)`
  have hsqrt : Real.sqrt (Nm * Q 0) ≤ Real.sqrt Nm * E 0 := by
    have h1 : Nm * Q 0 ≤ Nm * E 0 ^ 2 := mul_le_mul_of_nonneg_left (hS.QE 0 h0T) hNm0
    calc Real.sqrt (Nm * Q 0)
        ≤ Real.sqrt (Nm * E 0 ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt Nm * E 0 := by
          rw [Real.sqrt_mul hNm0, Real.sqrt_sq hE0nn]
  linarith

/-- **`eq:P09-master-diss`, Step 5 of `thm:P09-master`.**

    ∫₀^T(−λ̇)𝖣 ≤ 𝖤(0)² + 2C_⋆·Ener_ε(T)·∫₀^T⟨τ⟩𝖱 + 2C_♯·Ener_ε(T)²·∫₀^T⟨τ⟩²𝖱 .

`eq:P09-collected` at `t = T`, dropping the nonnegative `𝖰(T)` from the left and using
`𝖰(0) ≤ 𝖤(0)²` together with the Step-2 majorizations. Stated **in conclusion position**
(`rem:P09-diss-finite`): the finiteness of the left side is the hypothesis `intD`, and the bound
is what P09 re-exports. -/
theorem EnergyScalars.dissipation_le (hS : EnergyScalars T Nm Cstar Csharp E Q D R G dotlam) :
    (∫ τ in Set.Ioc 0 T, dotlam τ * D τ)
      ≤ E 0 ^ 2 + 2 * Cstar * sSup (E '' Set.Icc 0 T) * (∫ τ in Set.Ioc 0 T, jbr τ * R τ)
        + 2 * Csharp * sSup (E '' Set.Icc 0 T) ^ 2
          * ∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * R τ := by
  set M : ℝ := sSup (E '' Set.Icc 0 T) with hM
  set I₁ : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, jbr τ * R τ with hI₁
  set I₂ : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, jbr τ ^ (2 : ℝ) * R τ with hI₂
  have h0T : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_refl 0, hS.hT⟩
  have hTT : T ∈ Set.Icc (0 : ℝ) T := ⟨hS.hT, le_refl T⟩
  have hEM : ∀ t ∈ Set.Icc (0 : ℝ) T, E t ≤ M := fun t ht => le_csSup hS.bddE ⟨t, ht, rfl⟩
  have hMnn : (0 : ℝ) ≤ M := le_trans (hS.Enn 0 h0T) (hEM 0 h0T)
  have hmem : ∀ τ ∈ Set.Ioc (0 : ℝ) T, τ ∈ Set.Icc (0 : ℝ) T := fun τ hτ => ⟨hτ.1.le, hτ.2⟩
  have hw1 : ∀ τ ∈ Set.Ioc (0 : ℝ) T, (0 : ℝ) ≤ jbr τ * R τ :=
    fun τ hτ => mul_nonneg (jbr_pos τ).le (hS.Rnn τ (hmem τ hτ))
  have hw2 : ∀ τ ∈ Set.Ioc (0 : ℝ) T, (0 : ℝ) ≤ jbr τ ^ (2 : ℝ) * R τ :=
    fun τ hτ => mul_nonneg (Real.rpow_nonneg (jbr_pos τ).le _) (hS.Rnn τ (hmem τ hτ))
  have hER : (∫ τ in Set.Ioc (0 : ℝ) T, jbr τ * R τ * E τ) ≤ I₁ * M :=
    setIntegral_weight_mul_le (le_refl T) hw1 hMnn (fun τ hτ => hEM τ (hmem τ hτ)) hS.intI1
      hS.intER
  have hQM : ∀ τ ∈ Set.Ioc (0 : ℝ) T, Q τ ≤ M ^ 2 := fun τ hτ =>
    le_trans (hS.QE τ (hmem τ hτ))
      (pow_le_pow_left₀ (hS.Enn τ (hmem τ hτ)) (hEM τ (hmem τ hτ)) 2)
  have hQR : (∫ τ in Set.Ioc (0 : ℝ) T, jbr τ ^ (2 : ℝ) * R τ * Q τ) ≤ I₂ * M ^ 2 :=
    setIntegral_weight_mul_le (le_refl T) hw2 (sq_nonneg M) hQM hS.intI2 hS.intQR
  have hint := hS.integrated T hTT
  have m1 : 2 * Cstar * (∫ τ in Set.Ioc (0 : ℝ) T, jbr τ * R τ * E τ)
      ≤ 2 * Cstar * (I₁ * M) :=
    mul_le_mul_of_nonneg_left hER (by linarith [hS.hCstar])
  have m2 : 2 * Csharp * (∫ τ in Set.Ioc (0 : ℝ) T, jbr τ ^ (2 : ℝ) * R τ * Q τ)
      ≤ 2 * Csharp * (I₂ * M ^ 2) :=
    mul_le_mul_of_nonneg_left hQR (by linarith [hS.hCsharp])
  have hQT : (0 : ℝ) ≤ Q T := hS.Qnn T hTT
  have hQ0 : Q 0 ≤ E 0 ^ 2 := hS.QE 0 h0T
  calc (∫ τ in Set.Ioc (0 : ℝ) T, dotlam τ * D τ)
      ≤ E 0 ^ 2 + 2 * Cstar * (I₁ * M) + 2 * Csharp * (I₂ * M ^ 2) := by linarith
    _ = E 0 ^ 2 + 2 * Cstar * M * I₁ + 2 * Csharp * M ^ 2 * I₂ := by ring

end LandauDamping.EnergyBootstrap
