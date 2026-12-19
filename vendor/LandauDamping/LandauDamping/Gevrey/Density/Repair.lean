/-
# `def:P10-Kern`, `eq:P11-Kflat` and `prop:P11-volterra-flat` — the repaired Volterra kernel

This file carries P11 items 26a and 26: the two density kernels of the repaired model and the
identity that puts `ρ̂_ε` in Volterra form at the **`ε`-independent** kernel `K`.

* `Density.Kern W f̂⁰ u k = −u|k|²Ŵ(k)f̂⁰(ku)` is P10's `def:P10-Kern`. **P10 never landed it** —
  `f0hat` occurs nowhere under `LandauDamping/Volterra/` — so it is built here, where its first
  three consumers (items 27, 28, 30) live. It is also what discharges the `hK` hypothesis of
  `Volterra.Resolvent.volterra_solve`, which is the other reason P10 wanted it.
* `Density.Kflat ε W f̂⁰ u k = −Π_ε(k)Ŵ(k)∫Θ_ε(w)(k·(ku−w))f̂⁰(ku−w) dw` is `eq:P11-Kflat`, the
  kernel of the repaired equation. Its leading sign is the one P10's blueprint math-check
  re-derived; the `+` of `eq:P10-volterra-verbatim` is false and is not transcribed here.
* `Density.volterra_flat` is `prop:P11-volterra-flat` / `eq:P11-D-exact-flat`.

**The `t`-dependence collapses, and that is the whole content.** After the substitution `ξ = kt−w`
the variable `t` survives nowhere: `Θ_ε(w)` does not see it, and `Π_ε(k)` is a `k`-only factor.
This is exactly the step at which the *unrepaired* computation fails, because there the integrand
carries `σ_ε(k,ξ) = σ_ε(k,kt−w)`.

⚠ **`prop:P11-volterra-flat` is stated here as an implication from a named hypothesis, not derived
from a formalized profile equation.** `_formalization/deferrals.yaml#MATH-P10-regprofile` records
that `eq:reg-profile` has no concrete Lean realization in this repository: nothing glues
`RegularizedVP.RegularizedOperators` to the concrete `FieldTrace` operators. So `volterra_flat`
carries the mild formulation as the hypothesis `hprofile`, written out at the *symbol* level
(P10 `lem:P10-bg-symbol` composed with `eq:P11-Jflat-symbol`), and proves the collapse. Closing
`MATH-P10-regprofile` would make this statement unconditional; it is the first consumer for which
that is true, and it is not P11's item to close.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Pairing
import LandauDamping.Base.GevreySymbol.GaussAbsorption
import LandauDamping.Base.FieldTrace.Defs

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## The real coordinate pairing

`Kflat`'s integrand pairs the lattice vector `k` with a velocity frequency through the *real*
inner product, which on `EuclideanSpace ℝ (Fin d)` is the plain coordinate sum. The one-line
bridge is stated once here because both item 26's proof and item 27's gradient bound use it. -/

/-- `⟪x, y⟫_ℝ = ∑_j x_j y_j` on `EuclideanSpace ℝ (Fin d)`. -/
theorem real_inner_eq_sum (x y : EuclideanSpace ℝ (Fin d)) :
    (inner ℝ x y : ℝ) = ∑ j : Fin d, x j * y j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [inner]; ring

/-! ## `def:P10-Kern` — the `ε`-independent kernel (item 26a) -/

/-- **`def:P10-Kern` (`eq:P10-Kern`) — P11 item 26a, P10's unlanded item 15.**

`K(u,k) = −u|k|²Ŵ(k)f̂⁰(ku)`, the `ε`-independent convolution kernel at which P10's Layers A–C —
and in particular `ass:P10-resolvent` exactly as written — apply to the repaired model. -/
noncomputable def Kern (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (u : ℝ) (k : LatticeVec d) : ℂ :=
  -(u : ℂ) * ((latticeNorm k ^ 2 : ℝ) : ℂ) * W k * f0hat (u • latticeToEuclidean k)

theorem Kern_def (W : LatticeVec d → ℂ) (f0hat : EuclideanSpace ℝ (Fin d) → ℂ)
    (u : ℝ) (k : LatticeVec d) :
    Kern W f0hat u k
      = -(u : ℂ) * ((latticeNorm k ^ 2 : ℝ) : ℂ) * W k * f0hat (u • latticeToEuclidean k) := rfl

/-- **`eq:P10-Kern-bdd`.** On a bounded time window the kernel is bounded, mode by mode:

`|K(u,k)| ≤ T·|k|²·|Ŵ(k)|·M` for `u ∈ [0,T]`, whenever `|f̂⁰| ≤ M` pointwise.

**Fidelity.** The `L^∞` bound on `f̂⁰` is the hypothesis `hf0`, not a consequence of `f⁰ ∈ L¹` and
`ass:P00-potential`: the latter is `not-formalized` in this repository (P10's item 15 row), and
carrying it as a hypothesis is the established convention here.

**A strengthening over the blueprint's signature**, recorded rather than silently taken: the
blueprint carried a decay hypothesis `hW'` on `Ŵ` and a nonvanishing hypothesis `hk : k ≠ 0`, and
the bound above uses neither — `|Ŵ(k)|` appears on the right-hand side unmodified, and `k = 0`
makes both sides `0`. Same convention as items 20 and 25, which also dropped hypotheses their
statements did not consume. -/
theorem norm_Kern_le {M : ℝ} (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf0 : ∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0hat ζ‖ ≤ M) {T : ℝ} (hT : 0 ≤ T)
    (k : LatticeVec d) :
    ∀ u ∈ Set.Icc (0 : ℝ) T, ‖Kern W f0hat u k‖ ≤ T * latticeNorm k ^ 2 * ‖W k‖ * M := by
  intro u hu
  obtain ⟨hu0, huT⟩ := hu
  have hM0 : (0 : ℝ) ≤ M := le_trans (norm_nonneg _) (hf0 0)
  have hnorm : ‖Kern W f0hat u k‖
      = u * latticeNorm k ^ 2 * ‖W k‖ * ‖f0hat (u • latticeToEuclidean k)‖ := by
    rw [Kern_def, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ latticeNorm k ^ 2)]
  rw [hnorm]
  have hk2 : (0 : ℝ) ≤ latticeNorm k ^ 2 := by positivity
  have h1 : u * latticeNorm k ^ 2 * ‖W k‖ ≤ T * latticeNorm k ^ 2 * ‖W k‖ := by
    have : u * latticeNorm k ^ 2 ≤ T * latticeNorm k ^ 2 :=
      mul_le_mul_of_nonneg_right huT hk2
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have h2 : ‖f0hat (u • latticeToEuclidean k)‖ ≤ M := hf0 _
  have h3 : (0 : ℝ) ≤ u * latticeNorm k ^ 2 * ‖W k‖ := by positivity
  have h4 : (0 : ℝ) ≤ T * latticeNorm k ^ 2 * ‖W k‖ := by positivity
  calc u * latticeNorm k ^ 2 * ‖W k‖ * ‖f0hat (u • latticeToEuclidean k)‖
      ≤ u * latticeNorm k ^ 2 * ‖W k‖ * M := mul_le_mul_of_nonneg_left h2 h3
    _ ≤ T * latticeNorm k ^ 2 * ‖W k‖ * M := mul_le_mul_of_nonneg_right h1 hM0

/-- The kernel slice `u ↦ K(u,k)` is measurable, given measurability of `f̂⁰`. The composition
`u ↦ u • latticeToEuclidean k` is continuous, so the only input is `hmeas`. -/
theorem measurable_Kern {W : LatticeVec d → ℂ} {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    (hmeas : Measurable f0hat) (k : LatticeVec d) :
    Measurable fun u : ℝ => Kern W f0hat u k := by
  have hsmul : Continuous fun u : ℝ => u • latticeToEuclidean k :=
    continuous_id.smul continuous_const
  have h1 : Measurable fun u : ℝ => f0hat (u • latticeToEuclidean k) :=
    hmeas.comp hsmul.measurable
  have h2 : Measurable fun u : ℝ => (-(u : ℂ)) := Complex.measurable_ofReal.neg
  exact ((h2.mul measurable_const).mul measurable_const).mul h1

/-- **`eq:P10-Kern-bdd`, the `L¹` corollary.** `K(·,k) ∈ L^∞(0,T) ⊆ L¹(0,T)`.

This is the form `Volterra.Resolvent.volterra_solve` consumes as its `hK` hypothesis, which is the
second reason P10 wanted `def:P10-Kern`.

**A measurability hypothesis on `f̂⁰` is carried explicitly**: the blueprint's signature omitted it,
and it is not implied by `hf0` — a bounded function need not be measurable, and without it the
Bochner integral of the slice is the junk value `0` while the statement claims integrability. -/
theorem integrableOn_Kern {M : ℝ} (W : LatticeVec d → ℂ) {f0hat : EuclideanSpace ℝ (Fin d) → ℂ}
    (hmeas : Measurable f0hat) (hf0 : ∀ ζ : EuclideanSpace ℝ (Fin d), ‖f0hat ζ‖ ≤ M) {T : ℝ}
    (hT : 0 ≤ T) (k : LatticeVec d) :
    IntegrableOn (fun u => Kern W f0hat u k) (Set.Ioc 0 T) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine Integrable.mono' (integrable_const (T * latticeNorm k ^ 2 * ‖W k‖ * M))
    ((measurable_Kern hmeas k).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact norm_Kern_le W hf0 hT k u ⟨hu.1.le, hu.2⟩

/-! ## `eq:P11-Kflat` — the repaired kernel (item 26) -/

/-- **`eq:P11-Kflat` — P11 item 26.**

`K^♭_ε(u,k) = −Π_ε(k)Ŵ(k)∫Θ_ε(w)(k·(ku−w))f̂⁰(ku−w) dw`.

⚠ **The leading sign is derived, not transcribed.** P10's blueprint math-check re-derived
`K(u,k) = −u|k|²Ŵ(k)f̂⁰(ku)` and the `+` of `ρ̂ = H + K∗ρ̂` independently and found the first-pass
`+` of `eq:P10-volterra-verbatim` **false**; the minus above is that re-derivation. The two `i`'s
of P10 `eq:P10-two-i` cancel — `(−ik)·(i(ξ−kτ)) = +k·(ξ−kτ)` — and it is the Duhamel minus that
produces the `+` in front of the convolution in `eq:P11-D-exact-flat`. -/
noncomputable def Kflat (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) (u : ℝ) (k : LatticeVec d) : ℂ :=
  -(Pieps ε k : ℂ) * W k * ∫ w : EuclideanSpace ℝ (Fin d),
    (thetaepsHeat ε w : ℂ)
      * ((inner ℝ (latticeToEuclidean k) (u • latticeToEuclidean k - w) : ℝ) : ℂ)
      * f0hat (u • latticeToEuclidean k - w)

theorem Kflat_def (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) (u : ℝ) (k : LatticeVec d) :
    Kflat ε W f0hat u k
      = -(Pieps ε k : ℂ) * W k * ∫ w : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε w : ℂ)
            * ((inner ℝ (latticeToEuclidean k) (u • latticeToEuclidean k - w) : ℝ) : ℂ)
            * f0hat (u • latticeToEuclidean k - w) := rfl

/-- **`eq:P11-Kflat-diff-vanish`.** Above the cutoff the repaired kernel vanishes identically:
`Π_ε(k) = 0` kills it, so there the defect `K^♭_ε − K` is exactly `−K`. -/
theorem Kflat_eq_zero_of_lt {ε : ℝ} (W : LatticeVec d → ℂ)
    (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) (u : ℝ) {k : LatticeVec d}
    (hk : ε⁻¹ < latticeNorm k) : Kflat ε W f0hat u k = 0 := by
  rw [Kflat_def, Pieps_eq_zero_of_lt hk]
  simp

/-- **`prop:P11-volterra-flat`'s convolution clause, by construction.** `K^♭_ε(t−τ,k)` depends on
`(t,τ)` only through `t−τ`: the two arguments enter the kernel through their difference and
nowhere else, so equal differences give equal values. -/
theorem Kflat_depends_only_on_sub (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) (k : LatticeVec d) {t tau t' tau' : ℝ}
    (h : t - tau = t' - tau') :
    Kflat ε W f0hat (t - tau) k = Kflat ε W f0hat (t' - tau') k := by rw [h]

/-! ## The background-response trace, and the collapse -/

/-- **The trace at `η = kt` of `J^♭_ε` applied to the background-response term**, written by its
symbol: `eq:P11-Jflat-symbol` composed with P10 `lem:P10-bg-symbol`, with the field symbol
`Ê(τ,k) = −ikŴ(k)ρ̂(τ,k)` left in the abstract form `CylinderFourier.fieldSymbol`.

Isolated as a definition so that item 26's hypothesis `hprofile` names a *formula*, in the same
way `hHin` (item 14) and `hsplit` (item 22) do, rather than hiding the profile equation's content
inside an opaque abbreviation. -/
noncomputable def bgTrace (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (t tau : ℝ) (k : LatticeVec d) : ℂ :=
  (Pieps ε k : ℂ) * ∫ xi : EuclideanSpace ℝ (Fin d),
    (thetaepsHeat ε (t • latticeToEuclidean k - xi) : ℂ)
      * cdot (fieldSymbol W (rho tau) k)
          ((Complex.I : ℂ) • cvec (xi - tau • latticeToEuclidean k))
      * f0hat (xi - tau • latticeToEuclidean k)

/-- The pairing of the field symbol against `i(ξ−kτ)`: the two `i`'s cancel (P10 `eq:P10-two-i`)
and what is left is the *real* coordinate pairing of `k` with `ξ−kτ`, times the two scalars.

`Ê(τ,k)·(i v) = Ŵ(k)ρ̂(τ,k)·(k·v)`, with no residual sign and no conjugation — `cdot` is the
bilinear pairing, deliberately not `inner`, precisely so this step cannot silently conjugate. -/
theorem cdot_fieldSymbol_smul_I (W rhoh : LatticeVec d → ℂ) (k : LatticeVec d)
    (v : EuclideanSpace ℝ (Fin d)) :
    cdot (fieldSymbol W rhoh k) ((Complex.I : ℂ) • cvec v)
      = W k * rhoh k * ((inner ℝ (latticeToEuclidean k) v : ℝ) : ℂ) := by
  have hII : -Complex.I * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [cdot, real_inner_eq_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fieldSymbol_apply, PiLp.smul_apply, cvec_apply, smul_eq_mul,
    latticeToEuclidean_apply]
  have hexp : (-Complex.I * ((k j : ℤ) : ℂ) * W k * rhoh k) * (Complex.I * ((v j : ℝ) : ℂ))
      = (-Complex.I * Complex.I)
          * (W k * rhoh k * (((k j : ℤ) : ℂ) * ((v j : ℝ) : ℂ))) := by ring
  rw [hexp, hII, one_mul]
  push_cast
  ring

/-- **The collapse — `prop:P11-volterra-flat` Step 3, and the entire content of the repair.**

`⟨J^♭_ε Φ(τ)⟩_k(kt) = −K^♭_ε(t−τ,k)·ρ̂(τ,k)`,

so the background-response term is a *convolution* in `t−τ`. After the substitution `ξ = kt−w`
the variable `t` survives nowhere: `Θ_ε(w)` does not see it and `Π_ε(k)` is a `k`-only factor.
This is exactly the step at which the unrepaired computation fails, whose integrand carries
`σ_ε(k,ξ) = σ_ε(k,kt−w)` and therefore keeps a bare `t`.

Route: `cdot_fieldSymbol_smul_I` for the two `i`'s, then the negation-and-translation invariance
of the Lebesgue integral (`integral_sub_left_eq_self`), then the `ξ`-free scalars leave the
integral. No integrability hypothesis is needed: the change of variables is an isometry of the
measure, so both sides are the junk value `0` together on the divergent branch. -/
theorem bgTrace_eq_neg_Kflat_mul (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) (rho : ℝ → LatticeVec d → ℂ)
    (t tau : ℝ) (k : LatticeVec d) :
    bgTrace ε W f0hat rho t tau k = -(Kflat ε W f0hat (t - tau) k * rho tau k) := by
  classical
  set v : EuclideanSpace ℝ (Fin d) := latticeToEuclidean k with hv
  set g : EuclideanSpace ℝ (Fin d) → ℂ := fun w =>
    (thetaepsHeat ε w : ℂ)
      * (W k * rho tau k * ((inner ℝ v ((t - tau) • v - w) : ℝ) : ℂ))
      * f0hat ((t - tau) • v - w) with hg
  have hshift : ∀ xi : EuclideanSpace ℝ (Fin d),
      (t - tau) • v - (t • v - xi) = xi - tau • v := by
    intro xi
    rw [sub_smul]
    abel
  have hgshift : ∀ xi : EuclideanSpace ℝ (Fin d),
      g (t • v - xi)
        = (thetaepsHeat ε (t • v - xi) : ℂ)
            * (W k * rho tau k * ((inner ℝ v (xi - tau • v) : ℝ) : ℂ))
            * f0hat (xi - tau • v) := by
    intro xi
    rw [hg]
    simp only [hshift xi]
  have hfac : ∀ w : EuclideanSpace ℝ (Fin d), g w
      = (W k * rho tau k)
        * ((thetaepsHeat ε w : ℂ) * ((inner ℝ v ((t - tau) • v - w) : ℝ) : ℂ)
            * f0hat ((t - tau) • v - w)) := by
    intro w
    rw [hg]
    ring
  have hcov : (∫ xi : EuclideanSpace ℝ (Fin d), g (t • v - xi)) = ∫ w, g w :=
    integral_sub_left_eq_self g volume (t • v)
  rw [bgTrace, Kflat_def]
  simp_rw [cdot_fieldSymbol_smul_I, ← hv]
  rw [show (∫ xi : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (t • v - xi) : ℂ)
          * (W k * rho tau k * ((inner ℝ v (xi - tau • v) : ℝ) : ℂ))
          * f0hat (xi - tau • v))
      = ∫ xi : EuclideanSpace ℝ (Fin d), g (t • v - xi) from
    integral_congr_ae (Filter.Eventually.of_forall fun xi => (hgshift xi).symm), hcov]
  simp_rw [hfac]
  have hpull : (∫ w : EuclideanSpace ℝ (Fin d), (W k * rho tau k)
        * ((thetaepsHeat ε w : ℂ) * ((inner ℝ v ((t - tau) • v - w) : ℝ) : ℂ)
            * f0hat ((t - tau) • v - w)))
      = (W k * rho tau k) * ∫ w : EuclideanSpace ℝ (Fin d),
          ((thetaepsHeat ε w : ℂ) * ((inner ℝ v ((t - tau) • v - w) : ℝ) : ℂ)
            * f0hat ((t - tau) • v - w)) :=
    MeasureTheory.integral_const_mul _ _
  rw [hpull]
  ring

/-- **`prop:P11-volterra-flat` / `eq:P11-D-exact-flat` — P11 item 26.**

`ρ̂_ε(t,k) = H^in(t,k) + H^nl(t,k) + ∫_0^t K^♭_ε(t−τ,k)·ρ̂_ε(τ,k) dτ`,

with `K^♭_ε` a function of the time separation alone (`Kflat_depends_only_on_sub`). This is what
lets `Volterra.Resolvent.reduction` be applied at the `ε`-**independent** kernel `Kern`, after the
add-and-subtract of `eq:P11-Hdef-flat`.

⚠ **Fidelity: this is an implication from a named hypothesis, not a derivation from a formalized
profile equation.** `MATH-P10-regprofile` records that `eq:reg-profile` has no concrete Lean
realization in this repository, so P10's `ass:P10-D` is not available to be instantiated at
`J^♭_ε`. What is carried instead is `hprofile`, the mild formulation with its background-response
term written out at the symbol level — the same naming-hypothesis pattern as item 14's `hHin` and
item 22's `hsplit`, and the narrowest form in which the missing upstream input stays visible.
Closing `MATH-P10-regprofile` would make this statement unconditional, and this is the first
consumer for which that is true.

The Duhamel minus of `hprofile` is what turns into the `+` in front of the convolution: the two
`i`'s of `eq:P10-two-i` have already cancelled inside `bgTrace_eq_neg_Kflat_mul`, and `K^♭_ε`
carries the leading `−` of `eq:P11-Kflat`. -/
theorem volterra_flat (ε : ℝ) (W : LatticeVec d → ℂ)
    (f0hat : EuclideanSpace ℝ (Fin d) → ℂ) (rho Hin Hnl : ℝ → LatticeVec d → ℂ)
    (hprofile : ∀ (t : ℝ) (k : LatticeVec d), rho t k
      = Hin t k + Hnl t k - ∫ tau in Set.Ioc (0 : ℝ) t, bgTrace ε W f0hat rho t tau k)
    (t : ℝ) (k : LatticeVec d) :
    rho t k = Hin t k + Hnl t k
      + ∫ tau in Set.Ioc (0 : ℝ) t, Kflat ε W f0hat (t - tau) k * rho tau k := by
  rw [hprofile t k]
  have hint : (∫ tau in Set.Ioc (0 : ℝ) t, bgTrace ε W f0hat rho t tau k)
      = -∫ tau in Set.Ioc (0 : ℝ) t, Kflat ε W f0hat (t - tau) k * rho tau k := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun tau =>
      bgTrace_eq_neg_Kflat_mul ε W f0hat rho t tau k)
  rw [hint, sub_neg_eq_add]

end LandauDamping.Density
