import Mathlib
import AnalysisBase.FunctionSpaces.OneDimIntegralEstimates
import LandauDamping.Base.GevreySymbol.GaussAbsorption
import LandauDamping.Gevrey.Density.Splitting
import LandauDamping.Gevrey.BootstrapQuantities

/-!
# The profile quantities and the time-decay exponent — P11 items 19 (definitions) and 21 (constant)

Layer D of the density source, opened. This file carries

* **item 19's four profile quantities** (`def:P11-profiles`) — `Φ^♯`, `ϱ`, `g`, `Φ^♭` — all
  `ℝ≥0∞`-valued, and
* **item 21's decay exponent and constant** — `ν = σ - 1 - (d+1)/2`, the proof that `ν > 1`, and
  `c_ν = ∫_0^∞ ⟨τ⟩^{-ν} dτ` with its finiteness.

## Why `ℝ≥0∞`

`\formal` N1: P11 contains **no cancellation**, so `ℝ≥0∞` is the right ambient for Layers C–E and
the `L¹`-finiteness seam that cost P10 a day does not exist here. Concretely it means `Φ^♯` can be
an honest `⨆` with no `BddAbove` obligation — Mathlib's `ℝ≥0∞`-valued `iSup` has no junk value, so
the `Real.sSup`-returns-`0` trap that `MATH-P09-closure` records (and that item 12 had to carry a
hypothesis for) simply does not arise. The single exception in the packet is item 30's absorption
step, which subtracts; that is out of scope here.

## `ν > 1` is where the parameter hierarchy is spent

`ν = σ - 1 - (d+1)/2` and `ass:P01-params` gives `σ > b + d + 10` with `b > 6`, so

    ν > (b + d + 10) - 1 - (d+1)/2 = b + 8.5 + d/2 > 1.

`ν > 1` is exactly what makes `c_ν` finite, and `c_ν < ∞` is what both **row** Schur bounds of
`lem:P11-time-schur-kernels` are. `eq:P11-q-nu` fixes `q = (d+1)/2` and `ν = σ - 1 - q` to these
concrete values rather than leaving them free — `AGENTS.md`'s "normalize first".

⚠ The **column** bounds need `ν ≥ 1` for a different reason (the slice-length computation
`2·5^{b/2}⟨τ⟩^{1-ν} ≤ 2·5^{b/2}`), which is why `eq:P11-q-nu` must supply `ν > 1` and not merely
`c_ν < ∞`.
-/

open MeasureTheory
open CylinderFourier
open LandauDamping
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## Item 19 — the profile quantities (`def:P11-profiles`) -/

/-- **`def:P11-profiles`, `Φ^♯(τ,n)`** — the weighted fiber supremum of the profile at a single
mode, in `ℝ≥0∞`:

`Φ^♯(τ,n) = sup_η 𝖡(τ;n,η)·|â(τ,n,η)|`.

`ℝ≥0∞`-valued deliberately: the `⨆` then needs no `BddAbove` side condition and has no junk
value. -/
noncomputable def Phisharp (P : LDParameters d) (a : ℝ → FieldTrace.MixedCoeffField d d) (tau : ℝ)
    (n : LatticeVec d) : ℝ≥0∞ :=
  ⨆ η : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (symbolB P tau n η * ‖a tau n η‖)

/-- Each fiber value is below the supremum — the only way `Phisharp` is used. -/
theorem le_Phisharp (P : LDParameters d) (a : ℝ → FieldTrace.MixedCoeffField d d) (tau : ℝ)
    (n : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (symbolB P tau n η * ‖a tau n η‖) ≤ Phisharp P a tau n :=
  le_iSup (fun η : EuclideanSpace ℝ (Fin d) =>
    ENNReal.ofReal (symbolB P tau n η * ‖a tau n η‖)) η

/-- **`def:P11-profiles`, `ϱ(τ,ℓ)`** — the weighted density coefficient
`⟨τ⟩^b·𝒜(τ;ℓ,ℓτ)·|ρ̂(τ,ℓ)|`, the quantity `N_b` is built from. -/
noncomputable def varrho (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (tau : ℝ)
    (l : LatticeVec d) : ℝ≥0∞ :=
  ENNReal.ofReal (jbr tau ^ P.b * streamSymbolA P tau l * ‖rho tau l‖)

/-- **`def:P11-profiles`, `g(τ)`** — the `ℓ²` norm of `ϱ(τ,·)` over the punctured lattice. The
index set is `kstar = {l // l ≠ 0}`, the source's own (`LBL-P07-F4`: P11 never enlarges it). -/
noncomputable def gfun (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (tau : ℝ) : ℝ≥0∞ :=
  (∑' l : {l : LatticeVec d // l ≠ 0}, varrho P rho tau l.1 ^ 2) ^ ((1 : ℝ) / 2)

/-- **`def:P11-profiles`, `Φ^♭(τ)`** — the `ℓ²` norm in the mode of `Φ^♯(τ,·)`, over the **full**
lattice. This is the quantity `lem:P11-profiles` bounds by `Ener_ε`. -/
noncomputable def Phiflat (P : LDParameters d) (a : ℝ → FieldTrace.MixedCoeffField d d)
    (tau : ℝ) : ℝ≥0∞ :=
  (∑' n : LatticeVec d, Phisharp P a tau n ^ 2) ^ ((1 : ℝ) / 2)

/-! ## Item 21's exponent and constant -/

/-- **`eq:P11-q-nu`'s decay exponent** `ν = σ - 1 - (d+1)/2`, at the concrete `q = (d+1)/2`. -/
noncomputable def nuP (P : LDParameters d) : ℝ := P.sigma - 1 - ((d : ℝ) + 1) / 2

/-- **`ν > 1`**, from `σ > b + d + 10` and `b > 6`:
`ν > (b+d+10) - 1 - (d+1)/2 = b + 8.5 + d/2 > 1`.

This is the whole use of the parameter hierarchy in Layer D, and it is what makes `c_ν` finite. -/
theorem one_lt_nuP (P : LDParameters d) : 1 < nuP P := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
  rw [nuP]
  linarith [P.hsigma, P.hb]

/-- The Japanese bracket's real power, in the `(1+τ²)^{-ν/2}` form the one-dimensional integral
estimates of `AnalysisBase` are stated at. -/
theorem jbr_rpow_neg_eq (tau : ℝ) (nu : ℝ) :
    jbr tau ^ (-nu) = (1 + tau ^ 2) ^ (-nu / 2) := by
  rw [FieldTrace.jbr_rpow_eq, Real.norm_eq_abs, sq_abs]

/-- **`lem:P11-time-schur-kernels`'s row constant** `c_ν = ∫_0^∞ ⟨τ⟩^{-ν} dτ`.

Taken over `(0,∞)` and therefore **`T`-free** — `rem:P11-parameter-ledger` records that `T < ∞` is
used nowhere in `thm:P11-easy` and that the estimate holds at `T = ∞` with the same constant. A
`T`-dependent constant here would be worthless to the bootstrap. -/
noncomputable def cnu (P : LDParameters d) : ℝ :=
  ∫ tau in Set.Ioi (0 : ℝ), jbr tau ^ (-(nuP P))

/-- `c_ν` is finite, with the explicit majorant `1 + 1/(ν-1)`.

`AnalysisBase.OneDimIntegralEstimates.integral_one_add_sq_rpow_le` at `β = ν`, through
`jbr_rpow_neg_eq`; `ν > 1` is `one_lt_nuP`. -/
theorem cnu_le (P : LDParameters d) : cnu P ≤ 1 + 1 / (nuP P - 1) := by
  have hnu := one_lt_nuP P
  have heq : cnu P = ∫ tau in Set.Ioi (0 : ℝ), (1 + tau ^ 2) ^ (-(nuP P) / 2) := by
    rw [cnu]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun tau => jbr_rpow_neg_eq tau (nuP P))
  rw [heq]
  exact OneDimIntegralEstimates.integral_one_add_sq_rpow_le hnu

theorem cnu_nonneg (P : LDParameters d) : 0 ≤ cnu P := by
  rw [cnu]
  refine MeasureTheory.integral_nonneg fun tau => ?_
  exact Real.rpow_nonneg (jbr_pos tau).le _

/-- `c_ν`'s integrand is integrable on `(0,∞)` — the form the row Schur bounds consume. -/
theorem integrableOn_jbr_rpow_neg_nuP (P : LDParameters d) :
    IntegrableOn (fun tau : ℝ => jbr tau ^ (-(nuP P))) (Set.Ioi 0) := by
  have hnu := one_lt_nuP P
  have h := OneDimIntegralEstimates.integrableOn_one_add_sq_rpow hnu
  refine h.congr_fun (fun tau _ => (jbr_rpow_neg_eq tau (nuP P)).symm) measurableSet_Ioi

/-! ## Items 20 and 22 — the `ℓ`-sum and the majorant's data -/

/-- **`lem:P11-lsum`'s summed object** `V(τ,k) = Σ_{ℓ≠0} ⟨L⟩^{1-σ} ϱ(τ,ℓ) Φ^♯(τ,k-ℓ)`, in
`ℝ≥0∞`. The index set is the punctured lattice `kstar`, the source's own. -/
noncomputable def Vsum (P : LDParameters d) (a : ℝ → FieldTrace.MixedCoeffField d d)
    (rho : ℝ → LatticeVec d → ℂ) (tau : ℝ) (k : LatticeVec d) : ℝ≥0∞ :=
  ∑' l : {l : LatticeVec d // l ≠ 0},
    ENNReal.ofReal (mixedBracket l.1 (tau • latticeToEuclidean l.1) ^ (1 - P.sigma))
      * varrho P rho tau l.1 * Phisharp P a tau (k - l.1)

/-- **`eq:P11-Cstar`.** `C_* = 2^{σ/2}·3^σ·2·C_W` — the Peetre factor of the weight move, the `3^σ`
of the transfer, the `2` of the prefactor, and the field constant. -/
noncomputable def Cstar (P : LDParameters d) (C_W : ℝ) : ℝ :=
  2 ^ (P.sigma / 2) * 3 ^ P.sigma * 2 * C_W

theorem Cstar_nonneg (P : LDParameters d) {C_W : ℝ} (hC : 0 ≤ C_W) : 0 ≤ Cstar P C_W := by
  rw [Cstar]
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (P.sigma / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < (3 : ℝ) ^ P.sigma := Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-! ## Item 21 — the two time kernels, and the row half of their four suprema

`lem:P11-time-schur-kernels`'s `N₁`, `N₂`, with their indicators of the two time branches

    I'  = {(t,τ) : 0 ≤ τ ≤ t and (t ≤ 2τ or t ≤ 2)}      the near branch,
    II' = {(t,τ) : 0 ≤ τ, 2τ < t, 2 < t}                  the far branch, where item 18 applies.

**All four bounds are `T`-free** (`rem:P11-parameter-ledger`): they are taken over `(0,∞)`, `T < ∞`
is used nowhere in `thm:P11-easy`, and the estimate holds at `T = ∞` with the same constant. A
`T`-dependent constant here would be worthless to the bootstrap, which is why the row bounds below
are stated for **every** `T` with a right-hand side that does not mention it.

**All four suprema are landed** (rows here, columns below), and the two directions are genuinely
different mechanisms rather than one bound with its variables renamed — which is precisely why
`sec:P11-machine`(5)'s exponent error was possible: `α = (b+1)/(s−a)` passes the row supremum and
fails the column one. Rows integrate `dτ` against `c_ν < ∞` and need the **strict** `ν > 1`;
`N₁`'s column bound is the slice-length computation and needs only `ν ≥ 1`; `N₂`'s column bound
needs no slice at all. Both directions stay separate obligations. -/

/-- **`N₁`**, the near-branch time kernel of `lem:P11-time-schur-kernels`. -/
noncomputable def timeKernel1 (P : LDParameters d) (t tau : ℝ) : ℝ :=
  if 0 ≤ tau ∧ tau ≤ t ∧ (t ≤ 2 * tau ∨ t ≤ 2) then
    5 ^ (P.b / 2) * jbr tau ^ (-(nuP P))
  else 0

/-- **`N₂`**, the far-branch time kernel; the `⟨w⟩^{sα}⟨t⟩^{-2}` is item 18's output. -/
noncomputable def timeKernel2 (P : LDParameters d) (w : EuclideanSpace ℝ (Fin d))
    (t tau : ℝ) : ℝ :=
  if 0 ≤ tau ∧ 2 * tau < t ∧ 2 < t then
    Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) * jbr tau ^ (-(nuP P))
  else 0

/-- **`eq:P11-mu`.** `μ_w(t,τ) = ⟨τ⟩^{ν}·(N₁(t,τ) + N₂(w,t,τ))` — the weight that `lem:P11-majorant`
pairs against `V(τ,k)`; the `⟨τ⟩^{ν}` cancels the kernels' own `⟨τ⟩^{-ν}` and is what makes the
`ℓ`-sum's `⟨τ⟩^{-ν}` available to the Schur step instead. -/
noncomputable def muw (P : LDParameters d) (w : EuclideanSpace ℝ (Fin d)) (t tau : ℝ) : ℝ :=
  jbr tau ^ (nuP P) * (timeKernel1 P t tau + timeKernel2 P w t tau)

theorem timeKernel1_nonneg (P : LDParameters d) (t tau : ℝ) : 0 ≤ timeKernel1 P t tau := by
  rw [timeKernel1]
  split
  · have h1 : (0 : ℝ) < (5 : ℝ) ^ (P.b / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) < jbr tau ^ (-(nuP P)) := Real.rpow_pos_of_pos (jbr_pos tau) _
    positivity
  · exact le_refl 0

theorem timeKernel2_nonneg (P : LDParameters d) (has : P.a < P.s)
    (w : EuclideanSpace ℝ (Fin d)) (t tau : ℝ) : 0 ≤ timeKernel2 P w t tau := by
  rw [timeKernel2]
  split
  · have h0 : (0 : ℝ) < Cgap P := Cgap_pos P has
    have h1 : (0 : ℝ) < jbr w ^ (P.s * alphaP11 P) := Real.rpow_pos_of_pos (jbr_pos w) _
    have h2 : (0 : ℝ) < jbr t ^ (-2 : ℝ) := Real.rpow_pos_of_pos (jbr_pos t) _
    have h3 : (0 : ℝ) < jbr tau ^ (-(nuP P)) := Real.rpow_pos_of_pos (jbr_pos tau) _
    positivity
  · exact le_refl 0

/-- The generic row bound: a nonnegative kernel dominated by `C·⟨τ⟩^{-ν}` integrates to at most
`C·c_ν` over any `Ioc 0 T`, **with no `T` on the right**.

Isolated because both row bounds are this statement at different `C`. Note it needs no
measurability of the kernel: `integral_mono_of_nonneg` bounds a possibly-non-integrable
nonnegative left side (whose Bochner integral is then `0`) by an integrable majorant. -/
theorem setIntegral_le_const_mul_cnu (P : LDParameters d) {C : ℝ} (hC : 0 ≤ C)
    (N : ℝ → ℝ) (hN0 : ∀ tau, 0 ≤ N tau)
    (hN : ∀ tau, N tau ≤ C * jbr tau ^ (-(nuP P))) (T : ℝ) :
    ∫ tau in Set.Ioc (0 : ℝ) T, N tau ≤ C * cnu P := by
  have hmaj : IntegrableOn (fun tau : ℝ => C * jbr tau ^ (-(nuP P))) (Set.Ioi 0) :=
    (integrableOn_jbr_rpow_neg_nuP P).const_mul C
  have hmajIoc : IntegrableOn (fun tau : ℝ => C * jbr tau ^ (-(nuP P))) (Set.Ioc 0 T) :=
    hmaj.mono_set Set.Ioc_subset_Ioi_self
  have hstep1 : ∫ tau in Set.Ioc (0 : ℝ) T, N tau
      ≤ ∫ tau in Set.Ioc (0 : ℝ) T, C * jbr tau ^ (-(nuP P)) := by
    refine MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun tau => hN0 tau) hmajIoc
      (Filter.Eventually.of_forall fun tau => hN tau)
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun tau : ℝ => C * jbr tau ^ (-(nuP P)) := by
    refine Filter.Eventually.of_forall fun tau => ?_
    exact mul_nonneg hC (Real.rpow_nonneg (jbr_pos tau).le _)
  have hstep2 : ∫ tau in Set.Ioc (0 : ℝ) T, C * jbr tau ^ (-(nuP P))
      ≤ ∫ tau in Set.Ioi (0 : ℝ), C * jbr tau ^ (-(nuP P)) :=
    MeasureTheory.setIntegral_mono_set hmaj hnn
      (Filter.Eventually.of_forall fun x hx => Set.Ioc_subset_Ioi_self hx)
  have hval : ∫ tau in Set.Ioi (0 : ℝ), C * jbr tau ^ (-(nuP P)) = C * cnu P := by
    rw [cnu, MeasureTheory.integral_const_mul]
  linarith [hstep1, hstep2, hval.le, hval.ge]

/-- **`lem:P11-time-schur-kernels`, row bound for `N₁`**: `∫_0^T N₁(t,τ) dτ ≤ 5^{b/2}·c_ν`, for
every `t` and **every `T`** — the right-hand side is `T`-free. -/
theorem rowBound_timeKernel1 (P : LDParameters d) (t T : ℝ) :
    ∫ tau in Set.Ioc (0 : ℝ) T, timeKernel1 P t tau ≤ 5 ^ (P.b / 2) * cnu P := by
  refine setIntegral_le_const_mul_cnu P
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 5) _) _ (timeKernel1_nonneg P t) ?_ T
  intro tau
  rw [timeKernel1]
  split
  · exact le_refl _
  · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (jbr_pos tau).le _)

/-- **`lem:P11-time-schur-kernels`, row bound for `N₂`**:
`∫_0^T N₂(w,t,τ) dτ ≤ C_gap·⟨w⟩^{sα}·c_ν`, `T`-free.

The extra `⟨t⟩^{-2}` of `N₂` is discarded by `⟨t⟩ ≥ 1` — it is *kept* only by the column bound,
which is what pays for the `dt` integration there. -/
theorem rowBound_timeKernel2 (P : LDParameters d) (has : P.a < P.s)
    (w : EuclideanSpace ℝ (Fin d)) (t T : ℝ) :
    ∫ tau in Set.Ioc (0 : ℝ) T, timeKernel2 P w t tau
      ≤ Cgap P * jbr w ^ (P.s * alphaP11 P) * cnu P := by
  have hCg : (0 : ℝ) ≤ Cgap P := (Cgap_pos P has).le
  have hw : (0 : ℝ) ≤ jbr w ^ (P.s * alphaP11 P) := Real.rpow_nonneg (jbr_pos w).le _
  refine setIntegral_le_const_mul_cnu P (mul_nonneg hCg hw) _
    (timeKernel2_nonneg P has w t) ?_ T
  intro tau
  have htau : (0 : ℝ) ≤ jbr tau ^ (-(nuP P)) := Real.rpow_nonneg (jbr_pos tau).le _
  rw [timeKernel2]
  split
  · -- discard `⟨t⟩^{-2} ≤ 1`
    have ht2 : jbr t ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr t) (by norm_num)
    have hprod : (0 : ℝ) ≤ Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr tau ^ (-(nuP P)) :=
      mul_nonneg (mul_nonneg hCg hw) htau
    nlinarith [ht2, hprod, htau, mul_nonneg hCg hw]
  · exact mul_nonneg (mul_nonneg hCg hw) htau

/-! ## Item 21's column half — the slice-length bound and the arctan value

The two `dt` suprema. They are **not** the row bounds with the variables renamed, and
`sec:P11-machine`(5) records what collapsing the two directions costs: the first draft's
`α = (b+1)/(s−a)` passes the row supremum and fails the column one, because `∫_{2τ}^∞⟨t⟩^{-1}dt`
diverges. The two mechanisms are genuinely different:

* `N₁`'s column bound is the **slice-length** computation. For fixed `τ` the kernel is a *constant*
  in `t` supported on `{t : τ ≤ t ∧ (t ≤ 2τ ∨ t ≤ 2)} ⊆ [τ, max(2τ,2)]`, whose length is at most
  `2⟨τ⟩`; the constant's own `⟨τ⟩^{-ν}` then absorbs it, leaving `2·5^{b/2}⟨τ⟩^{1-ν} ≤ 2·5^{b/2}`,
  which is where **`ν ≥ 1`** is spent (as opposed to `ν > 1` for the rows).
* `N₂`'s column bound needs no slice at all: the kernel carries `⟨t⟩^{-2}`, which is integrable in
  `t` on its own, and `∫_0^T (1+t²)^{-1} dt = arctan T < π/2`. That is the `π/2` of the display, and
  it is obtained on `Ioc 0 T` by the fundamental theorem of calculus — **no improper integral is
  needed**, which is why the bound is `T`-free without a limit argument.
-/

/-- The generic column bound: a nonnegative function dominated by `C` on a bounded interval and by
`0` off it integrates to at most `C·(b-a)` over any `Ioc 0 T`.

The majorant is `C·1_{[a,b]}`, whose set integral is `C·volume(Ioc 0 T ∩ [a,b]).toReal` and hence at
most `C·volume([a,b]).toReal = C·(b-a)`. As with the row half, no measurability of the integrand is
needed on the left. -/
theorem setIntegral_le_const_mul_length {C : ℝ} (hC : 0 ≤ C) (N : ℝ → ℝ)
    (hN0 : ∀ t, 0 ≤ N t) {a b : ℝ} (hab : a ≤ b)
    (hN : ∀ t, N t ≤ C * Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) t) (T : ℝ) :
    ∫ t in Set.Ioc (0 : ℝ) T, N t ≤ C * (b - a) := by
  have hmeas : MeasurableSet (Set.Icc a b) := measurableSet_Icc
  have hvolfin : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hindint : Integrable (Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ))) volume := by
    rw [MeasureTheory.integrable_indicator_iff hmeas]
    exact integrableOn_const hvolfin
  have hmajIoc : IntegrableOn
      (fun t => C * Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) t) (Set.Ioc 0 T) :=
    ((hindint.const_mul C)).integrableOn
  -- compare, then evaluate the majorant's set integral
  have hstep1 : ∫ t in Set.Ioc (0 : ℝ) T, N t
      ≤ ∫ t in Set.Ioc (0 : ℝ) T, C * Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) t :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => hN0 t) hmajIoc
      (Filter.Eventually.of_forall fun t => hN t)
  have hval : ∫ t in Set.Ioc (0 : ℝ) T,
        C * Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) t
      = C * volume.real (Set.Ioc (0 : ℝ) T ∩ Set.Icc a b) := by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator hmeas,
      MeasureTheory.setIntegral_one_eq_measureReal]
  have hmono : volume.real (Set.Ioc (0 : ℝ) T ∩ Set.Icc a b)
      ≤ volume.real (Set.Icc a b) :=
    MeasureTheory.measureReal_mono Set.inter_subset_right hvolfin
  have hlen : volume.real (Set.Icc a b) = b - a := Real.volume_real_Icc_of_le hab
  rw [hval] at hstep1
  refine le_trans hstep1 ?_
  rw [← hlen]
  exact mul_le_mul_of_nonneg_left hmono hC

/-- `max(2τ,2) ≤ τ + 2⟨τ⟩` for `τ ≥ 0` — the slice-length estimate. `2τ ≤ τ + ⟨τ⟩` because
`τ ≤ ⟨τ⟩`, and `2 ≤ 2⟨τ⟩` because `⟨τ⟩ ≥ 1`. -/
theorem max_two_mul_le (tau : ℝ) (h0 : 0 ≤ tau) :
    max (2 * tau) 2 ≤ tau + 2 * jbr tau := by
  have h1 : (1 : ℝ) ≤ jbr tau := one_le_jbr tau
  have hle : tau ≤ jbr tau := by
    rw [jbr, Real.norm_eq_abs, abs_of_nonneg h0]
    calc tau = Real.sqrt (tau ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ Real.sqrt (1 + tau ^ 2) := Real.sqrt_le_sqrt (by linarith)
  refine max_le (by linarith) (by linarith)

/-- **`lem:P11-time-schur-kernels`, column bound for `N₁`**:
`∫_0^T N₁(t,τ) dt ≤ 2·5^{b/2}`, for every `τ` and every `T` — `T`-free.

The **slice-length** half. For fixed `τ` the kernel is constant in `t` on
`[τ, max(2τ,2)]` and zero off it; the length is `≤ 2⟨τ⟩` (`max_two_mul_le`), and the kernel's own
`⟨τ⟩^{-ν}` absorbs it, leaving `2·5^{b/2}⟨τ⟩^{1-ν} ≤ 2·5^{b/2}` — **this is where `ν ≥ 1` is
spent**, the rows needing the strict `ν > 1` instead. At `τ < 0` the kernel vanishes identically and
the bound is trivial. -/
theorem colBound_timeKernel1 (P : LDParameters d) (tau T : ℝ) :
    ∫ t in Set.Ioc (0 : ℝ) T, timeKernel1 P t tau ≤ 2 * 5 ^ (P.b / 2) := by
  have h5 : (0 : ℝ) ≤ (5 : ℝ) ^ (P.b / 2) := Real.rpow_nonneg (by norm_num) _
  rcases lt_or_ge tau 0 with hneg | h0
  · -- the kernel is identically zero
    have hz : ∀ t : ℝ, timeKernel1 P t tau = 0 := by
      intro t
      rw [timeKernel1, if_neg]
      rintro ⟨h, -, -⟩
      linarith
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hz)]
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h5
  · set C : ℝ := 5 ^ (P.b / 2) * jbr tau ^ (-(nuP P)) with hCdef
    have hjt : (0 : ℝ) < jbr tau := jbr_pos tau
    have hCnn : (0 : ℝ) ≤ C := by
      rw [hCdef]
      exact mul_nonneg h5 (Real.rpow_nonneg hjt.le _)
    have hab : tau ≤ max (2 * tau) 2 := le_trans (by linarith) (le_max_left _ _)
    have hN : ∀ t : ℝ, timeKernel1 P t tau
        ≤ C * Set.indicator (Set.Icc tau (max (2 * tau) 2)) (fun _ => (1 : ℝ)) t := by
      intro t
      rw [timeKernel1]
      split
      · rename_i hcond
        obtain ⟨-, hτt, hbr⟩ := hcond
        have hmem : t ∈ Set.Icc tau (max (2 * tau) 2) := by
          refine ⟨hτt, ?_⟩
          rcases hbr with h | h
          · exact le_trans h (le_max_left _ _)
          · exact le_trans h (le_max_right _ _)
        rw [Set.indicator_of_mem hmem, mul_one, hCdef]
      · have hind : (0 : ℝ)
            ≤ Set.indicator (Set.Icc tau (max (2 * tau) 2)) (fun _ => (1 : ℝ)) t :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) t
        exact mul_nonneg hCnn hind
    refine le_trans (setIntegral_le_const_mul_length hCnn _ (timeKernel1_nonneg P · tau) hab
      hN T) ?_
    -- `C · (max(2τ,2) − τ) ≤ 2·5^{b/2}`
    have hlen : max (2 * tau) 2 - tau ≤ 2 * jbr tau := by
      have := max_two_mul_le tau h0
      linarith
    have habs : jbr tau ^ (-(nuP P)) * jbr tau ≤ 1 := by
      have hcollect : jbr tau ^ (-(nuP P)) * jbr tau = jbr tau ^ (1 - nuP P) := by
        rw [show (1 : ℝ) - nuP P = -(nuP P) + 1 by ring, Real.rpow_add hjt, Real.rpow_one]
      rw [hcollect]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr tau)
        (by linarith [one_lt_nuP P])
    have hCpos : (0 : ℝ) ≤ jbr tau ^ (-(nuP P)) := Real.rpow_nonneg hjt.le _
    calc C * (max (2 * tau) 2 - tau)
        ≤ C * (2 * jbr tau) := by
          refine mul_le_mul_of_nonneg_left hlen hCnn
      _ = 2 * 5 ^ (P.b / 2) * (jbr tau ^ (-(nuP P)) * jbr tau) := by rw [hCdef]; ring
      _ ≤ 2 * 5 ^ (P.b / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left habs ?_
          positivity
      _ = 2 * 5 ^ (P.b / 2) := by ring

/-- `∫_0^T (1+t²)^{-1} dt = arctan T < π/2` — the value behind `N₂`'s column bound, obtained on
`Ioc 0 T` by the fundamental theorem of calculus. **No improper integral**: the bound is `T`-free
because `arctan` is, not because of a limit. -/
theorem setIntegral_jbr_rpow_neg_two_le (T : ℝ) :
    ∫ t in Set.Ioc (0 : ℝ) T, jbr t ^ (-2 : ℝ) ≤ Real.pi / 2 := by
  have hpt : ∀ t : ℝ, jbr t ^ (-2 : ℝ) = (1 + t ^ 2)⁻¹ := by
    intro t
    rw [FieldTrace.jbr_rpow_eq, Real.norm_eq_abs, sq_abs,
      show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rcases lt_or_ge T 0 with hT | hT
  · have hempty : Set.Ioc (0 : ℝ) T = ∅ := Set.Ioc_eq_empty (by linarith)
    rw [hempty, MeasureTheory.setIntegral_empty]
    linarith [Real.pi_pos]
  · have hint : ∫ t in Set.Ioc (0 : ℝ) T, (1 + t ^ 2)⁻¹
        = ∫ t in (0 : ℝ)..T, (1 + t ^ 2)⁻¹ :=
      (intervalIntegral.integral_of_le hT).symm
    rw [hint, integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
    exact (Real.arctan_lt_pi_div_two T).le

/-- **`lem:P11-time-schur-kernels`, column bound for `N₂`**:
`∫_0^T N₂(w,t,τ) dt ≤ (π/2)·C_gap·⟨w⟩^{sα}`, `T`-free.

No slice is needed: `N₂` carries `⟨t⟩^{-2}`, integrable in `t` by itself, and the kernel's
`⟨τ⟩^{-ν} ≤ 1` is simply discarded — the mirror image of the row bound, which discards `⟨t⟩^{-2}`
and keeps `⟨τ⟩^{-ν}`. -/
theorem colBound_timeKernel2 (P : LDParameters d) (has : P.a < P.s)
    (w : EuclideanSpace ℝ (Fin d)) (tau T : ℝ) :
    ∫ t in Set.Ioc (0 : ℝ) T, timeKernel2 P w t tau
      ≤ Real.pi / 2 * (Cgap P * jbr w ^ (P.s * alphaP11 P)) := by
  set A : ℝ := Cgap P * jbr w ^ (P.s * alphaP11 P) with hAdef
  have hCg : (0 : ℝ) < Cgap P := Cgap_pos P has
  have hw : (0 : ℝ) < jbr w ^ (P.s * alphaP11 P) := Real.rpow_pos_of_pos (jbr_pos w) _
  have hA : (0 : ℝ) ≤ A := by rw [hAdef]; positivity
  have htau1 : jbr tau ^ (-(nuP P)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_jbr tau) (by linarith [one_lt_nuP P])
  have hmajint : IntegrableOn (fun t : ℝ => A * jbr t ^ (-2 : ℝ)) (Set.Ioc 0 T) := by
    have hpt : ∀ t : ℝ, jbr t ^ (-2 : ℝ) = (1 + t ^ 2)⁻¹ := by
      intro t
      rw [FieldTrace.jbr_rpow_eq, Real.norm_eq_abs, sq_abs,
        show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hcont : Continuous fun t : ℝ => A * jbr t ^ (-2 : ℝ) := by
      refine continuous_const.mul ?_
      exact (FieldTrace.continuous_jbr_rpow (-2 : ℝ))
    exact (hcont.integrableOn_Icc (a := 0) (b := T)).mono_set Set.Ioc_subset_Icc_self
  have hpointwise : ∀ t : ℝ, timeKernel2 P w t tau ≤ A * jbr t ^ (-2 : ℝ) := by
    intro t
    have ht2 : (0 : ℝ) ≤ jbr t ^ (-2 : ℝ) := Real.rpow_nonneg (jbr_pos t).le _
    rw [timeKernel2]
    split
    · rw [hAdef]
      have hstep : Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ)
            * jbr tau ^ (-(nuP P))
          ≤ Cgap P * jbr w ^ (P.s * alphaP11 P) * jbr t ^ (-2 : ℝ) * 1 := by
        refine mul_le_mul_of_nonneg_left htau1 ?_
        positivity
      linarith [hstep]
    · exact mul_nonneg hA ht2
  have hstep1 : ∫ t in Set.Ioc (0 : ℝ) T, timeKernel2 P w t tau
      ≤ ∫ t in Set.Ioc (0 : ℝ) T, A * jbr t ^ (-2 : ℝ) :=
    MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => timeKernel2_nonneg P has w t tau) hmajint
      (Filter.Eventually.of_forall hpointwise)
  have hstep2 : ∫ t in Set.Ioc (0 : ℝ) T, A * jbr t ^ (-2 : ℝ)
      ≤ A * (Real.pi / 2) := by
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_jbr_rpow_neg_two_le T) hA
  calc ∫ t in Set.Ioc (0 : ℝ) T, timeKernel2 P w t tau
      ≤ A * (Real.pi / 2) := le_trans hstep1 hstep2
    _ = Real.pi / 2 * A := by ring

end LandauDamping.Density
