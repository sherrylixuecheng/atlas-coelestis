import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight
import LandauDamping.Base.GevreySymbol.Deriv

/-!
# `lem:P11-symbol-deriv` — every derivative of the Gevrey–Sobolev weight is bounded by the weight
(P11 item 10)

    ‖D^N Ψ_{μ,p,r}(k,·)(η)‖ ≤ symbolDerivConst N μ p r · Ψ_{μ,p,r}(k,η),

with `Ψ_{μ,p,r} = sobolevGevreyWeight r μ p`, i.e. the weight is a *symbol of order zero* in the
velocity frequency. Together with item 9 this is the pair P09 declined at its gate G5
(`lem:P09-symbol`, `lem:P09-Aderiv`) and P11's blueprint called the packet's cost centre.

**The monotonicity clause is not decoration.** `symbolDerivConst` is proved nondecreasing in `μ`
and in `r` (`symbolDerivConst_mono`), and `lem:P11-profiles` says in its own text that this is "the
only reason a single `τ`-independent constant exists; a formalization must carry it" — it is what
lets item 19 freeze `λ(τ)` at `λ̄`. Without it, `C_nl` stops being `τ`-independent and the packet's
headline is worthless.

## Why there is no well-founded recursion

Writing `Ψ = A · B` with `A = ⟨k,·⟩^r` and `B = e^ψ`, `ψ = μ⟨k,·⟩^p`, the outer Leibniz rule reduces
everything to two facts:

* `‖D^i A‖ ≤ bracketDerivConst i r · ⟨k,η⟩^{r-i} ≤ bracketDerivConst i r · ⟨k,η⟩^r` — item 9,
  using `⟨k,η⟩ ≥ 1`;
* `‖D^j B‖ ≤ K_j · B` — the exponential half.

For the exponential half, `D(e^ψ) = e^ψ • Dψ`, so the Leibniz sum gives
`K_{M+1} = Σ_{i≤M} C(M,i) K_i · ‖D^{M-i+1}ψ‖`, which looks like a **strong** recursion over all
lower `K_i` — and that is what made this item look much more expensive than item 9. It is not
needed. Item 9 at exponent `p` gives `‖D^jψ‖ ≤ μ·bracketDerivConst j p` **bounded** for every
`j ≥ 1` (because `p ≤ 1 ≤ j` forces `⟨k,η⟩^{p-j} ≤ 1`), and `bracketDerivConst` is nondecreasing in
the order, so a **single** bound `P = psiSup N μ p` serves every order up to `N`. Then the crude
step
`Σ_{i≤M} C(M,i) K_i P ≤ 2^M · (max_{i≤M} K_i) · P` — with `Σ_i C(M,i) = 2^M` — is satisfied by the
**closed form**

    expDerivBound N P = ∏_{j<N} ((j+1)·2^j·P),

which is `≥ 1` and nondecreasing in the order whenever `P ≥ 1`. So the recursion becomes a
`Finset.prod` and the induction is the same single-step `∀ M ≤ N` argument as item 9's.

## Reusability

`norm_iteratedFDeriv_exp_le` is stated at an **abstract** `ψ` with bounded derivatives over an
arbitrary real normed space: "if every derivative of `ψ` of order `1 ≤ j ≤ N` is bounded by
`P ≥ 1`, then `‖D^M e^ψ‖ ≤ expDerivBound M P · e^ψ` for `M ≤ N`". Nothing about the bracket enters,
and it is the statement any later packet wanting a Gevrey symbol calculus should reach for.

## Promotion status

`PROM-P11-symbol`, namespace `CylinderFourier`; imports Mathlib and item 9 only.
-/

open CylinderFourier

namespace CylinderFourier

/-! ## The exponential of a function with bounded derivatives -/

section ExpBound

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed form that replaces the strong recursion `K_{M+1} = Σ_{i≤M} C(M,i) K_i P`:

`expDerivBound N P = ∏_{j<N} ((j+1)·2^j·P)`.

It satisfies `expDerivBound (N+1) P = expDerivBound N P · ((N+1)·2^N·P) ≥ 2^N·P·expDerivBound N P`,
which is exactly what the crude Leibniz step needs, and (for `P ≥ 1`) it is `≥ 1` and nondecreasing
in `N` — the two properties that let the induction use the order-`M` constant for every lower
order. A bound, never claimed sharp. -/
noncomputable def expDerivBound (N : ℕ) (P : ℝ) : ℝ :=
  ∏ j ∈ Finset.range N, ((j + 1) * 2 ^ j * P)

@[simp] theorem expDerivBound_zero (P : ℝ) : expDerivBound 0 P = 1 := by
  rw [expDerivBound, Finset.range_zero, Finset.prod_empty]

theorem expDerivBound_succ (N : ℕ) (P : ℝ) :
    expDerivBound (N + 1) P = expDerivBound N P * (((N : ℝ) + 1) * 2 ^ N * P) := by
  rw [expDerivBound, expDerivBound, Finset.prod_range_succ]

/-- Each factor of the product is `≥ 1` when `P ≥ 1`. -/
theorem one_le_expDerivFactor {P : ℝ} (hP : 1 ≤ P) (j : ℕ) :
    (1 : ℝ) ≤ ((j : ℝ) + 1) * 2 ^ j * P := by
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h12 : (1 : ℝ) ≤ ((j : ℝ) + 1) * 2 ^ j := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h12) (sub_nonneg.mpr hP)]

theorem one_le_expDerivBound {P : ℝ} (hP : 1 ≤ P) (N : ℕ) : 1 ≤ expDerivBound N P := by
  induction N with
  | zero => rw [expDerivBound_zero]
  | succ N ih =>
    rw [expDerivBound_succ]
    nlinarith [ih, one_le_expDerivFactor hP N]

theorem expDerivBound_nonneg {P : ℝ} (hP : 1 ≤ P) (N : ℕ) : 0 ≤ expDerivBound N P :=
  le_trans zero_le_one (one_le_expDerivBound hP N)

theorem expDerivBound_mono_order {P : ℝ} (hP : 1 ≤ P) {M N : ℕ} (h : M ≤ N) :
    expDerivBound M P ≤ expDerivBound N P := by
  induction N with
  | zero =>
    have hM : M = 0 := Nat.le_zero.mp h
    subst hM
    exact le_refl _
  | succ N ih =>
    rcases Nat.lt_or_ge M (N + 1) with hlt | hge
    · refine le_trans (ih (by omega)) ?_
      rw [expDerivBound_succ]
      nlinarith [expDerivBound_nonneg hP N, one_le_expDerivFactor hP N,
        one_le_expDerivBound hP N]
    · have hM : M = N + 1 := by omega
      subst hM
      exact le_refl _

theorem expDerivBound_mono_bound {P Q : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) (N : ℕ) :
    expDerivBound N P ≤ expDerivBound N Q := by
  have hP0 : (0 : ℝ) ≤ P := le_trans zero_le_one hP
  rw [expDerivBound, expDerivBound]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · have h1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    positivity
  · have h1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    nlinarith [mul_nonneg (mul_nonneg h1 h2) (sub_nonneg.mpr hPQ)]

/-- **The exponential half, at an abstract exponent.**

If every derivative of `ψ` of order `1 ≤ j ≤ N` is bounded by `P ≥ 1`, then

`‖D^M (e^ψ)(ζ)‖ ≤ expDerivBound M P · e^{ψ(ζ)}`   for every `M ≤ N`.

Note the bound is *relative to `e^ψ`*: no smallness or boundedness of `ψ` itself is assumed, only
of its derivatives, which is exactly the situation for `ψ = μ⟨k,·⟩^p` with `p ≤ 1`.

The step is `fderiv (e^ψ) = e^ψ • Dψ` (`HasFDerivAt.exp`), the Leibniz bound
`norm_iteratedFDeriv_smul_le` at scalar × CLM-valued, `norm_iteratedFDeriv_fderiv` to read
`‖D^{M-i}(Dψ)‖` as `‖D^{M-i+1}ψ‖`, and `Nat.sum_range_choose` for `Σ_i C(M,i) = 2^M`. As in item 9
the induction runs on the strengthened `∀ M ≤ N` statement, which is what lets the step use the
order-`M` constant at every lower order. -/
theorem norm_iteratedFDeriv_exp_le {ψ : F → ℝ} (hψ : ContDiff ℝ ⊤ ψ) {P : ℝ} (hP : 1 ≤ P)
    (N : ℕ) (hbd : ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ ζ : F, ‖iteratedFDeriv ℝ j ψ ζ‖ ≤ P) :
    ∀ M ≤ N, ∀ ζ : F,
      ‖iteratedFDeriv ℝ M (fun y => Real.exp (ψ y)) ζ‖ ≤ expDerivBound M P * Real.exp (ψ ζ) := by
  have hexpψ : ContDiff ℝ ⊤ (fun y : F => Real.exp (ψ y)) := Real.contDiff_exp.comp hψ
  have hdψ : ContDiff ℝ ⊤ (fderiv ℝ ψ) := hψ.fderiv_right le_top
  have hdiffψ : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hfd : fderiv ℝ (fun y : F => Real.exp (ψ y))
      = fun y => Real.exp (ψ y) • fderiv ℝ ψ y := by
    funext y
    exact ((hdiffψ y).hasFDerivAt.exp).fderiv
  suffices H : ∀ q : ℕ, ∀ M ≤ q, M ≤ N → ∀ ζ : F,
      ‖iteratedFDeriv ℝ M (fun y => Real.exp (ψ y)) ζ‖ ≤ expDerivBound M P * Real.exp (ψ ζ) by
    intro M hM ζ
    exact H M M le_rfl hM ζ
  intro q
  induction q with
  | zero =>
    intro M hMq _ ζ
    have hM0 : M = 0 := Nat.le_zero.mp hMq
    subst hM0
    rw [norm_iteratedFDeriv_zero, expDerivBound_zero, one_mul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  | succ q ih =>
    intro M hMq hMN ζ
    rcases Nat.lt_or_ge M (q + 1) with hlt | hge
    · exact ih M (by omega) hMN ζ
    have hMeq : M = q + 1 := by omega
    subst hMeq
    -- trade `D^{q+1}` for `D^q` of the derivative, and expose it as scalar × linear
    have hstep : ‖iteratedFDeriv ℝ (q + 1) (fun y : F => Real.exp (ψ y)) ζ‖
        = ‖iteratedFDeriv ℝ q (fderiv ℝ (fun y : F => Real.exp (ψ y))) ζ‖ :=
      norm_iteratedFDeriv_fderiv.symm
    have hLeib : ‖iteratedFDeriv ℝ (q + 1) (fun y : F => Real.exp (ψ y)) ζ‖
        ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)
            * ‖iteratedFDeriv ℝ i (fun y : F => Real.exp (ψ y)) ζ‖
            * ‖iteratedFDeriv ℝ (q - i) (fderiv ℝ ψ) ζ‖ := by
      rw [hstep, hfd]
      exact norm_iteratedFDeriv_smul_le hexpψ hdψ ζ le_top
    -- bound each factor, summed
    have hsumle : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)
            * ‖iteratedFDeriv ℝ i (fun y : F => Real.exp (ψ y)) ζ‖
            * ‖iteratedFDeriv ℝ (q - i) (fderiv ℝ ψ) ζ‖
        ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)
            * (expDerivBound q P * Real.exp (ψ ζ)) * P := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hA : ‖iteratedFDeriv ℝ i (fun y : F => Real.exp (ψ y)) ζ‖
          ≤ expDerivBound q P * Real.exp (ψ ζ) := by
        refine le_trans (ih i hiq (by omega) ζ) ?_
        refine mul_le_mul_of_nonneg_right (expDerivBound_mono_order hP hiq) ?_
        exact (Real.exp_pos _).le
      have hB : ‖iteratedFDeriv ℝ (q - i) (fderiv ℝ ψ) ζ‖ ≤ P := by
        have hnorm : ‖iteratedFDeriv ℝ (q - i) (fderiv ℝ ψ) ζ‖
            = ‖iteratedFDeriv ℝ (q - i + 1) ψ ζ‖ := norm_iteratedFDeriv_fderiv
        rw [hnorm]
        exact hbd (q - i + 1) (by omega) (by omega) ζ
      have hc0 : (0 : ℝ) ≤ (q.choose i : ℝ) := Nat.cast_nonneg _
      have hBnn : (0 : ℝ) ≤ ‖iteratedFDeriv ℝ (q - i) (fderiv ℝ ψ) ζ‖ := norm_nonneg _
      have hEnn : (0 : ℝ) ≤ expDerivBound q P * Real.exp (ψ ζ) :=
        mul_nonneg (expDerivBound_nonneg hP q) (Real.exp_pos _).le
      refine mul_le_mul (mul_le_mul_of_nonneg_left hA hc0) hB hBnn (mul_nonneg hc0 hEnn)
    -- sum up: `Σ_i C(q,i) = 2^q`
    have hsumchoose : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) = 2 ^ q := by
      have h := Nat.sum_range_choose q
      calc ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)
          = ((∑ i ∈ Finset.range (q + 1), q.choose i : ℕ) : ℝ) := by push_cast; ring
        _ = ((2 ^ q : ℕ) : ℝ) := by rw [h]
        _ = 2 ^ q := by push_cast; ring
    have hsum : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)
          * (expDerivBound q P * Real.exp (ψ ζ)) * P
        = 2 ^ q * (expDerivBound q P * Real.exp (ψ ζ)) * P := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsumchoose]
    -- and the closed form absorbs `2^q · P`
    have hfinal : 2 ^ q * (expDerivBound q P * Real.exp (ψ ζ)) * P
        ≤ expDerivBound (q + 1) P * Real.exp (ψ ζ) := by
      rw [expDerivBound_succ]
      -- the difference is `expDerivBound q P · 2^q · P · e^ψ · q ≥ 0`
      have hE : (0 : ℝ) ≤ expDerivBound q P := expDerivBound_nonneg hP q
      have hE2 : (0 : ℝ) ≤ (2 : ℝ) ^ q := by positivity
      have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hex : (0 : ℝ) ≤ Real.exp (ψ ζ) := (Real.exp_pos _).le
      have hP0 : (0 : ℝ) ≤ P := le_trans zero_le_one hP
      have hprod : (0 : ℝ)
          ≤ expDerivBound q P * 2 ^ q * P * Real.exp (ψ ζ) * (q : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hE hE2) hP0) hex) hq
      nlinarith [hprod]
    calc ‖iteratedFDeriv ℝ (q + 1) (fun y : F => Real.exp (ψ y)) ζ‖
        ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)
            * ‖iteratedFDeriv ℝ i (fun y : F => Real.exp (ψ y)) ζ‖
            * ‖iteratedFDeriv ℝ (q - i) (fderiv ℝ ψ) ζ‖ := hLeib
      _ ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)
            * (expDerivBound q P * Real.exp (ψ ζ)) * P := hsumle
      _ = 2 ^ q * (expDerivBound q P * Real.exp (ψ ζ)) * P := hsum
      _ ≤ expDerivBound (q + 1) P * Real.exp (ψ ζ) := hfinal

end ExpBound

/-! ## Item 10 — the Gevrey–Sobolev weight -/

section Weight

variable {d n : ℕ}

/-- `⟨k,·⟩^ρ` is smooth. -/
theorem contDiff_mixedBracket_rpow (k : Fin d → ℤ) (rho : ℝ) :
    ContDiff ℝ ⊤ (fun ζ : EuclideanSpace ℝ (Fin n) => mixedBracket k ζ ^ rho) := by
  have hc : (1 : ℝ) ≤ 1 + latticeNorm k ^ 2 := one_le_one_add_latticeNorm_sq k
  have hfun : (fun ζ : EuclideanSpace ℝ (Fin n) => mixedBracket k ζ ^ rho)
      = radQuadRpow (1 + latticeNorm k ^ 2) (rho / 2) := by
    funext ζ
    exact mixedBracket_rpow_eq_radQuadRpow k rho ζ
  rw [hfun]
  exact contDiff_radQuadRpow (lt_of_lt_of_le zero_lt_one hc) (rho / 2)

/-- `bracketDerivConst` is nondecreasing in the order. -/
theorem bracketDerivConst_mono_order {M N : ℕ} (h : M ≤ N) (rho : ℝ) :
    bracketDerivConst M rho ≤ bracketDerivConst N rho :=
  radDerivConst_mono_order h (rho / 2)

/-- `bracketDerivConst` is nondecreasing in the exponent, on the nonnegative range. -/
theorem bracketDerivConst_mono_exponent (N : ℕ) {rho rho' : ℝ} (hrho : 0 ≤ rho)
    (h : rho ≤ rho') : bracketDerivConst N rho ≤ bracketDerivConst N rho' := by
  rw [bracketDerivConst, bracketDerivConst, radDerivConst, radDerivConst]
  have habs : |rho / 2| ≤ |rho' / 2| := by
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ rho / 2),
      abs_of_nonneg (by linarith : (0:ℝ) ≤ rho' / 2)]
    linarith
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hbase : (0 : ℝ) ≤ 2 * (1 + |rho / 2| + (N : ℝ)) * (1 + N) := by positivity
  refine pow_le_pow_left₀ hbase ?_ N
  nlinarith

/-- The single bound that serves every derivative of the Gevrey exponent up to order `N`:

`psiSup N μ p = max 1 (|μ| · bracketDerivConst N p)`.

The `max 1` is what makes it usable as `expDerivBound`'s `P ≥ 1`, and taking the constant at the
*top* order `N` is legitimate because `bracketDerivConst` is nondecreasing in the order — which is
why no strong recursion is needed anywhere in this file.

**Edited by P14 item 18 (`rem:P14-sign`).** The landed definition read
`psiSup N mu p := max 1 (mu * bracketDerivConst N p)` — without the absolute value — and every
consumer carried `hmu : 0 ≤ mu`. The two agree verbatim on `mu ≥ 0`, so **no landed bound changed
value**; taking `|μ|` is what lets the whole file serve a *negative* Gevrey rate, which is what
`μ⁻¹ = Ψ_{0,-r_*,s_*}` needs (`cor:P14-mu-deriv`, `Base/GevreySymbol/MuInverse.lean`). -/
noncomputable def psiSup (N : ℕ) (mu p : ℝ) : ℝ := max 1 (|mu| * bracketDerivConst N p)

theorem one_le_psiSup (N : ℕ) (mu p : ℝ) : 1 ≤ psiSup N mu p := le_max_left _ _

/-- `psiSup` is nondecreasing in `|μ|`.

**Restated by P14 item 18.** The landed hypothesis was `h : mu ≤ mu'`; with `|μ|` in the definition
the correct hypothesis is `|mu| ≤ |mu'|`, which the old one implies exactly when `0 ≤ mu`. -/
theorem psiSup_mono_mu (N : ℕ) {mu mu' : ℝ} (h : |mu| ≤ |mu'|) (p : ℝ) :
    psiSup N mu p ≤ psiSup N mu' p := by
  rw [psiSup, psiSup]
  refine max_le_max (le_refl 1) ?_
  exact mul_le_mul_of_nonneg_right h (bracketDerivConst_pos N p).le

/-- **All derivatives of the Gevrey exponent of order `≥ 1` are bounded.** This is where `p ≤ 1` is
spent, and it is the whole reason the exponential half is elementary: `‖D^j(μ⟨k,·⟩^p)‖` carries the
factor `⟨k,η⟩^{p-j}`, and `p ≤ 1 ≤ j` makes that exponent nonpositive, so `⟨k,η⟩ ≥ 1` kills it.

**`hmu : 0 ≤ mu` dropped by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`{mu p : ℝ} (hmu : 0 ≤ mu) (hp1 : p ≤ 1)`; `hmu` was spent in exactly one step, the
`abs_of_nonneg hmu` that followed `norm_smul`. Keeping `|mu|` there instead — and in `psiSup` —
closes the same goal for **every real `mu`**, at the same constant. -/
theorem norm_iteratedFDeriv_gevreyExponent_le {mu p : ℝ} (hp1 : p ≤ 1)
    (k : Fin d → ℤ) (N : ℕ) {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N)
    (ζ : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin n) => mu * mixedBracket k y ^ p) ζ‖
      ≤ psiSup N mu p := by
  have hb1 : (1 : ℝ) ≤ mixedBracket k ζ := one_le_mixedBracket k ζ
  -- pull the constant out
  have heq : iteratedFDeriv ℝ j
        (fun y : EuclideanSpace ℝ (Fin n) => mu * mixedBracket k y ^ p) ζ
      = mu • iteratedFDeriv ℝ j
        (fun y : EuclideanSpace ℝ (Fin n) => mixedBracket k y ^ p) ζ := by
    have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := j) (a := mu)
      (f := fun y : EuclideanSpace ℝ (Fin n) => mixedBracket k y ^ p) (x := ζ)
      (((contDiff_mixedBracket_rpow k p).contDiffAt).of_le le_top)
    simpa [smul_eq_mul] using h
  rw [heq, norm_smul, Real.norm_eq_abs]
  -- item 9, then `⟨k,ζ⟩^{p-j} ≤ 1`
  have h9 := norm_iteratedFDeriv_mixedBracket_rpow_le (rho := p) k j ζ
  have hpj : mixedBracket k ζ ^ (p - (j : ℝ)) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos hb1 ?_
    have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hcnn : (0 : ℝ) ≤ bracketDerivConst j p := (bracketDerivConst_pos j p).le
  have hstep : ‖iteratedFDeriv ℝ j
      (fun y : EuclideanSpace ℝ (Fin n) => mixedBracket k y ^ p) ζ‖
      ≤ bracketDerivConst j p := by
    refine le_trans h9 ?_
    nlinarith [hpj, hcnn]
  have hmono : bracketDerivConst j p ≤ bracketDerivConst N p :=
    bracketDerivConst_mono_order hjN p
  calc |mu| * ‖iteratedFDeriv ℝ j
        (fun y : EuclideanSpace ℝ (Fin n) => mixedBracket k y ^ p) ζ‖
      ≤ |mu| * bracketDerivConst N p := by
        refine mul_le_mul_of_nonneg_left (le_trans hstep hmono) (abs_nonneg mu)
    _ ≤ psiSup N mu p := le_max_right _ _

/-- **`lem:P11-symbol-deriv`'s constant.**

`symbolDerivConst N μ p r = 2^N · bracketDerivConst N r · expDerivBound N (psiSup N μ p)`.

The three factors are exactly the three crudenesses of the proof: `2^N = Σ_i C(N,i)` from the outer
Leibniz sum, item 9's constant at the *top* order for the polynomial factor, and the exponential
half's closed form. Explicit, `≥ 1`, and monotone in `μ` and `r` — the last being what item 19
consumes. **Dimension-free**, like item 9's. -/
noncomputable def symbolDerivConst (N : ℕ) (mu p r : ℝ) : ℝ :=
  2 ^ N * bracketDerivConst N r * expDerivBound N (psiSup N mu p)

theorem symbolDerivConst_pos (N : ℕ) (mu p r : ℝ) : 0 < symbolDerivConst N mu p r := by
  rw [symbolDerivConst]
  have h1 : (0 : ℝ) < 2 ^ N := by positivity
  have h2 : (0 : ℝ) < bracketDerivConst N r := bracketDerivConst_pos N r
  have h3 : (0 : ℝ) < expDerivBound N (psiSup N mu p) :=
    lt_of_lt_of_le zero_lt_one (one_le_expDerivBound (one_le_psiSup N mu p) N)
  positivity

/-- **The monotonicity clause of `lem:P11-symbol-deriv`, and it is load-bearing.**

`symbolDerivConst` is nondecreasing in `μ` and in `r` on the nonnegative range. `lem:P11-profiles`
says in its own text that this is "the only reason a single `τ`-independent constant exists; a
formalization must carry it": item 19 needs to replace `λ(τ)` by `λ̄ = λ(0) ≥ λ(τ)` inside the
constant, which is exactly monotonicity in `μ`.

**`hmu : 0 ≤ mu` gained by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`(N : ℕ) {mu mu' p r r' : ℝ} (hmu' : mu ≤ mu') (hr : 0 ≤ r) (hrr' : r ≤ r')` and its docstring said
"`0 ≤ μ` is **not** needed for the monotonicity (only `μ ≤ μ'`), because `bracketDerivConst ≥ 0`
carries the step by itself". That reasoning was correct for the old `psiSup`, and is **false** for
the `|μ|` one: `μ = -5 ≤ 0 = μ'` but `|−5| > |0|`. Monotonicity in `μ` therefore now genuinely
needs `0 ≤ μ`, which every call site (a Gevrey radius) already has. -/
theorem symbolDerivConst_mono (N : ℕ) {mu mu' p r r' : ℝ} (hmu : 0 ≤ mu) (hmu' : mu ≤ mu')
    (hr : 0 ≤ r) (hrr' : r ≤ r') :
    symbolDerivConst N mu p r ≤ symbolDerivConst N mu' p r' := by
  rw [symbolDerivConst, symbolDerivConst]
  have hbr : bracketDerivConst N r ≤ bracketDerivConst N r' :=
    bracketDerivConst_mono_exponent N hr hrr'
  have hbr0 : (0 : ℝ) ≤ bracketDerivConst N r := (bracketDerivConst_pos N r).le
  have habs : |mu| ≤ |mu'| := by
    rw [abs_of_nonneg hmu, abs_of_nonneg (le_trans hmu hmu')]
    exact hmu'
  have hps : psiSup N mu p ≤ psiSup N mu' p := psiSup_mono_mu N habs p
  have hE : expDerivBound N (psiSup N mu p) ≤ expDerivBound N (psiSup N mu' p) :=
    expDerivBound_mono_bound (one_le_psiSup N mu p) hps N
  have hE0 : (0 : ℝ) ≤ expDerivBound N (psiSup N mu p) :=
    expDerivBound_nonneg (one_le_psiSup N mu p) N
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
  have hstep1 : 2 ^ N * bracketDerivConst N r ≤ 2 ^ N * bracketDerivConst N r' :=
    mul_le_mul_of_nonneg_left hbr h2
  nlinarith [hstep1, hE, hE0, mul_nonneg h2 hbr0]

/-- `psiSup` is nondecreasing in the differentiation order, for **every** real `μ`.

**`hmu : 0 ≤ mu` dropped by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`{mu : ℝ} (hmu : 0 ≤ mu) (p : ℝ) {M N : ℕ} (h : M ≤ N)` and its docstring said "Unlike
`psiSup_mono_mu`, this direction **does** need `0 ≤ μ`: the order enters through
`μ · bracketDerivConst N p`, and raising `bracketDerivConst` only raises the product when the
multiplier `μ` is nonnegative." With `|μ|` in the definition the multiplier is nonnegative by
construction, so the hypothesis is vacuous and is gone. -/
theorem psiSup_mono_order {mu : ℝ} (p : ℝ) {M N : ℕ} (h : M ≤ N) :
    psiSup M mu p ≤ psiSup N mu p := by
  rw [psiSup, psiSup]
  exact max_le_max le_rfl
    (mul_le_mul_of_nonneg_left (bracketDerivConst_mono_order h p) (abs_nonneg mu))

/-- **Order monotonicity of `symbolDerivConst`**, the companion of `symbolDerivConst_mono`.

`symbolDerivConst M μ p r ≤ symbolDerivConst N μ p r` for `M ≤ N` and **every real `μ`**. This is
what lets a
Leibniz sum over all sub-multi-indices `γ ≤ β` of an order-`≤ q` multi-index be frozen at the
single top-order constant `symbolDerivConst q μ p r`: the individual terms carry
`symbolDerivConst (∑ γ)` at every order `∑ γ ≤ q`, and only a **uniform** constant can be pulled
out of the sum. `lem:P11-sup` (P11 item 11a) is the consumer.

All three factors are separately order-monotone, and `expDerivBound`'s two monotonicities
(`_mono_order` in the order, `_mono_bound` in the bound) must be chained because the order moves
the bound `psiSup` as well.

**`hmu : 0 ≤ mu` dropped by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`{mu : ℝ} (hmu : 0 ≤ mu) (p r : ℝ) {M N : ℕ} (h : M ≤ N)`; it spent `hmu` only on
`psiSup_mono_order`, which is now unconditional. -/
theorem symbolDerivConst_mono_order {mu : ℝ} (p r : ℝ) {M N : ℕ} (h : M ≤ N) :
    symbolDerivConst M mu p r ≤ symbolDerivConst N mu p r := by
  rw [symbolDerivConst, symbolDerivConst]
  have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two h
  have h2M : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
  have h2N : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
  have hbr : bracketDerivConst M r ≤ bracketDerivConst N r := bracketDerivConst_mono_order h r
  have hbrM : (0 : ℝ) ≤ bracketDerivConst M r := (bracketDerivConst_pos M r).le
  have hbrN : (0 : ℝ) ≤ bracketDerivConst N r := (bracketDerivConst_pos N r).le
  have hpsi : psiSup M mu p ≤ psiSup N mu p := psiSup_mono_order p h
  have hE : expDerivBound M (psiSup M mu p) ≤ expDerivBound N (psiSup N mu p) :=
    le_trans (expDerivBound_mono_order (one_le_psiSup M mu p) h)
      (expDerivBound_mono_bound (one_le_psiSup M mu p) hpsi N)
  have hE0 : (0 : ℝ) ≤ expDerivBound M (psiSup M mu p) :=
    expDerivBound_nonneg (one_le_psiSup M mu p) M
  have hstep : (2 : ℝ) ^ M * bracketDerivConst M r ≤ (2 : ℝ) ^ N * bracketDerivConst N r :=
    mul_le_mul h2 hbr hbrM h2N
  exact mul_le_mul hstep hE hE0 (mul_nonneg h2N hbrN)

/-- **`lem:P11-symbol-deriv` (`eq:P11-symbol-deriv`) — P11 item 10.**

The Gevrey–Sobolev weight is a **symbol of order zero** in the velocity frequency: for **every real
`μ`** (of either sign), `p ≤ 1`, every real `r`, every mode `k`, every order `N` and every `η`,

`‖D^N (Ψ_{μ,p,r}(k,·))(η)‖ ≤ symbolDerivConst N μ p r · Ψ_{μ,p,r}(k,η)`.

`Ψ = A · B` with `A = ⟨k,·⟩^r` and `B = e^ψ`, `ψ = μ⟨k,·⟩^p`, so the outer Leibniz rule
`norm_iteratedFDeriv_mul_le` splits it. Item 9 bounds `‖D^i A‖` by
`bracketDerivConst i r · ⟨k,η⟩^{r-i} ≤ bracketDerivConst N r · ⟨k,η⟩^r` (using `⟨k,η⟩ ≥ 1` twice,
once for the exponent and once for the order-monotone constant), and
`norm_iteratedFDeriv_exp_le` bounds `‖D^{N-i} B‖` by `expDerivBound N (psiSup N μ p) · B`, the
hypothesis of that lemma being `norm_iteratedFDeriv_gevreyExponent_le`. Summing `Σ_i C(N,i) = 2^N`
gives the constant.

**Stronger than the source's regime in three ways, all measured rather than intended.** The source
carries `0 < p`, `0 ≤ r` and `0 ≤ μ`; none is used. `p ≤ 1` is spent in exactly one place
(`norm_iteratedFDeriv_gevreyExponent_le`, where `p ≤ 1 ≤ j` makes `⟨k,η⟩^{p-j} ≤ 1`) and nothing
needs `p` positive; the polynomial leg needs only `⟨k,η⟩^{r-i} ≤ ⟨k,η⟩^r`, which is `0 ≤ i` and not
`0 ≤ r`.

**`hmu : 0 ≤ mu` dropped by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`{mu p r : ℝ} (hmu : 0 ≤ mu) (hp1 : p ≤ 1)`, and the docstring above previously read "Only `0 ≤ μ`
survives, in pulling `μ` out of the exponent's derivatives." It does not survive: pulling `μ` out
produces `|μ|`, and `psiSup` now carries `|μ|`, so the bound holds at the same constant for every
real `μ`. The value of `symbolDerivConst` is unchanged on `μ ≥ 0`, so no landed consumer's bound
moved — only its argument list shrank. This is what `μ⁻¹ = Ψ_{0,-r_*,s_*}` needs. -/
theorem norm_iteratedFDeriv_sobolevGevreyWeight_le {mu p r : ℝ}
    (hp1 : p ≤ 1) (k : Fin d → ℤ) (N : ℕ) (η : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ N
        (fun ζ : EuclideanSpace ℝ (Fin n) => sobolevGevreyWeight r mu p k ζ) η‖
      ≤ symbolDerivConst N mu p r * sobolevGevreyWeight r mu p k η := by
  set A : EuclideanSpace ℝ (Fin n) → ℝ := fun ζ => mixedBracket k ζ ^ r with hAdef
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun ζ => mu * mixedBracket k ζ ^ p with hψdef
  set P : ℝ := psiSup N mu p with hPdef
  have hP1 : (1 : ℝ) ≤ P := one_le_psiSup N mu p
  have hb1 : (1 : ℝ) ≤ mixedBracket k η := one_le_mixedBracket k η
  have hb0 : (0 : ℝ) < mixedBracket k η := lt_of_lt_of_le zero_lt_one hb1
  have hcA : ContDiff ℝ ⊤ A := contDiff_mixedBracket_rpow k r
  have hcψ : ContDiff ℝ ⊤ ψ := contDiff_const.mul (contDiff_mixedBracket_rpow k p)
  have hcB : ContDiff ℝ ⊤ (fun ζ : EuclideanSpace ℝ (Fin n) => Real.exp (ψ ζ)) :=
    Real.contDiff_exp.comp hcψ
  -- the weight is the product
  have hprod : (fun ζ : EuclideanSpace ℝ (Fin n) => sobolevGevreyWeight r mu p k ζ)
      = fun ζ => A ζ * Real.exp (ψ ζ) := by
    funext ζ
    rw [sobolevGevreyWeight, hAdef, hψdef]
  -- the exponential half
  have hexpbd := norm_iteratedFDeriv_exp_le hcψ hP1 N
    (fun j hj hjN ζ => norm_iteratedFDeriv_gevreyExponent_le hp1 k N hj hjN ζ)
  -- the outer Leibniz sum, bounded termwise
  have hterm : ∀ i ∈ Finset.range (N + 1), (N.choose i : ℝ)
        * ‖iteratedFDeriv ℝ i A η‖
        * ‖iteratedFDeriv ℝ (N - i) (fun ζ : EuclideanSpace ℝ (Fin n) => Real.exp (ψ ζ)) η‖
      ≤ (N.choose i : ℝ)
          * (bracketDerivConst N r * mixedBracket k η ^ r)
          * (expDerivBound N P * Real.exp (ψ η)) := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc0 : (0 : ℝ) ≤ (N.choose i : ℝ) := Nat.cast_nonneg _
    -- the polynomial factor
    have hA : ‖iteratedFDeriv ℝ i A η‖ ≤ bracketDerivConst N r * mixedBracket k η ^ r := by
      have h9 := norm_iteratedFDeriv_mixedBracket_rpow_le (rho := r) k i η
      rw [← hAdef] at h9
      refine le_trans h9 ?_
      have hexp : mixedBracket k η ^ (r - (i : ℝ)) ≤ mixedBracket k η ^ r := by
        refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
        have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith
      have hconst : bracketDerivConst i r ≤ bracketDerivConst N r :=
        bracketDerivConst_mono_order hiN r
      have h1 : (0 : ℝ) ≤ bracketDerivConst i r := (bracketDerivConst_pos i r).le
      have h2 : (0 : ℝ) ≤ mixedBracket k η ^ (r - (i : ℝ)) := Real.rpow_nonneg hb0.le _
      have h3 : (0 : ℝ) ≤ mixedBracket k η ^ r := Real.rpow_nonneg hb0.le _
      nlinarith [hexp, hconst, h1, h2, h3]
    -- the exponential factor
    have hB : ‖iteratedFDeriv ℝ (N - i)
        (fun ζ : EuclideanSpace ℝ (Fin n) => Real.exp (ψ ζ)) η‖
        ≤ expDerivBound N P * Real.exp (ψ η) := by
      refine le_trans (hexpbd (N - i) (by omega) η) ?_
      refine mul_le_mul_of_nonneg_right
        (expDerivBound_mono_order hP1 (Nat.sub_le N i)) (Real.exp_pos _).le
    have hApos : (0 : ℝ) ≤ bracketDerivConst N r * mixedBracket k η ^ r :=
      mul_nonneg (bracketDerivConst_pos N r).le (Real.rpow_nonneg hb0.le _)
    have hBnn : (0 : ℝ) ≤ ‖iteratedFDeriv ℝ (N - i)
        (fun ζ : EuclideanSpace ℝ (Fin n) => Real.exp (ψ ζ)) η‖ := norm_nonneg _
    refine mul_le_mul (mul_le_mul_of_nonneg_left hA hc0) hB hBnn (mul_nonneg hc0 hApos)
  have hsumchoose : ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) = 2 ^ N := by
    have h := Nat.sum_range_choose N
    calc ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ)
        = ((∑ i ∈ Finset.range (N + 1), N.choose i : ℕ) : ℝ) := by push_cast; ring
      _ = ((2 ^ N : ℕ) : ℝ) := by rw [h]
      _ = 2 ^ N := by push_cast; ring
  rw [hprod]
  calc ‖iteratedFDeriv ℝ N (fun ζ : EuclideanSpace ℝ (Fin n) => A ζ * Real.exp (ψ ζ)) η‖
      ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ‖iteratedFDeriv ℝ i A η‖
          * ‖iteratedFDeriv ℝ (N - i)
              (fun ζ : EuclideanSpace ℝ (Fin n) => Real.exp (ψ ζ)) η‖ :=
        norm_iteratedFDeriv_mul_le hcA hcB η le_top
    _ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ)
          * (bracketDerivConst N r * mixedBracket k η ^ r)
          * (expDerivBound N P * Real.exp (ψ η)) := Finset.sum_le_sum hterm
    _ = 2 ^ N * (bracketDerivConst N r * mixedBracket k η ^ r)
          * (expDerivBound N P * Real.exp (ψ η)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hsumchoose]
    _ = symbolDerivConst N mu p r * (A η * Real.exp (ψ η)) := by
        rw [symbolDerivConst, hAdef, hPdef]
        ring

end Weight

end CylinderFourier
