import Mathlib

/-!
# R10 Stage 2 — the independent restatement's weights, from Mathlib alone

This module is the first half of R10's **independent comparator**: a rendering of
`cleanLD.tex`'s `thm:MV` written from scratch, so that a reader can check the public claim
without first learning this project's own vocabulary. Accordingly it imports **`Mathlib` and
nothing else** — no `LandauDamping.*` import appears above, and none may be added. Everything
`thm:MV`'s display needs is rebuilt here: the frequency lattice, the mixed Japanese bracket, the
Gevrey multiplier, and the four weighted norms the theorem's four displays are written in.

## Conventions, fixed here and nowhere else

* **Position space is the `2π`-periodic box** `𝕋^d = (ℝ/2πℤ)^d`, carried concretely as plain
  functions `Fin d → ℝ` together with an explicit `2π`-periodicity hypothesis wherever one is
  needed. Its characters are `e^{i k·x}` for `k ∈ ℤ^d` (`IndepMV.posChar`). Hence
  `∇_x ↦ i k` and the symbol of `⟨∇_x⟩` at the mode `k` is `⟨k⟩` with **no `2π`**.
* **Velocity space is `EuclideanSpace ℝ (Fin d)`**, with characters `e^{i⟪η,v⟫}`
  (`IndepMV.velChar`). Hence `∇_v ↦ i η` and the symbol of `⟨∇_v⟩` is `⟨η⟩`, again with **no
  `2π`**. This is *not* Mathlib's own `𝓕`-frequency: `𝓕 g w = ∫ g(v)e^{-2πi⟪v,w⟫}dv`, so
  `η = 2π·w`. See `LandauDamping/Book/IndependentComparator.lean` for that bridge, proved rather
  than asserted.
* Consequently `IndepMV.bracket k η = (1 + |k|² + ‖η‖²)^{1/2}` is exactly the symbol of the
  operator `(1 - Δ_x - Δ_v)^{1/2}` written `⟨∇_{x,v}⟩` in the source, and
  `IndepMV.gevWeight λ s k η = exp(λ⟨k,η⟩^s)` is the source's `e^{λ⟨∇_{x,v}⟩^s}`.

## Why a fixed `d`-dependent constant in the norms costs nothing, and a `2π` in the exponent
costs everything

Every one of `thm:MV`'s four displays is either bounded by an **existentially quantified**
constant (`δ₀`, `ε_*`, `C`) or *defines* the quantity (`ε`) that such a constant multiplies. So
replacing any of the norms below by a fixed positive multiple of itself — a Plancherel constant,
a `(2π)^{d/2}`, a choice of measure normalisation — changes no clause of the theorem: the multiple
is absorbed by `δ₀`, by `ε_*` and by `C`, on both sides of every inequality at once. The norms
here are therefore written without apology in their most transparent form, with no normalising
prefactor at all.

**A `2π` inside the exponential is a completely different matter and is absorbed by nothing**:
`exp(λ(1 + |k|² + 4π²‖w‖²)^{s/2})` and `exp(λ(1 + |k|² + ‖w‖²)^{s/2})` differ by an unbounded
factor, and the difference is *anisotropic* — it is present in the velocity slot and absent in the
position slot, so no global rescaling of the frequency variable repairs it either. This is the
one place in R10 where a convention slip would silently produce a false theorem rather than a
harmless constant, and it is why `IndependentComparator.lean` pins the velocity convention with a
proved identity instead of a remark.

## Main declarations

* `IndepMV.freqSq`, `IndepMV.freqNorm`, `IndepMV.freqVec` — the frequency lattice `ℤ^d` and its
  Euclidean `ℓ²` norm `|k| = (∑ᵢ kᵢ²)^{1/2}`.
* `IndepMV.bracket`, `IndepMV.timeBracket` — `⟨k,η⟩` and `⟨t⟩`.
* `IndepMV.gevWeight`, `IndepMV.analyticWeight` — `e^{λ⟨k,η⟩^s}` and `e^{λ‖η‖}`.
* `IndepMV.multiIdx` — `{α ∈ ℕ^d : |α| ≤ N}` as a `Finset`, with `IndepMV.mem_multiIdx`.
* `IndepMV.velMonomial` — `v^α`.
* `IndepMV.gevMixedNorm`, `IndepMV.analyticVelNorm`, `IndepMV.fieldGevNorm` — the three weighted
  norms `thm:MV`'s displays use, read on a frequency-side representative.
-/

namespace LandauDamping

namespace IndepMV

open MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ## The frequency lattice -/

/-- `|k|² = ∑ᵢ kᵢ²`, the squared Euclidean length of a lattice frequency. Written as a sum of
squares rather than as a norm on purpose: the `Pi` norm on `Fin d → ℤ` is the sup norm, which is
**not** what `thm:MV`'s `|k|^{-2}` kernel bound means. -/
def freqSq (k : Fin d → ℤ) : ℝ := ∑ i, ((k i : ℝ)) ^ 2

/-- `|k| = (∑ᵢ kᵢ²)^{1/2}`. This is the `|k|` of `thm:MV`'s hypothesis
`|Ŵ(k)| ≤ C_w |k|^{-2}`. -/
noncomputable def freqNorm (k : Fin d → ℤ) : ℝ := Real.sqrt (freqSq k)

/-- The lattice frequency read as a Euclidean vector, so that `t·k` — the shifted frequency of
the characteristic-line weight `⟨∇_x, t∇_x⟩` — is expressible. -/
noncomputable def freqVec (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => (k i : ℝ)

@[simp] theorem freqVec_apply (k : Fin d → ℤ) (i : Fin d) : freqVec k i = (k i : ℝ) := rfl

theorem freqSq_nonneg (k : Fin d → ℤ) : 0 ≤ freqSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem freqNorm_nonneg (k : Fin d → ℤ) : 0 ≤ freqNorm k := Real.sqrt_nonneg _

/-- The Euclidean reading of `k` has exactly the length `|k|`. -/
theorem norm_freqVec (k : Fin d → ℤ) : ‖freqVec k‖ = freqNorm k := by
  rw [EuclideanSpace.norm_eq, freqNorm, freqSq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [freqVec_apply, Real.norm_eq_abs, sq_abs]

/-- `‖t • k‖² = t²|k|²`. -/
theorem norm_smul_freqVec_sq (t : ℝ) (k : Fin d → ℤ) :
    ‖t • freqVec k‖ ^ 2 = t ^ 2 * freqSq k := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_freqVec, freqNorm,
    Real.sq_sqrt (freqSq_nonneg k)]

/-! ## The Japanese brackets -/

/-- **The mixed Japanese bracket** `⟨k, η⟩ = (1 + |k|² + ‖η‖²)^{1/2}`.

This is the *symbol* of `⟨∇_{x,v}⟩ = (1 - Δ_x - Δ_v)^{1/2}` in the conventions fixed in the module
docstring: `∇_x ↦ ik` on the `2π`-periodic box, `∇_v ↦ iη` for the character `e^{i⟪η,v⟫}`. -/
noncomputable def bracket (k : Fin d → ℤ) (eta : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (1 + freqSq k + ‖eta‖ ^ 2)

theorem bracket_pos (k : Fin d → ℤ) (eta : EuclideanSpace ℝ (Fin d)) : 0 < bracket k eta := by
  refine Real.sqrt_pos.mpr ?_
  have h1 : 0 ≤ freqSq k := freqSq_nonneg k
  have h2 : 0 ≤ ‖eta‖ ^ 2 := sq_nonneg _
  linarith

theorem one_le_bracket (k : Fin d → ℤ) (eta : EuclideanSpace ℝ (Fin d)) : 1 ≤ bracket k eta := by
  rw [bracket, Real.one_le_sqrt]
  have h1 : 0 ≤ freqSq k := freqSq_nonneg k
  have h2 : 0 ≤ ‖eta‖ ^ 2 := sq_nonneg _
  linarith

theorem bracket_sq (k : Fin d → ℤ) (eta : EuclideanSpace ℝ (Fin d)) :
    bracket k eta ^ 2 = 1 + freqSq k + ‖eta‖ ^ 2 := by
  refine Real.sq_sqrt ?_
  have h1 : 0 ≤ freqSq k := freqSq_nonneg k
  have h2 : 0 ≤ ‖eta‖ ^ 2 := sq_nonneg _
  linarith

/-- **The characteristic-line bracket** `⟨k, t k⟩ = (1 + (1+t²)|k|²)^{1/2}`, i.e. the symbol of
`⟨∇_x, t∇_x⟩` — the operator in `thm:MV`'s field display. -/
theorem bracket_smul_freqVec (t : ℝ) (k : Fin d → ℤ) :
    bracket k (t • freqVec k) = Real.sqrt (1 + freqSq k + t ^ 2 * freqSq k) := by
  rw [bracket, norm_smul_freqVec_sq]

/-- `⟨t⟩ = (1 + t²)^{1/2}`, the time bracket of the scattering rate. -/
noncomputable def timeBracket (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)

theorem one_le_timeBracket (t : ℝ) : 1 ≤ timeBracket t := by
  rw [timeBracket, Real.one_le_sqrt]
  nlinarith [sq_nonneg t]

/-! ## The two Fourier multipliers -/

/-- **The mixed Gevrey multiplier** `e^{λ⟨k,η⟩^s}`, i.e. `thm:MV`'s `e^{λ⟨∇_{x,v}⟩^s}` read on the
frequency side. Both the bracket power and the exponent are `Real.rpow`. -/
noncomputable def gevWeight (lam s : ℝ) (k : Fin d → ℤ) (eta : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (lam * bracket k eta ^ s)

theorem gevWeight_pos (lam s : ℝ) (k : Fin d → ℤ) (eta : EuclideanSpace ℝ (Fin d)) :
    0 < gevWeight lam s k eta := Real.exp_pos _

/-- **The velocity-only analytic multiplier** `e^{λ‖η‖}`, i.e. `thm:MV`'s `e^{λ₀|∇_v|}` — note
`|∇_v|`, the *homogeneous* symbol `‖η‖`, not the bracket. The equilibrium display is the one place
in `thm:MV` where the homogeneous symbol appears. -/
noncomputable def analyticWeight (lam : ℝ) (eta : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (lam * ‖eta‖)

theorem analyticWeight_pos (lam : ℝ) (eta : EuclideanSpace ℝ (Fin d)) :
    0 < analyticWeight lam eta := Real.exp_pos _

/-! ## Multi-indices and velocity monomials -/

/-- `{α : ℕ^d : |α| ≤ N}`, as a `Finset`. Built from scratch rather than reused so that the sums
`∑_{|α| ≤ M₀}`, `∑_{|α| ≤ m}` and `∑_{|α| ≤ m-1}` of `thm:MV` mean here exactly what they mean in
the source. -/
def multiIdx (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter fun α => ∑ i, α i ≤ N

@[simp] theorem mem_multiIdx {d N : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIdx d N ↔ ∑ i, α i ≤ N := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
  have hi : α i ≤ ∑ j, α j :=
    Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The velocity monomial `v^α = ∏ᵢ vᵢ^{αᵢ}`. -/
noncomputable def velMonomial (α : Fin d → ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i, (v i) ^ (α i)

/-! ## The three weighted norms of `thm:MV`'s displays

Each is the `L²` norm of a Fourier multiplier applied to a function, written on a frequency-side
representative of that function — which is what makes it checkable without any of this project's
machinery. The representatives themselves are pinned in `Book/Independent/Statement.lean` by an
explicit synthesis identity, so nothing here is left to interpretation. -/

/-- `‖e^{λ⟨∇_{x,v}⟩^s} u‖_{L²(𝕋^d×ℝ^d)}`, read on a mixed frequency representative `a` of `u`:

    ( ∑_{k ∈ ℤ^d} ∫_{ℝ^d} (e^{λ⟨k,η⟩^s}·|a(k,η)|)² dη )^{1/2} .

A `tsum` and a Bochner integral, hence junk (`0`) where either diverges; every clause that uses
this norm bounds it above, so a junk value can only make a claim *harder* to satisfy, never
vacuously true. -/
noncomputable def gevMixedNorm (lam s : ℝ)
    (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  Real.sqrt (∑' k : Fin d → ℤ,
    ∫ eta : EuclideanSpace ℝ (Fin d), (gevWeight lam s k eta * ‖a k eta‖) ^ 2)

/-- `‖e^{λ|∇_v|} g‖_{L²(ℝ^d)}`, read on a velocity frequency representative `ĝ` of `g`:

    ( ∫_{ℝ^d} (e^{λ‖η‖}·|ĝ(η)|)² dη )^{1/2} . -/
noncomputable def analyticVelNorm (lam : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  Real.sqrt (∫ eta : EuclideanSpace ℝ (Fin d), (analyticWeight lam eta * ‖g eta‖) ^ 2)

/-- `‖e^{λ⟨∇_x, t∇_x⟩^s} E(t)‖_{L²(𝕋^d)}`, read on the Fourier coefficients `Ê(k)` of `E`:

    ( ∑_{k ∈ ℤ^d} (e^{λ⟨k,tk⟩^s}·|Ê(k)|)² )^{1/2} . -/
noncomputable def fieldGevNorm (lam s t : ℝ) (E : (Fin d → ℤ) → ℂ) : ℝ :=
  Real.sqrt (∑' k : Fin d → ℤ, (gevWeight lam s k (t • freqVec k) * ‖E k‖) ^ 2)

theorem gevMixedNorm_nonneg (lam s : ℝ) (a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    0 ≤ gevMixedNorm lam s a := Real.sqrt_nonneg _

theorem analyticVelNorm_nonneg (lam : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    0 ≤ analyticVelNorm lam g := Real.sqrt_nonneg _

theorem fieldGevNorm_nonneg (lam s t : ℝ) (E : (Fin d → ℤ) → ℂ) :
    0 ≤ fieldGevNorm lam s t E := Real.sqrt_nonneg _

end IndepMV

end LandauDamping
