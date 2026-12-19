import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket

/-!
# `lem:P11-bracket-deriv` — the derivative gain of a real power of the mixed bracket (P11 item 9)

Every derivative of `⟨k,·⟩^ρ` in the velocity frequency gains one half-order of decay:

    ‖D^N (⟨k,·⟩^ρ)(η)‖ ≤ c(n,N,ρ) · ⟨k,η⟩^{ρ-N},

uniformly in the lattice mode `k` — the constant depends on `(n, N, ρ)` only. This is the
statement two earlier packets postponed (P09's `lem:P09-symbol`, its gate G5; P11's own Risks 1-2),
and the register entry `MATH-P11-symbolderiv` records that the postponement was **scope and
placement, never a mathematical obstacle**.

## The normalization that makes it elementary: no `Real.sqrt` anywhere

`run_acceleration.md` §3.6. The bracket is rewritten **once**, at the top of the file, as a real
power of a *quadratic* radicand:

    ⟨k,ζ⟩^ρ = R_c(ζ)^{ρ/2},     R_c(ζ) = c + ‖ζ‖²,     c = 1 + |k|² ≥ 1.

After that the whole analysis is `Real.rpow` of a radicand `≥ 1`, `Real.sqrt` never appears, and
the mode `k` survives only through the constant `c` — which is why the bound is `k`-uniform for
free rather than by an estimate. Everything below `radQuad` is stated over an **arbitrary real
inner product space**, both because nothing needs more and because `EuclideanSpace ℝ (Fin n)`'s
instance search is expensive enough to time out the elaborator on `innerSL`.

## The induction

`R_c` is a quadratic, so its gradient is *linear*: `D R_c = gradQuad`, a fixed continuous linear
map with `‖gradQuad ζ‖ = 2‖ζ‖` and `‖gradQuad‖ ≤ 2`. Hence

    D(R_c^θ) = (θ · R_c^{θ-1}) • gradQuad,

a **scalar times a linear map**, and `norm_iteratedFDeriv_smul_le` applies. The linear factor's own
iterated derivatives vanish from order `2` on, so of the `N+1` Leibniz terms only **two** survive:

    ‖D^{N+1}(R_c^θ)‖ ≤ 2|θ| ( ‖D^N(R_c^{θ-1})‖·‖ζ‖ + N·‖D^{N-1}(R_c^{θ-1})‖ ).

With `‖ζ‖ ≤ R_c^{1/2}` both terms carry `R_c^{θ-(N+1)/2}`, which is the claim. That is the whole
proof; the two-term collapse is what makes it an induction rather than a Faà-di-Bruno expansion.

Because the step consumes orders `N` **and** `N-1`, the induction is run on the strengthened
statement "for every `M ≤ N`" — a single-step induction on a `∀ M ≤ N` conjunction rather than a
two-step recursion, which also keeps the constant in closed form.

## The constant

`radDerivConst N θ = (2(1+|θ|+N)(1+N))^N`, in **closed form** rather than by recursion. It is
`≥ 1`, nondecreasing in the order (`radDerivConst_mono_order`) and in `|θ|`, and those are exactly
the three properties the two-term step needs. It is a bound and is not claimed sharp.

## Faithfulness

The source states the bound for each partial derivative `∂^γ` at a multi-index `γ` with `|γ| = N`;
the Lean statement is for the operator norm of `iteratedFDeriv ℝ N`, which dominates every partial
derivative and is the form Mathlib's Leibniz rule consumes. See the `alignment:` row.

## Promotion status

`PROM-P11-symbol`, namespace `CylinderFourier` so the move is textual. Nothing here mentions a
Landau-damping parameter.
-/

open CylinderFourier

namespace CylinderFourier

/-! ## The quadratic radicand, over an arbitrary real inner product space -/

section Quadratic

variable {F : Type*} [NormedAddCommGroup F]

/-- The quadratic radicand `R_c(ζ) = c + ‖ζ‖²`. The mixed bracket is its square root at
`c = 1 + |k|²`, and every statement in this file is about real powers of it. -/
noncomputable def radQuad (c : ℝ) (ζ : F) : ℝ := c + ‖ζ‖ ^ 2

theorem radQuad_pos {c : ℝ} (hc : 0 < c) (ζ : F) : 0 < radQuad c ζ := by
  rw [radQuad]; positivity

theorem one_le_radQuad {c : ℝ} (hc : 1 ≤ c) (ζ : F) : 1 ≤ radQuad c ζ := by
  rw [radQuad]
  nlinarith [sq_nonneg ‖ζ‖]

/-- `‖ζ‖ ≤ R_c(ζ)^{1/2}` — the step that converts the linear factor `‖ζ‖` of the Leibniz sum into
half an order of decay. Needs only `c ≥ 0`. -/
theorem norm_le_radQuad_rpow_half {c : ℝ} (hc : 0 ≤ c) (ζ : F) :
    ‖ζ‖ ≤ radQuad c ζ ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  calc ‖ζ‖ = Real.sqrt (‖ζ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ζ)).symm
    _ ≤ Real.sqrt (radQuad c ζ) := Real.sqrt_le_sqrt (by rw [radQuad]; linarith)

/-- `R_c^θ`, the object of the induction. Needs only the norm. -/
noncomputable def radQuadRpow (c θ : ℝ) (ζ : F) : ℝ := radQuad c ζ ^ θ

theorem radQuadRpow_pos {c : ℝ} (hc : 0 < c) (θ : ℝ) (ζ : F) : 0 < radQuadRpow c θ ζ :=
  Real.rpow_pos_of_pos (radQuad_pos hc ζ) θ

variable [InnerProductSpace ℝ F]

/-- The gradient of the quadratic radicand, as a **continuous linear map** `F →L (F →L ℝ)`:
`gradQuad = 2·innerSL`. Its linearity is the whole engine of this file — it is what makes all but
two terms of the Leibniz sum vanish. -/
noncomputable def gradQuad (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    F →L[ℝ] (F →L[ℝ] ℝ) :=
  (2 : ℝ) • (innerSL ℝ : F →L⋆[ℝ] F →L[ℝ] ℝ)

theorem gradQuad_apply (ζ : F) : gradQuad F ζ = (2 : ℝ) • innerSL ℝ ζ := rfl

theorem norm_gradQuad_apply (ζ : F) : ‖gradQuad F ζ‖ = 2 * ‖ζ‖ := by
  rw [gradQuad_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    innerSL_apply_norm]

theorem norm_gradQuad_le : ‖gradQuad F‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ζ => ?_
  rw [norm_gradQuad_apply]

theorem contDiff_radQuad (c : ℝ) : ContDiff ℝ ⊤ (radQuad c : F → ℝ) :=
  contDiff_const.add (contDiff_norm_sq ℝ)

theorem hasFDerivAt_radQuad (c : ℝ) (ζ : F) :
    HasFDerivAt (radQuad c : F → ℝ) (gradQuad F ζ) ζ := by
  have h : HasFDerivAt (fun x : F => ‖x‖ ^ 2) ((2 : ℕ) • innerSL ℝ ζ) ζ :=
    (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt
  have h2 : ((2 : ℕ) • (innerSL ℝ ζ : F →L[ℝ] ℝ)) = gradQuad F ζ := by
    rw [gradQuad_apply, two_nsmul, two_smul]
  rw [← h2]
  exact h.const_add c

/-! ## Real powers of the radicand -/

theorem contDiff_radQuadRpow {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    ContDiff ℝ ⊤ (radQuadRpow c θ : F → ℝ) :=
  (contDiff_radQuad c).rpow_const_of_ne fun x => (radQuad_pos hc x).ne'

/-- The chain rule at the radicand: `D(R_c^θ) = (θ·R_c^{θ-1}) • gradQuad`, a **scalar times a
linear map**. -/
theorem fderiv_radQuadRpow {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    fderiv ℝ (radQuadRpow c θ : F → ℝ)
      = fun ζ => (θ * radQuadRpow c (θ - 1) ζ) • gradQuad F ζ := by
  funext ζ
  have h : HasFDerivAt (radQuadRpow c θ : F → ℝ)
      ((θ * radQuad c ζ ^ (θ - 1)) • gradQuad F ζ) ζ :=
    (hasFDerivAt_radQuad c ζ).rpow_const (Or.inl (radQuad_pos hc ζ).ne')
  exact h.fderiv

end Quadratic

/-! ## The constant -/

/-- **`lem:P11-bracket-deriv`'s constant, in closed form.**

`radDerivConst N θ = (2(1+|θ|+N)(1+N))^N`.

Not a recursion: the two-term step needs only that this is `≥ 1`, nondecreasing in the order and
nondecreasing in `|θ|`, and a closed form supplies all three without a well-founded definition.
An explicit **bound**, never claimed sharp. -/
noncomputable def radDerivConst (N : ℕ) (θ : ℝ) : ℝ :=
  (2 * (1 + |θ| + N) * (1 + N)) ^ N

/-- The base of `radDerivConst` is `≥ 2`. -/
theorem two_le_radDerivBase (N : ℕ) (θ : ℝ) : 2 ≤ 2 * (1 + |θ| + N) * (1 + N) := by
  have h1 : (1 : ℝ) ≤ 1 + |θ| + N := by
    have := abs_nonneg θ
    have := Nat.cast_nonneg (α := ℝ) N
    linarith
  have h2 : (1 : ℝ) ≤ 1 + N := by
    have := Nat.cast_nonneg (α := ℝ) N
    linarith
  nlinarith

theorem one_le_radDerivConst (N : ℕ) (θ : ℝ) : 1 ≤ radDerivConst N θ := by
  rw [radDerivConst]
  exact one_le_pow₀ (by linarith [two_le_radDerivBase N θ])

theorem radDerivConst_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ radDerivConst N θ :=
  le_trans zero_le_one (one_le_radDerivConst N θ)

/-- `radDerivConst` is nondecreasing in the order, at a **fixed** exponent: the base grows with
the order index and so does the power. This is the property the `N-1` term of the Leibniz step
consumes. -/
theorem radDerivConst_mono_order {M N : ℕ} (h : M ≤ N) (θ : ℝ) :
    radDerivConst M θ ≤ radDerivConst N θ := by
  rw [radDerivConst, radDerivConst]
  have hMN : (M : ℝ) ≤ N := Nat.cast_le.mpr h
  have hbM : (0 : ℝ) ≤ 2 * (1 + |θ| + M) * (1 + M) := by positivity
  have hbase : 2 * (1 + |θ| + (M : ℝ)) * (1 + M) ≤ 2 * (1 + |θ| + N) * (1 + N) := by
    have h1 : (0 : ℝ) ≤ |θ| := abs_nonneg θ
    have h2 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  calc (2 * (1 + |θ| + (M : ℝ)) * (1 + M)) ^ M
      ≤ (2 * (1 + |θ| + (N : ℝ)) * (1 + N)) ^ M := pow_le_pow_left₀ hbM hbase M
    _ ≤ (2 * (1 + |θ| + (N : ℝ)) * (1 + N)) ^ N :=
        pow_le_pow_right₀ (by linarith [two_le_radDerivBase N θ]) h

/-- The arithmetic of the induction step, isolated: the two surviving Leibniz terms fit inside the
next constant.

`2|θ|·(radDerivConst N (θ-1) + N·radDerivConst (N-1) (θ-1)) ≤ radDerivConst (N+1) θ`.

Both inner constants are bounded by `B^N` with `B = 2(2+|θ|+N)(1+N)` (using `|θ-1| ≤ |θ|+1` and
order monotonicity), and `radDerivConst (N+1) θ = B'^{N+1}` with `B' = 2(2+|θ|+N)(2+N) ≥ B`; the
leftover factor `B'` dominates `2|θ|(1+N)`. -/
theorem radDerivConst_step (N : ℕ) (θ : ℝ) :
    2 * |θ| * (radDerivConst N (θ - 1) + N * radDerivConst (N - 1) (θ - 1))
      ≤ radDerivConst (N + 1) θ := by
  have habs : |θ - 1| ≤ |θ| + 1 := by
    calc |θ - 1| ≤ |θ| + |(1 : ℝ)| := abs_sub _ _
      _ = |θ| + 1 := by rw [abs_one]
  set B : ℝ := 2 * (2 + |θ| + N) * (1 + N) with hBdef
  set B' : ℝ := 2 * (2 + |θ| + N) * (2 + N) with hB'def
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hθ0 : (0 : ℝ) ≤ |θ| := abs_nonneg θ
  have hB2 : (2 : ℝ) ≤ B := by rw [hBdef]; nlinarith
  have hB0 : (0 : ℝ) ≤ B := by linarith
  have hBB' : B ≤ B' := by rw [hBdef, hB'def]; nlinarith
  have hB'2 : (2 : ℝ) ≤ B' := le_trans hB2 hBB'
  -- both constants are at most `B^N`
  have hbase : 2 * (1 + |θ - 1| + (N : ℝ)) * (1 + N) ≤ B := by
    rw [hBdef]; nlinarith
  have hbase0 : (0 : ℝ) ≤ 2 * (1 + |θ - 1| + (N : ℝ)) * (1 + N) := by positivity
  have hCN : radDerivConst N (θ - 1) ≤ B ^ N := by
    rw [radDerivConst]
    exact pow_le_pow_left₀ hbase0 hbase N
  have hCN1 : radDerivConst (N - 1) (θ - 1) ≤ B ^ N :=
    le_trans (radDerivConst_mono_order (Nat.sub_le N 1) (θ - 1)) hCN
  -- assemble
  have hBN : B ^ N ≤ B' ^ N := pow_le_pow_left₀ hB0 hBB' N
  have hBN0 : (0 : ℝ) ≤ B ^ N := pow_nonneg hB0 N
  have hcoef : 2 * |θ| * (1 + (N : ℝ)) ≤ B' := by rw [hB'def]; nlinarith
  have hsum : radDerivConst N (θ - 1) + N * radDerivConst (N - 1) (θ - 1)
      ≤ (1 + (N : ℝ)) * B ^ N := by
    have := mul_le_mul_of_nonneg_left hCN1 hN0
    nlinarith [hCN]
  calc 2 * |θ| * (radDerivConst N (θ - 1) + N * radDerivConst (N - 1) (θ - 1))
      ≤ 2 * |θ| * ((1 + (N : ℝ)) * B ^ N) := by
        refine mul_le_mul_of_nonneg_left hsum ?_
        positivity
    _ = (2 * |θ| * (1 + (N : ℝ))) * B ^ N := by ring
    _ ≤ B' * B' ^ N := by
        refine mul_le_mul hcoef (le_trans hBN (le_refl _)) hBN0 (by linarith)
    _ = radDerivConst (N + 1) θ := by
        rw [radDerivConst, hB'def]
        push_cast
        rw [pow_succ]
        ring_nf


/-! ## The linear factor's iterated derivatives -/

section LinearFactor

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_iteratedFDeriv_gradQuad_zero (ζ : F) :
    ‖iteratedFDeriv ℝ 0 (gradQuad F) ζ‖ = 2 * ‖ζ‖ := by
  rw [norm_iteratedFDeriv_zero, norm_gradQuad_apply]

theorem norm_iteratedFDeriv_gradQuad_one_le (ζ : F) :
    ‖iteratedFDeriv ℝ 1 (gradQuad F) ζ‖ ≤ 2 := by
  have h : ‖iteratedFDeriv ℝ 0 (fderiv ℝ (gradQuad F : F → (F →L[ℝ] ℝ))) ζ‖
      = ‖iteratedFDeriv ℝ 1 (gradQuad F : F → (F →L[ℝ] ℝ)) ζ‖ := norm_iteratedFDeriv_fderiv
  rw [← h, norm_iteratedFDeriv_zero, (gradQuad F).fderiv]
  exact norm_gradQuad_le

/-- **The two-term collapse.** All iterated derivatives of the linear factor vanish from order `2`
on, because its own derivative is *constant*. This is why the Leibniz sum of the induction step has
only two surviving terms, and it is what keeps the whole argument an induction rather than a
Faà-di-Bruno expansion. -/
theorem norm_iteratedFDeriv_gradQuad_eq_zero {j : ℕ} (hj : 2 ≤ j) (ζ : F) :
    ‖iteratedFDeriv ℝ j (gradQuad F) ζ‖ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  have hfd : fderiv ℝ (gradQuad F : F → (F →L[ℝ] ℝ)) = fun _ => (gradQuad F) := by
    funext x; exact (gradQuad F).fderiv
  have h : ‖iteratedFDeriv ℝ m (fderiv ℝ (gradQuad F : F → (F →L[ℝ] ℝ))) ζ‖
      = ‖iteratedFDeriv ℝ (m + 1) (gradQuad F : F → (F →L[ℝ] ℝ)) ζ‖ := norm_iteratedFDeriv_fderiv
  rw [hfd, iteratedFDeriv_const_of_ne hm] at h
  simpa using h.symm

end LinearFactor

/-! ## The core induction -/

section CoreBound

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The core of `lem:P11-bracket-deriv`**, over an arbitrary real inner product space: every
derivative of a real power of the quadratic radicand gains half an order,

`‖D^N (R_c^θ)(ζ)‖ ≤ radDerivConst N θ · R_c(ζ)^{θ - N/2}`,

uniformly in `c ≥ 1` — in particular uniformly in the lattice mode once `c = 1 + |k|²`.

Proved by induction on `N` through the **strengthened** statement "for every `M ≤ N`", because the
step consumes orders `N` and `N-1` simultaneously. The step is: `norm_iteratedFDeriv_fderiv` (trade
`D^{N+1}` for `D^N` of the derivative), `fderiv_radQuadRpow` (which exhibits that derivative as
scalar × linear), `norm_iteratedFDeriv_smul_le` (Leibniz),
`norm_iteratedFDeriv_gradQuad_eq_zero` (the two-term collapse), and
`norm_le_radQuad_rpow_half` to convert the surviving `‖ζ‖` into the missing half-order. The
constant arithmetic is `radDerivConst_step`. -/
theorem norm_iteratedFDeriv_radQuadRpow_le {c : ℝ} (hc : 1 ≤ c) (N : ℕ) (θ : ℝ) (ζ : F) :
    ‖iteratedFDeriv ℝ N (radQuadRpow c θ : F → ℝ) ζ‖
      ≤ radDerivConst N θ * radQuad c ζ ^ (θ - (N : ℝ) / 2) := by
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le zero_lt_one hc
  suffices H : ∀ p : ℕ, ∀ M ≤ p, ∀ (t : ℝ) (z : F),
      ‖iteratedFDeriv ℝ M (radQuadRpow c t : F → ℝ) z‖
        ≤ radDerivConst M t * radQuad c z ^ (t - (M : ℝ) / 2) by
    exact H N N le_rfl θ ζ
  intro p
  induction p with
  | zero =>
    intro M hM t z
    have hM0 : M = 0 := Nat.le_zero.mp hM
    subst hM0
    have hR : (0 : ℝ) < radQuad c z := radQuad_pos hc0 z
    rw [norm_iteratedFDeriv_zero, radDerivConst]
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero]
    rw [radQuadRpow, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hR t)]
  | succ p ih =>
    intro M hM t z
    rcases Nat.lt_or_ge M (p + 1) with hlt | hge
    · exact ih M (by omega) t z
    have hMeq : M = p + 1 := by omega
    subst hMeq
    have hR : (0 : ℝ) < radQuad c z := radQuad_pos hc0 z
    set a : ℕ → ℝ := fun i => ‖iteratedFDeriv ℝ i (radQuadRpow c (t - 1) : F → ℝ) z‖ with hadef
    set G : ℕ → ℝ := fun j => ‖iteratedFDeriv ℝ j (gradQuad F) z‖ with hGdef
    have hann : ∀ i, 0 ≤ a i := fun i => norm_nonneg _
    -- (1) the Leibniz bound, after trading `D^{p+1}` for `D^p` of the derivative
    have hu : ContDiff ℝ ⊤ (fun y : F => t * radQuadRpow c (t - 1) y) :=
      contDiff_const.mul (contDiff_radQuadRpow hc0 (t - 1))
    have hui : ∀ i : ℕ,
        ‖iteratedFDeriv ℝ i (fun y : F => t * radQuadRpow c (t - 1) y) z‖ = |t| * a i := by
      intro i
      have heq : iteratedFDeriv ℝ i (fun y : F => t * radQuadRpow c (t - 1) y) z
          = t • iteratedFDeriv ℝ i (radQuadRpow c (t - 1) : F → ℝ) z := by
        have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := i) (a := t)
          (f := (radQuadRpow c (t - 1) : F → ℝ)) (x := z)
          (((contDiff_radQuadRpow hc0 (t - 1)).contDiffAt).of_le le_top)
        simpa [smul_eq_mul] using h
      rw [heq, norm_smul, Real.norm_eq_abs]
    have hLeib : ‖iteratedFDeriv ℝ (p + 1) (radQuadRpow c t : F → ℝ) z‖
        ≤ ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (|t| * a i) * G (p - i) := by
      have hstep : ‖iteratedFDeriv ℝ (p + 1) (radQuadRpow c t : F → ℝ) z‖
          = ‖iteratedFDeriv ℝ p (fderiv ℝ (radQuadRpow c t : F → ℝ)) z‖ :=
        norm_iteratedFDeriv_fderiv.symm
      rw [hstep, fderiv_radQuadRpow hc0 t]
      have h := norm_iteratedFDeriv_smul_le (𝕜 := ℝ)
        (f := fun y : F => t * radQuadRpow c (t - 1) y) (g := (gradQuad F : F → (F →L[ℝ] ℝ)))
        hu (gradQuad F).contDiff z (n := p) le_top
      refine le_trans h (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hui i]
    -- (2) the sum collapses: only `i = p` and `i = p-1` survive
    have hcollapse : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (|t| * a i) * G (p - i)
        ≤ |t| * a p * (2 * ‖z‖) + (p : ℝ) * (|t| * a (p - 1)) * 2 := by
      rcases p with - | m
      · have hG0 : G (0 - 0) = 2 * ‖z‖ := by
          simp only [hGdef, Nat.sub_self, norm_iteratedFDeriv_zero, norm_gradQuad_apply]
        rw [Finset.sum_range_one, hG0]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero]
        exact le_of_eq (by ring)
      · have hzero : ∑ i ∈ Finset.range m, ((m + 1).choose i : ℝ) * (|t| * a i) * G (m + 1 - i)
            = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i < m := Finset.mem_range.mp hi
          have h2 : 2 ≤ m + 1 - i := by omega
          simp only [hGdef]
          rw [norm_iteratedFDeriv_gradQuad_eq_zero h2, mul_zero]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hzero, zero_add]
        have hG0 : G (m + 1 - (m + 1)) = 2 * ‖z‖ := by
          simp only [hGdef, Nat.sub_self, norm_iteratedFDeriv_zero, norm_gradQuad_apply]
        have hG1 : G (m + 1 - m) ≤ 2 := by
          simp only [hGdef, Nat.add_sub_cancel_left]
          exact norm_iteratedFDeriv_gradQuad_one_le z
        have hchoose1 : ((m + 1).choose m : ℝ) = (m : ℝ) + 1 := by
          rw [Nat.choose_succ_self_right]
          push_cast
          ring
        rw [Nat.choose_self, hG0, hchoose1]
        have hstep1 : ((m : ℝ) + 1) * (|t| * a m) * G (m + 1 - m)
            ≤ ((m : ℝ) + 1) * (|t| * a m) * 2 := by
          refine mul_le_mul_of_nonneg_left hG1 ?_
          have h1 := abs_nonneg t
          have h2 := hann m
          have h3 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          positivity
        have hidx : (m + 1) - 1 = m := by omega
        rw [hidx]
        push_cast
        nlinarith [hstep1, hann m, hann (m + 1), abs_nonneg t, norm_nonneg z]
    -- (3) the induction hypotheses at orders `p` and `p-1`, at the shifted exponent
    have hexp : ∀ x : ℝ, radQuad c z ^ x * radQuad c z ^ (1 / 2 : ℝ)
        = radQuad c z ^ (x + 1 / 2) := fun x => (Real.rpow_add hR x _).symm
    have hIHp : a p ≤ radDerivConst p (t - 1) * radQuad c z ^ (t - 1 - (p : ℝ) / 2) :=
      ih p le_rfl (t - 1) z
    have hterm1 : |t| * a p * (2 * ‖z‖)
        ≤ 2 * |t| * radDerivConst p (t - 1) * radQuad c z ^ (t - ((p : ℝ) + 1) / 2) := by
      have hnz : ‖z‖ ≤ radQuad c z ^ (1 / 2 : ℝ) := norm_le_radQuad_rpow_half hc0.le z
      have hcnn : (0 : ℝ) ≤ radDerivConst p (t - 1) := radDerivConst_nonneg p (t - 1)
      have hstep : a p * ‖z‖
          ≤ (radDerivConst p (t - 1) * radQuad c z ^ (t - 1 - (p : ℝ) / 2))
              * radQuad c z ^ (1 / 2 : ℝ) := by
        refine mul_le_mul hIHp hnz (norm_nonneg z) ?_
        exact mul_nonneg hcnn (Real.rpow_nonneg hR.le _)
      have hcollect : (radDerivConst p (t - 1) * radQuad c z ^ (t - 1 - (p : ℝ) / 2))
            * radQuad c z ^ (1 / 2 : ℝ)
          = radDerivConst p (t - 1) * radQuad c z ^ (t - ((p : ℝ) + 1) / 2) := by
        rw [mul_assoc, hexp]
        congr 2
        ring
      rw [hcollect] at hstep
      nlinarith [hstep, abs_nonneg t, hann p, norm_nonneg z, hcnn,
        Real.rpow_nonneg hR.le (t - ((p : ℝ) + 1) / 2)]
    have hterm2 : (p : ℝ) * (|t| * a (p - 1)) * 2
        ≤ 2 * |t| * ((p : ℝ) * radDerivConst (p - 1) (t - 1))
            * radQuad c z ^ (t - ((p : ℝ) + 1) / 2) := by
      rcases p with - | m
      · simp
      · have hIH : a m ≤ radDerivConst m (t - 1) * radQuad c z ^ (t - 1 - (m : ℝ) / 2) :=
          ih m (by omega) (t - 1) z
        have hexp2 : t - 1 - (m : ℝ) / 2 = t - (((m + 1 : ℕ) : ℝ) + 1) / 2 := by
          push_cast; ring
        rw [hexp2] at hIH
        have hidx : (m + 1) - 1 = m := by omega
        rw [hidx]
        have hcoef : (0 : ℝ) ≤ 2 * |t| * ((m + 1 : ℕ) : ℝ) := by positivity
        calc ((m + 1 : ℕ) : ℝ) * (|t| * a m) * 2
            = (2 * |t| * ((m + 1 : ℕ) : ℝ)) * a m := by ring
          _ ≤ (2 * |t| * ((m + 1 : ℕ) : ℝ))
                * (radDerivConst m (t - 1)
                    * radQuad c z ^ (t - (((m + 1 : ℕ) : ℝ) + 1) / 2)) :=
              mul_le_mul_of_nonneg_left hIH hcoef
          _ = 2 * |t| * (((m + 1 : ℕ) : ℝ) * radDerivConst m (t - 1))
                * radQuad c z ^ (t - (((m + 1 : ℕ) : ℝ) + 1) / 2) := by ring
    -- (4) the constant arithmetic
    have hconst := radDerivConst_step p t
    have hRnn : (0 : ℝ) ≤ radQuad c z ^ (t - ((p : ℝ) + 1) / 2) := Real.rpow_nonneg hR.le _
    have hfinal : 2 * |t| * radDerivConst p (t - 1) * radQuad c z ^ (t - ((p : ℝ) + 1) / 2)
          + 2 * |t| * ((p : ℝ) * radDerivConst (p - 1) (t - 1))
              * radQuad c z ^ (t - ((p : ℝ) + 1) / 2)
        ≤ radDerivConst (p + 1) t * radQuad c z ^ (t - ((p : ℝ) + 1) / 2) := by
      have hsum : 2 * |t| * radDerivConst p (t - 1)
          + 2 * |t| * ((p : ℝ) * radDerivConst (p - 1) (t - 1)) ≤ radDerivConst (p + 1) t := by
        nlinarith [hconst]
      nlinarith [hsum, hRnn]
    have hcast : t - (((p + 1 : ℕ) : ℝ)) / 2 = t - ((p : ℝ) + 1) / 2 := by push_cast; ring
    calc ‖iteratedFDeriv ℝ (p + 1) (radQuadRpow c t : F → ℝ) z‖
        ≤ ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (|t| * a i) * G (p - i) := hLeib
      _ ≤ |t| * a p * (2 * ‖z‖) + (p : ℝ) * (|t| * a (p - 1)) * 2 := hcollapse
      _ ≤ 2 * |t| * radDerivConst p (t - 1) * radQuad c z ^ (t - ((p : ℝ) + 1) / 2)
            + 2 * |t| * ((p : ℝ) * radDerivConst (p - 1) (t - 1))
                * radQuad c z ^ (t - ((p : ℝ) + 1) / 2) := add_le_add hterm1 hterm2
      _ ≤ radDerivConst (p + 1) t * radQuad c z ^ (t - ((p : ℝ) + 1) / 2) := hfinal
      _ = radDerivConst (p + 1) t * radQuad c z ^ (t - (((p + 1 : ℕ)) : ℝ) / 2) := by
          rw [hcast]

end CoreBound

/-! ## Item 9 — the bound at the mixed bracket

The instantiation `c = 1 + |k|²`, which is `≥ 1` for every mode `k` (including `k = 0`) and is the
**only** place the lattice enters. That is why the constant is `k`-uniform without an estimate. -/

section MixedBracket

variable {d n : ℕ}

/-- `⟨k,ζ⟩ = R_c(ζ)^{1/2}` at `c = 1 + |k|²` — the single rewrite that removes `Real.sqrt` from the
whole development. -/
theorem mixedBracket_eq_radQuad_rpow_half (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k ζ = radQuad (1 + latticeNorm k ^ 2) ζ ^ (1 / 2 : ℝ) := by
  rw [mixedBracket, radQuad, Real.sqrt_eq_rpow]

/-- `1 ≤ 1 + |k|²`, for every mode including `k = 0`. -/
theorem one_le_one_add_latticeNorm_sq (k : Fin d → ℤ) : (1 : ℝ) ≤ 1 + latticeNorm k ^ 2 := by
  nlinarith [sq_nonneg (latticeNorm k)]

/-- Every real power of the mixed bracket is a real power of the quadratic radicand, with the
exponent halved. -/
theorem mixedBracket_rpow_eq_radQuadRpow (k : Fin d → ℤ) (rho : ℝ)
    (ζ : EuclideanSpace ℝ (Fin n)) :
    mixedBracket k ζ ^ rho = radQuadRpow (1 + latticeNorm k ^ 2) (rho / 2) ζ := by
  have hR : (0 : ℝ) ≤ radQuad (1 + latticeNorm k ^ 2) ζ :=
    (radQuad_pos (lt_of_lt_of_le zero_lt_one (one_le_one_add_latticeNorm_sq k)) ζ).le
  rw [mixedBracket_eq_radQuad_rpow_half, radQuadRpow, ← Real.rpow_mul hR]
  congr 1
  ring

/-- **`lem:P11-bracket-deriv`'s constant.** `bracketDerivConst n N ρ = radDerivConst N (ρ/2)`.

**Stronger than the source's display**, which is `c(n,N,ρ)`: the bound below is
**dimension-free**, so there is no `n` argument. The whole argument runs through the scalar
radicand and the operator norm of a single linear map, neither of which sees the dimension, so
carrying an `n` slot would only be a dead parameter at every call site. -/
noncomputable def bracketDerivConst (N : ℕ) (rho : ℝ) : ℝ := radDerivConst N (rho / 2)

theorem one_le_bracketDerivConst (N : ℕ) (rho : ℝ) : 1 ≤ bracketDerivConst N rho :=
  one_le_radDerivConst N (rho / 2)

theorem bracketDerivConst_pos (N : ℕ) (rho : ℝ) : 0 < bracketDerivConst N rho :=
  lt_of_lt_of_le zero_lt_one (one_le_bracketDerivConst N rho)

/-- **`lem:P11-bracket-deriv` (`eq:P11-bracket-deriv`) — P11 item 9.**

Every derivative in the velocity frequency of a real power of the mixed bracket gains one full
order of decay:

`‖D^N (⟨k,·⟩^ρ)(η)‖ ≤ bracketDerivConst N ρ · ⟨k,η⟩^{ρ-N}`,

for every lattice mode `k` (including `k = 0`), every real `ρ` of either sign, every order `N` and
every `η`. **No hypothesis at all** — the radicand `1 + |k|² + ‖η‖²` is `≥ 1` unconditionally, which
is what removes the side conditions that a bound stated at `Real.sqrt` would carry.

Two earlier packets postponed this statement (P09's `lem:P09-symbol` at its gate G5, and P11's own
Risks 1–2). The register entry `MATH-P11-symbolderiv` records that the postponement was scope and
placement rather than an obstacle, and this is the discharge.

Immediate from `norm_iteratedFDeriv_radQuadRpow_le` at `c = 1 + |k|²` and `θ = ρ/2`, through
`mixedBracket_rpow_eq_radQuadRpow`; the exponent identity is `ρ/2 - N/2 = (ρ-N)/2`.

**Faithfulness.** The source states the bound for each partial derivative `∂^γ` with `|γ| = N`; this
is the operator norm of `iteratedFDeriv ℝ N`, which dominates every such partial derivative and is
the form Mathlib's Leibniz rule consumes. -/
theorem norm_iteratedFDeriv_mixedBracket_rpow_le (k : Fin d → ℤ) {rho : ℝ} (N : ℕ)
    (η : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ N (fun ζ : EuclideanSpace ℝ (Fin n) => mixedBracket k ζ ^ rho) η‖
      ≤ bracketDerivConst N rho * mixedBracket k η ^ (rho - N) := by
  have hc : (1 : ℝ) ≤ 1 + latticeNorm k ^ 2 := one_le_one_add_latticeNorm_sq k
  have hR : (0 : ℝ) ≤ radQuad (1 + latticeNorm k ^ 2) η :=
    (radQuad_pos (lt_of_lt_of_le zero_lt_one hc) η).le
  have hfun : (fun ζ : EuclideanSpace ℝ (Fin n) => mixedBracket k ζ ^ rho)
      = radQuadRpow (1 + latticeNorm k ^ 2) (rho / 2) := by
    funext ζ
    exact mixedBracket_rpow_eq_radQuadRpow k rho ζ
  have hexp : radQuad (1 + latticeNorm k ^ 2) η ^ (rho / 2 - (N : ℝ) / 2)
      = mixedBracket k η ^ (rho - N) := by
    rw [mixedBracket_eq_radQuad_rpow_half, ← Real.rpow_mul hR]
    congr 1
    ring
  rw [hfun, bracketDerivConst, ← hexp]
  exact norm_iteratedFDeriv_radQuadRpow_le hc N (rho / 2) η

end MixedBracket

end CylinderFourier
