import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Generic Hilbert energy identity (`L4`, reusable)

This module is the abstract, representation-agnostic *energy identity* layer for
the regularized Vlasov–Poisson packet (`P00B_xast_continuation_infra_pedantic`).
It contains **no** VP-specific or `ε`-specific content: everything is stated for an
arbitrary real or complex inner-product space `H` (over a field `𝕜` satisfying
`RCLike 𝕜`) and a `C¹` curve `f : ℝ → H`.

The deliverable of milestone `M003` is the generic energy identity

```text
∀ f ∈ C¹(I; H), ∀ t,  (½) d/dt ‖f t‖² = re ⟪f t, ∂ₜ f t⟫
```

stated with mathlib's inner-product convention (conjugate-linear **first** slot,
so `re ⟪·,·⟫` is the symmetric real-bilinear form `B(u,w) = re ⟪u,w⟫`).  Because
`re` is symmetric (`re ⟪u,w⟫ = re ⟪w,u⟫`) the slot order is immaterial for the
real part, so there is no sign/conjugation hazard in the factor `2`.

Deliverables:

* `AbstractODE.normSq_hasDerivAt` — the workhorse `HasDerivAt` form: if
  `HasDerivAt f f' t` then `t ↦ ‖f t‖²` has derivative `2 * re ⟪f t, f'⟫` at `t`.
  This bundles differentiability with the derivative value and is what the
  right-Dini / Gronwall consumers (`L9` = `M011`, `L10` = `M012`) specialize to
  `H = L²` and `H = X_*`.

* `AbstractODE.normSq_deriv` — the literal `½`-identity in `deriv` form.

* `AbstractODE.normSq_contDiff` — the `C¹` (indeed `Cⁿ`) regularity statement
  `t ↦ ‖f t‖²` for a `Cⁿ` curve.

The proof is the bilinear chain rule: `‖f s‖² = re ⟪f s, f s⟫`, the inner product
is a continuous `ℝ`-bilinear map, and `re = reCLM` is a continuous `ℝ`-linear map.
The carrier `H` is assumed `[NormedSpace ℝ H]` (automatic for the downstream
complex `L²` / `X_*` specializations) so the `ℝ`-calculus over the time variable
applies.
-/

namespace AbstractODE

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H]

/-- **Hilbert energy identity (`HasDerivAt` form, `L4`).**
For a curve `f : ℝ → H` into any real or complex inner-product space with
`HasDerivAt f f' t`, the squared norm `t ↦ ‖f t‖²` is differentiable at `t` with
derivative `2 · re ⟪f t, f'⟫` (mathlib convention: `⟪·,·⟫` conjugate-linear in the
first slot). Equivalently `(½) d/dt ‖f t‖² = re ⟪f t, ∂ₜ f t⟫`. -/
theorem normSq_hasDerivAt {f : ℝ → H} {f' : H} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * RCLike.re (inner 𝕜 (f t) f')) t := by
  -- Differentiate `s ↦ ⟪f s, f s⟫` by the bilinear chain rule for the inner product.
  have hinner : HasDerivAt (fun s => inner 𝕜 (f s) (f s))
      (inner 𝕜 (f t) f' + inner 𝕜 f' (f t)) t := hf.inner 𝕜 hf
  -- Post-compose with the continuous `ℝ`-linear map `re = reCLM`.
  have hre := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivAt _ hinner
  simp only [Function.comp_def, RCLike.reCLM_apply] at hre
  -- Rewrite the curve `s ↦ re ⟪f s, f s⟫` as `s ↦ ‖f s‖²`.
  have efun : (fun s => RCLike.re (inner 𝕜 (f s) (f s))) = fun s => ‖f s‖ ^ 2 :=
    funext fun s => inner_self_eq_norm_sq (𝕜 := 𝕜) (f s)
  -- Collapse the symmetric real part: `re ⟪f',f t⟫ = re ⟪f t,f'⟫`.
  have eval : RCLike.re (inner 𝕜 (f t) f' + inner 𝕜 f' (f t))
      = 2 * RCLike.re (inner 𝕜 (f t) f') := by
    rw [map_add, inner_re_symm (𝕜 := 𝕜) f' (f t)]; ring
  rw [efun, eval] at hre
  exact hre

/-- **Hilbert energy identity, one-sided (`HasDerivWithinAt` form, `L4`).**

The `HasDerivWithinAt` analogue of `normSq_hasDerivAt`: differentiability *within* a set
`s` at `t` suffices, and the derivative value is the same `2 · re ⟪f t, f'⟫`.

The two-sided form is the special case `s = univ`, but the within-form is the one a
*maximal* ODE solution supports: on `[0, Tmax)` the solution has only a right derivative at
each interior time, so an energy argument there must run at `s = Set.Ici t`. Nothing about
the proof changes -- `HasDerivWithinAt.inner` and
`HasFDerivWithinAt.comp_hasDerivWithinAt` replace their two-sided counterparts and the
algebra is identical -- which is exactly what the consuming register entry predicted. -/
theorem normSq_hasDerivWithinAt {f : ℝ → H} {f' : H} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ => ‖f τ‖ ^ 2) (2 * RCLike.re (inner 𝕜 (f t) f')) s t := by
  -- Differentiate `τ ↦ ⟪f τ, f τ⟫` by the bilinear chain rule for the inner product.
  have hinner : HasDerivWithinAt (fun τ => inner 𝕜 (f τ) (f τ))
      (inner 𝕜 (f t) f' + inner 𝕜 f' (f t)) s t := hf.inner 𝕜 hf
  -- Post-compose with the continuous `ℝ`-linear map `re = reCLM`.
  have hre := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt
    t hinner (Set.mapsTo_univ _ _)
  simp only [Function.comp_def, RCLike.reCLM_apply] at hre
  -- Rewrite the curve `τ ↦ re ⟪f τ, f τ⟫` as `τ ↦ ‖f τ‖²`.
  have efun : (fun τ => RCLike.re (inner 𝕜 (f τ) (f τ))) = fun τ => ‖f τ‖ ^ 2 :=
    funext fun τ => inner_self_eq_norm_sq (𝕜 := 𝕜) (f τ)
  -- Collapse the symmetric real part: `re ⟪f', f t⟫ = re ⟪f t, f'⟫`.
  have eval : RCLike.re (inner 𝕜 (f t) f' + inner 𝕜 f' (f t))
      = 2 * RCLike.re (inner 𝕜 (f t) f') := by
    rw [map_add, inner_re_symm (𝕜 := 𝕜) f' (f t)]; ring
  rw [efun, eval] at hre
  exact hre

/-- **Hilbert energy identity (`deriv` form, `L4`).**
The literal `½`-identity `(½) d/dt ‖f t‖² = re ⟪f t, ∂ₜ f t⟫` for a curve
differentiable at `t`. -/
theorem normSq_deriv {f : ℝ → H} {f' : H} {t : ℝ} (hf : HasDerivAt f f' t) :
    (1 / 2 : ℝ) * deriv (fun s => ‖f s‖ ^ 2) t = RCLike.re (inner 𝕜 (f t) f') := by
  rw [(normSq_hasDerivAt (𝕜 := 𝕜) hf).deriv]; ring

include 𝕜 in
/-- The squared norm `t ↦ ‖f t‖²` of a `Cⁿ` curve into a real/complex
inner-product space is `Cⁿ`; in particular (`n = 1`) a `C¹` curve gives a `C¹`
energy, matching the `L4` regularity claim. -/
theorem normSq_contDiff {n : WithTop ℕ∞} {f : ℝ → H} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun s => ‖f s‖ ^ 2) := by
  have h : ContDiff ℝ n (fun s => RCLike.re (inner 𝕜 (f s) (f s))) := by
    have := (RCLike.reCLM (K := 𝕜)).contDiff.comp (hf.inner 𝕜 hf)
    simpa only [Function.comp_def, RCLike.reCLM_apply] using this
  have efun : (fun s => RCLike.re (inner 𝕜 (f s) (f s))) = fun s => ‖f s‖ ^ 2 :=
    funext fun s => inner_self_eq_norm_sq (𝕜 := 𝕜) (f s)
  rwa [efun] at h

end AbstractODE
