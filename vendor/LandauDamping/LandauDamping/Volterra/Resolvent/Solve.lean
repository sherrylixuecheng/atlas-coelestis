import LandauDamping.Volterra.Resolvent.CausalAlgebra

/-!
# The resolvent solve: the whole content of `prop:P10-volterra` (P10 Layer A)

`lem:P10-resolvent-solve`. Given, on a bounded interval `(0,T)` and for four `L¹` functions,

* the **resolvent identity** `R = K + R∗K`  (`eq:P10-A-ident`), and
* a **Volterra equation** `u = H + K∗u`     (`eq:P10-A-volt`),

the solution is given by the resolvent: `u = H + R∗H` a.e. on `(0,T)` (`eq:P10-A-solve`).

## What is *not* used, and why that is the point (`rem:P10-notused`)

The proof uses bilinearity of `∗`, associativity, commutativity, and a.e. finiteness. It uses
**no** uniqueness theorem for the Volterra equation, **no** Grönwall inequality, **no** Laplace
transform, **no** complex analysis, **no** continuity of any of the four functions, **no** decay
hypothesis on `R`, and **no** positivity. The textbook route — "`H + R∗H` solves the same equation,
and solutions are unique" — would need a uniqueness theorem (a Grönwall argument against
`‖K‖_{L^∞}`); this route needs none.

That is exactly why the packet does **not** route through the landed
`Volterra.volterraSolution_unique` / `Volterra.eq_rhoNeumann_of_solves`: those need
`Volterra.ModelKernelBound`, the smallness `Volterra.eps0 < 1`, and per-mode profile finiteness,
i.e. **three hypotheses this lemma does not have**. Worse, they cannot be instantiated at a
resolvent at all: `ModelKernelBound K C* a* δ` reads `‖K t k‖ ≤ C*·δ·t·exp(−a*|k|²t²)`, whose right
side vanishes at `t = 0`, so it forces `K 0 k = 0`, while `ass:P10-resolvent`(i) permits — and the
witness `eq:P10-witness` requires — `R(0,k) = |k|^{-1} ≠ 0`. Bridging to uniqueness would therefore
*add* three hypotheses to a lemma that has none, and would then not close.

## Where the `L¹` hypotheses earn their place

At the cancellation step. In `[0,∞]` the step is invalid (`it:ennreal`), which is why the source
insists on stating `L¹` hypotheses rather than working with a nonnegative functional here. In Lean
the cancellation itself is free — `causalConv … t : ℂ` is always a complex number — but the *inputs*
to it are not: the three places integrability is genuinely consumed are the two additivity splits
(`integral_add`, `integral_sub`: a Bochner integral is additive only over integrable summands, and
otherwise silently returns a junk `0`) and Mathlib's associativity side conditions inside
`causalConv_assoc`.

## The one trick

Both a.e. substitutions replace a function in the **data** slot of `∫_{(0,t]} a(t−τ)·c(τ) dτ`,
never in the kernel slot. That matters: an a.e. hypothesis about `f` on `(0,T)` transfers directly
to `c(τ)` for `τ ∈ (0,t] ⊆ (0,T)`, whereas the kernel slot is evaluated at the *reflected* point
`t − τ` and would need the reflection to be measure-preserving. `causalConv_comm` — which holds
pointwise with no integrability — moves the resolvent identity into the data slot, so the reflection
never has to be argued about.
-/

open MeasureTheory

namespace Volterra.Resolvent

/-- For `t ∈ (0,T)` the causal integration domain sits inside the interval: `(0,t] ⊆ (0,T)`. This
is what lets an a.e. hypothesis on `(0,T)` be substituted under `∫_{(0,t]}`. -/
theorem Ioc_subset_Ioo_of_mem {T t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    Set.Ioc (0 : ℝ) t ⊆ Set.Ioo 0 T :=
  fun _ hτ => Set.mem_Ioo.mpr ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩

/-- **`lem:P10-resolvent-solve` / `eq:P10-A-solve`.** Let `Kern, Res, H, u ∈ L¹((0,T))` satisfy,
a.e. on `(0,T)`, the resolvent identity `Res = Kern + Res∗Kern` and the Volterra equation
`u = H + Kern∗u`. Then `u = H + Res∗H` a.e. on `(0,T)`.

Three steps, exactly the source's:

1. convolve the Volterra equation by `Res` in the data slot —
   `Res∗u = Res∗H + Res∗(Kern∗u)`;
2. associativity (`causalConv_assoc`) and the resolvent identity in the form
   `Res∗Kern = Res − Kern`, reached through `causalConv_comm` — give
   `Res∗(Kern∗u) = (Res∗Kern)∗u = Res∗u − Kern∗u`;
3. cancel `Res∗u` to get `eq:P10-A-key`, `Kern∗u = Res∗H`, and substitute into the Volterra
   equation.

Regime: any real `T` (for `T ≤ 0` the interval is empty and the statement is vacuous, which is why
`_hT` is unused and retained only to document the source's `T ∈ (0,∞)`); no hypothesis on the
kernel beyond `L¹((0,T))`. -/
theorem resolvent_solve {T : ℝ} (_hT : 0 < T) {Kern Res H u : ℝ → ℂ}
    (hK : IntegrableOn Kern (Set.Ioo 0 T)) (hR : IntegrableOn Res (Set.Ioo 0 T))
    (hH : IntegrableOn H (Set.Ioo 0 T)) (hu : IntegrableOn u (Set.Ioo 0 T))
    (hident : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      Res t = Kern t + causalConv Res Kern t)
    (hvolt : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      u t = H t + causalConv Kern u t) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)), u t = H t + causalConv Res H t := by
  have hvolt' := (ae_restrict_iff' measurableSet_Ioo).mp hvolt
  have hident' := (ae_restrict_iff' measurableSet_Ioo).mp hident
  have hKU : IntegrableOn (causalConv Kern u) (Set.Ioo 0 T) := causalConv_integrableOn hK hu
  have hassoc := causalConv_assoc hR hK hu
  have hs1 := ae_integrableOn_causalConv_slice hR hH
  have hs2 := ae_integrableOn_causalConv_slice hR hKU
  have hs3 := ae_integrableOn_causalConv_slice hu hR
  have hs4 := ae_integrableOn_causalConv_slice hu hK
  filter_upwards [hvolt, hassoc, hs1, hs2, hs3, hs4, ae_restrict_mem measurableSet_Ioo]
    with t hvt hat h1 h2 h3 h4 htmem
  have hsub : Set.Ioc (0 : ℝ) t ⊆ Set.Ioo 0 T := Ioc_subset_Ioo_of_mem htmem
  -- Step 1: convolve `eq:P10-A-volt` by `Res`, splitting the data slot
  have ha : causalConv Res u t
      = causalConv Res H t + causalConv Res (causalConv Kern u) t := by
    rw [causalConv_def Res u t, causalConv_def Res H t,
      causalConv_def Res (causalConv Kern u) t, ← integral_add h1 h2]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hvolt'] with τ hτ hτmem
    rw [hτ (hsub hτmem), mul_add]
  -- Step 2b: the resolvent identity, moved into the data slot by commutativity
  have hc : causalConv (causalConv Res Kern) u t
      = causalConv Res u t - causalConv Kern u t := by
    rw [causalConv_comm (causalConv Res Kern) u t, causalConv_comm Res u t,
      causalConv_comm Kern u t, causalConv_def u (causalConv Res Kern) t,
      causalConv_def u Res t, causalConv_def u Kern t, ← integral_sub h3 h4]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hident'] with τ hτ hτmem
    have hid := hτ (hsub hτmem)
    linear_combination (-(u (t - τ))) * hid
  -- Step 2a: associativity, then Step 3: cancel `Res ∗ u` (`eq:P10-A-key`)
  rw [hat] at hc
  rw [hc] at ha
  have hkey : causalConv Kern u t = causalConv Res H t := by linear_combination ha
  rw [hvt, hkey]

end Volterra.Resolvent
