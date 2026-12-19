import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Weight

/-!
# `sec:P09-identity` — the two ingredients of the energy identity that are P09's

Assumption (E) (`ass:P09-E`) is *hypothesized* in `EnergyBootstrap/Master.lean`, for the reasons
`rem:P09-E-status` gives: the time-dependent-multiplier energy identity is a product rule in which
**both** factors move, and the abstract-Hilbert-space statement that joins them is P00B's to make
(register entry `MATH-P00B-tdmult`, `rem:P09-owed`). Two of its ingredients are nevertheless
P09-local — they are about the *multiplier*, not about the solution — and are proved here, so that
what remains to be asked of P00B is exactly one statement and not a family.

## Main results

* `hasDerivAt_sobolevGevreyWeight_sq` — `lem:P09-Bsq-deriv`: `∂_t(𝖡(t,W)²) = 2λ̇(t)⟨W⟩^s𝖡(t,W)²`.
* `integrated_of_differential` — `lem:P09-AC`: the differential ⇒ integrated implication.

## `rem:P09-where-D`: the constant is exactly `2`, which is why "absorb half" is right

`⟨W⟩^s𝖡(t,W)²` is the symbol of `|⟨∇⟩^{s/2}𝖡(t,∇)·|²`, so `lem:P09-Bsq-deriv` integrated against
`|widehat{v^α f_ε}|²` produces `2λ̇‖⟨∇⟩^{s/2}𝖡v^αf_ε‖²`, i.e. the contribution `−2(−λ̇)𝖣`. The
constant is **exactly `2`**: hence the left-hand side of (E) carries `2`, absorbing half of it
against P08's second term leaves `1`, and `c = 1` is the constant in `eq:P09-diff-verbatim` that
the packet proves. The first-pass "absorb half of the dissipation" is correct.

## `lem:P09-AC` has no consumer inside P09

`rem:P09-diff-not-used`: a formalization may take either (E) or (`eq:P09-diffineq` + absolute
continuity) as the interface, and the two are related by this lemma and by nothing else. (E) is
the recommended interface and is what `EnergyScalars` uses, so `integrated_of_differential` is
built here as the recorded price of the differential formulation rather than as a dependency of
anything above it.

`lem:P09-frozen` (differentiation under the sum–integral at frozen `f`) is **not** built: it has
no consumer inside P09 either, and it is an ingredient of the P00B statement `rem:P09-owed`
displays, so it belongs beside that statement. Register entry `MATH-P09-frozen`.
-/

namespace LandauDamping.EnergyBootstrap

open MeasureTheory CylinderFourier

/-- **`lem:P09-Bsq-deriv` (`eq:P09-Bsq-deriv`) — the frequency-wise derivative of `𝖡²`.**

For a differentiable radius `lamf` and any fixed mixed frequency `(k, η)`,

    ∂_t (W_{σ,lamf t,s}(k,η)²) = 2·λ̇(t)·⟨k,η⟩^s·W_{σ,lamf t,s}(k,η)² .

Instantiate at `σ := P.sigma + 1` for the source's `𝖡`. The proof is the chain rule through
`W² = ⟨k,η⟩^{2σ}·exp(2·lamf t·⟨k,η⟩^s)`, in which `⟨k,η⟩^{2σ}` and `⟨k,η⟩^s` are constants: no
positivity of `⟨k,η⟩` beyond `mixedBracket_pos` is needed, and the statement holds for **all**
real `σ`, `s` and every `t`. -/
theorem hasDerivAt_sobolevGevreyWeight_sq {d n : ℕ} {sig s lam' t : ℝ} {lamf : ℝ → ℝ}
    (hlam : HasDerivAt lamf lam' t) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun u => sobolevGevreyWeight sig (lamf u) s k η ^ 2)
      (2 * lam' * mixedBracket k η ^ s * sobolevGevreyWeight sig (lamf t) s k η ^ 2) t := by
  set A : ℝ := mixedBracket k η ^ sig with hA
  set B : ℝ := mixedBracket k η ^ s with hB
  -- `exp x ^ 2 = exp (2 x)`
  have hexp2 : ∀ x : ℝ, Real.exp x ^ 2 = Real.exp (2 * x) := by
    intro x
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  -- the squared weight, with the two `t`-independent factors pulled out
  have hfun : (fun u => sobolevGevreyWeight sig (lamf u) s k η ^ 2)
      = fun u => A ^ 2 * Real.exp (2 * (B * lamf u)) := by
    funext u
    simp only [sobolevGevreyWeight, ← hA, ← hB, mul_pow, hexp2]
    congr 2
    ring
  -- the chain rule on the exponential
  have hinner : HasDerivAt (fun u => 2 * (B * lamf u)) (2 * (B * lam')) t :=
    (hlam.const_mul B).const_mul 2
  have hd : HasDerivAt (fun u => A ^ 2 * Real.exp (2 * (B * lamf u)))
      (A ^ 2 * (Real.exp (2 * (B * lamf t)) * (2 * (B * lam')))) t :=
    hinner.exp.const_mul (A ^ 2)
  have hW : sobolevGevreyWeight sig (lamf t) s k η ^ 2 = A ^ 2 * Real.exp (2 * (B * lamf t)) :=
    congrFun hfun t
  rw [hfun, hW]
  convert hd using 1
  ring

/-- **`lem:P09-AC` (`eq:P09-diffineq`) — differential ⇒ integrated.**

If `Qf` is continuous on `[0,T]` with a right derivative `Q'` at every interior point, `Q'`, `Dw`
and `g` are integrable on `(0,T]`, `Dw ≥ 0`, and the differential inequality

    Q'(t) + 2·Dw(t) ≤ 2·g(t)

holds at every `t ∈ (0,T)`, then for every `t ∈ [0,T]`

    Qf(t) + 2∫₀^t Dw ≤ Qf(0) + 2∫₀^t g .

The FTC step is `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le` on `[0,t]`; the
inequality is integrated on `(0,t)`, where it holds pointwise, and `(0,t)` and `(0,t]` have the
same integral because `{t}` is Lebesgue-null. Moving the dissipation integral to the left is
legitimate because it is finite — which is exactly what `hDw` supplies.

**Absolute continuity is spelled as the hypothesis bundle Mathlib's FTC consumes** rather than as
`AbsolutelyContinuousOn`, and the source's `(−λ̇)·𝖣` is carried as the single integrand `Dw`. -/
theorem integrated_of_differential {T : ℝ} (_hT : 0 ≤ T) {Qf Q' Dw g : ℝ → ℝ}
    (hcont : ContinuousOn Qf (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivWithinAt Qf (Q' t) (Set.Ioi t) t)
    (hQ' : IntegrableOn Q' (Set.Ioc 0 T) volume)
    (hDw : IntegrableOn Dw (Set.Ioc 0 T) volume)
    (hg : IntegrableOn g (Set.Ioc 0 T) volume)
    (_hDnn : ∀ t, 0 ≤ Dw t)
    (hineq : ∀ t ∈ Set.Ioo 0 T, Q' t + 2 * Dw t ≤ 2 * g t) :
    ∀ t ∈ Set.Icc 0 T,
      Qf t + 2 * (∫ τ in Set.Ioc 0 t, Dw τ) ≤ Qf 0 + 2 * ∫ τ in Set.Ioc 0 t, g τ := by
  intro t ht
  obtain ⟨ht0, htT⟩ := ht
  have hsubIoc : Set.Ioc (0 : ℝ) t ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right htT
  have hsubIoo : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right htT
  have hsubIooIoc : Set.Ioo (0 : ℝ) t ⊆ Set.Ioc 0 T :=
    Set.Ioo_subset_Ioc_self.trans hsubIoc
  -- FTC on `[0,t]`
  have hQ'int : IntervalIntegrable Q' volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr (hQ'.mono_set hsubIoc)
  have hftc : (∫ y in Set.Ioc (0 : ℝ) t, Q' y) = Qf t - Qf 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht0
      (hcont.mono (Set.Icc_subset_Icc le_rfl htT)) (fun x hx => hderiv x (hsubIoo hx)) hQ'int
    rwa [intervalIntegral.integral_of_le ht0] at h
  -- integrate the differential inequality on `(0,t)`, where it holds pointwise
  have iQ' : IntegrableOn Q' (Set.Ioo 0 t) volume := hQ'.mono_set hsubIooIoc
  have iDw : IntegrableOn Dw (Set.Ioo 0 t) volume := hDw.mono_set hsubIooIoc
  have ig : IntegrableOn g (Set.Ioo 0 t) volume := hg.mono_set hsubIooIoc
  have iDw2 : IntegrableOn (fun τ => 2 * Dw τ) (Set.Ioo 0 t) volume := iDw.const_mul 2
  have hmono : (∫ τ in Set.Ioo (0 : ℝ) t, (Q' τ + 2 * Dw τ))
      ≤ ∫ τ in Set.Ioo (0 : ℝ) t, 2 * g τ :=
    setIntegral_mono_on (iQ'.add iDw2) (ig.const_mul 2) measurableSet_Ioo
      fun τ hτ => hineq τ (hsubIoo hτ)
  rw [integral_add iQ' iDw2, integral_const_mul, integral_const_mul] at hmono
  -- `(0,t)` and `(0,t]` carry the same integrals: `{t}` is null
  rw [integral_Ioc_eq_integral_Ioo] at hftc
  rw [integral_Ioc_eq_integral_Ioo (f := Dw), integral_Ioc_eq_integral_Ioo (f := g)]
  linarith

end LandauDamping.EnergyBootstrap
