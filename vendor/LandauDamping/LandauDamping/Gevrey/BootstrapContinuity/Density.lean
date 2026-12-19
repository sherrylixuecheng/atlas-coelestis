import LandauDamping.Gevrey.BootstrapQuantities

/-!
# Continuity and monotonicity of the density bootstrap quantity `Rho_ε`

P14 `cor:P14-Rho-cont` and `lem:P14-integral-cont`, plus the nondecreasing clause of
`def:P14-quantities` on the density side.

`Rho_ε(T) = √((∫⁻_{(0,T]} h)ᵀᵒᴿᵉᵃˡ)` is the square root of an indefinite lower-Lebesgue integral
of the fixed nonnegative time-density

    h(t) = ⟨t⟩^{2b} · ∑_{k ≠ 0} A(t; k, k·t)² ‖ρ̂_ε(t,k)‖² ,

named `rhoIntegrand` here so that the two side hypotheses can be stated about it rather than
about a re-spelled copy of `Rho_eps`'s body (`Rho_eps_eq_sqrt_lintegral_rhoIntegrand` is `rfl`).

## Why this side of P14 is free

The source's proof of `cor:P14-Rho-cont` routes through a Sobolev embedding
`X_* ↪ W^{m,∞}_{z,v}` in order to *derive* measurability of `h`, and through P13's own working
hypothesis in order to derive `∫_0^{T'} h < ∞`. Neither is used here: both are carried as
explicit hypotheses (`hmeas`, `hfin`), and with them in hand the whole of `cor:P14-Rho-cont` is
`MeasureTheory.continuousOn_primitive` — absolute continuity of the Lebesgue integral in its
domain of integration, which is `lem:P14-integral-cont` and already lives in Mathlib.

**No `X_*` bridge is imported by this module, and none may be.** That is the point: the density
half of P14's continuity needs no bridge from the abstract coefficient family to a normed curve,
unlike the energy half (`BootstrapContinuity/Energy.lean`, register entry `D-4`). Keeping the two
halves in separate files is what makes that structural.

## Interval and regime

Everything below is on the forward half-line `Set.Ici 0`, the horizon variable being `T`. The
integration window is the half-open `Set.Ioc 0 T` of `Rho_eps`'s own definition; `MeasureTheory`'s
primitive lemma is stated for exactly that window, so no `Ioc`/`Icc` conversion occurs. `hfin` is
required at every finite nonnegative horizon, which is what P13 supplies.

## Main theorems

* `rhoIntegrand`, `Rho_eps_eq_sqrt_lintegral_rhoIntegrand` -- the named time-density and the
  `rfl` identification with `Rho_eps`.
* `integrableOn_rhoIntegrand_toReal` -- the `ℝ≥0∞`-to-Bochner passage on a finite window.
* `continuousOn_Rho_eps` -- `cor:P14-Rho-cont` / `lem:P14-integral-cont`.
* `monotoneOn_Rho_eps` -- the nondecreasing clause of `def:P14-quantities`, density side.
-/

namespace LandauDamping

open MeasureTheory PeriodicBox
open scoped ENNReal

variable {d : ℕ}

/-! ## The time-density of `Rho_ε` -/

/-- **The `Rho_ε` time-density** `h(t) = ⟨t⟩^{2b} · ∑_{k ≠ 0} A(t;k,k·t)² ‖ρ̂_ε(t,k)‖²`, as an
`ℝ≥0∞`-valued function of `t`.

This is literally the integrand of `Rho_eps`; naming it changes nothing definitionally
(`Rho_eps_eq_sqrt_lintegral_rhoIntegrand` is `rfl`) and lets the measurability and finiteness
hypotheses of `continuousOn_Rho_eps` be stated once.

The `ℓ²_k` sum runs over the **punctured** lattice `{k : LatticeVec d // k ≠ 0}`, as
`Rho_eps` does.

Regime: every `P`, `rhohat`, `t` -- totality comes from the `ℝ≥0∞` codomain, so no summability
or measurability hypothesis appears in the definition. -/
noncomputable def rhoIntegrand (P : LDParameters d) (rhohat : ℝ → LatticeVec d → ℂ)
    (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (jbr t ^ (2 * P.b))
    * ∑' k : {k : LatticeVec d // k ≠ 0},
        ENNReal.ofReal (streamSymbolA P t k.1 ^ 2 * ‖rhohat t k.1‖ ^ 2)

/-- `Rho_ε(T)` is the square root of the `toReal` of the lower integral of `rhoIntegrand` over
the half-open window `Set.Ioc 0 T`, definitionally. -/
theorem Rho_eps_eq_sqrt_lintegral_rhoIntegrand (P : LDParameters d)
    (rhohat : ℝ → LatticeVec d → ℂ) (T : ℝ) :
    Rho_eps P rhohat T
      = Real.sqrt (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P rhohat t).toReal := rfl

/-! ## `lem:P14-integral-cont` and `cor:P14-Rho-cont` -/

/-- **The `ℝ≥0∞`-to-Bochner passage on a finite window.** On `Set.Ioc 0 T` with `0 ≤ T`, the real
function `t ↦ (h t).toReal` is integrable, and its Bochner integral is the `toReal` of the lower
integral of `h`.

Regime: one fixed nonnegative horizon `T`; the finiteness hypothesis is used at that same `T`. -/
theorem integrableOn_rhoIntegrand_toReal (P : LDParameters d)
    (rhohat : ℝ → LatticeVec d → ℂ) (hmeas : Measurable (rhoIntegrand P rhohat))
    {T : ℝ} (hT : 0 ≤ T)
    (hfin : (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P rhohat t) ≠ ⊤) :
    IntegrableOn (fun t => (rhoIntegrand P rhohat t).toReal) (Set.Ioc 0 T) volume := by
  have _ : 0 ≤ T := hT
  exact integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable.restrict hfin

/-- **`Rho_ε` on a finite window is the square root of a Bochner primitive.** For `0 ≤ T`,

    Rho_ε(T) = √(∫_{(0,T]} (h t).toReal dt) .

The `toReal` of the lower integral is the Bochner integral of the `toReal`, by
`MeasureTheory.integral_toReal`, whose a.e.-finiteness side condition is `hfin` at `T`.

Regime: one fixed nonnegative horizon `T`. -/
theorem Rho_eps_eq_sqrt_integral (P : LDParameters d) (rhohat : ℝ → LatticeVec d → ℂ)
    (hmeas : Measurable (rhoIntegrand P rhohat)) {T : ℝ} (hT : 0 ≤ T)
    (hfin : (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P rhohat t) ≠ ⊤) :
    Rho_eps P rhohat T
      = Real.sqrt (∫ t in Set.Ioc 0 T, (rhoIntegrand P rhohat t).toReal) := by
  have _ : 0 ≤ T := hT
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), rhoIntegrand P rhohat t < ⊤ :=
    ae_lt_top hmeas hfin
  rw [Rho_eps_eq_sqrt_lintegral_rhoIntegrand,
    integral_toReal hmeas.aemeasurable.restrict hae]

/-- **`cor:P14-Rho-cont`** (with `lem:P14-integral-cont` supplied by Mathlib's
`MeasureTheory.continuousOn_primitive`): `T ↦ Rho_ε(T)` is continuous on `[0, ∞)`.

`hmeas` is measurability of the `ℝ≥0∞` time-density and `hfin` its lower-integral finiteness at
each finite nonnegative horizon; both are added hypotheses, see the module docstring.

Interval/regime: continuity is asserted on the closed forward half-line `Set.Ici 0` -- one-sided
at `T = 0` -- and is proved at each `T₀` by working on the compact window `[0, T₀ + 1]`, which is
a neighbourhood of `T₀` inside `Set.Ici 0`. No continuity, and no integrability beyond
`L¹(0,T₀+1)`, of the time-density itself is used. -/
theorem continuousOn_Rho_eps (P : LDParameters d) (rhohat : ℝ → LatticeVec d → ℂ)
    (hmeas : Measurable (rhoIntegrand P rhohat))
    (hfin : ∀ T : ℝ, 0 ≤ T → (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P rhohat t) ≠ ⊤) :
    ContinuousOn (Rho_eps P rhohat) (Set.Ici 0) := by
  intro T₀ hT₀
  have hT₀0 : (0 : ℝ) ≤ T₀ := hT₀
  set b : ℝ := T₀ + 1 with hbdef
  have hT₀b : T₀ < b := by simp [hbdef]
  have hb0 : (0 : ℝ) ≤ b := le_trans hT₀0 hT₀b.le
  -- The compact window `[0, b]` is a neighbourhood of `T₀` inside `[0, ∞)`.
  have hwin : Set.Icc (0 : ℝ) b ∈ nhdsWithin T₀ (Set.Ici (0 : ℝ)) := by
    have hIic : Set.Iic b ∈ nhds T₀ := Iic_mem_nhds hT₀b
    have : Set.Ici (0 : ℝ) ∩ Set.Iic b ∈ nhdsWithin T₀ (Set.Ici (0 : ℝ)) :=
      Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hIic)
    rwa [Set.Ici_inter_Iic] at this
  -- The `toReal` density is integrable on the window.
  have hint : IntegrableOn (fun t => (rhoIntegrand P rhohat t).toReal)
      (Set.Icc 0 b) volume := by
    have hIcc : (volume.restrict (Set.Icc (0 : ℝ) b))
        = volume.restrict (Set.Ioc (0 : ℝ) b) := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    rw [IntegrableOn, hIcc]
    exact integrableOn_rhoIntegrand_toReal P rhohat hmeas hb0 (hfin b hb0)
  -- Mathlib's primitive lemma, on exactly the half-open window `Rho_eps` integrates over.
  have hprim : ContinuousOn
      (fun T => ∫ t in Set.Ioc (0 : ℝ) T, (rhoIntegrand P rhohat t).toReal)
      (Set.Icc 0 b) := intervalIntegral.continuousOn_primitive hint
  have hsqrt : ContinuousOn
      (fun T => Real.sqrt (∫ t in Set.Ioc (0 : ℝ) T, (rhoIntegrand P rhohat t).toReal))
      (Set.Icc 0 b) := Real.continuous_sqrt.comp_continuousOn hprim
  have hEq : ∀ T ∈ Set.Icc (0 : ℝ) b,
      Rho_eps P rhohat T
        = Real.sqrt (∫ t in Set.Ioc (0 : ℝ) T, (rhoIntegrand P rhohat t).toReal) :=
    fun T hT => Rho_eps_eq_sqrt_integral P rhohat hmeas hT.1 (hfin T hT.1)
  have hmemwin : T₀ ∈ Set.Icc (0 : ℝ) b := ⟨hT₀0, hT₀b.le⟩
  have hwithin : ContinuousWithinAt (Rho_eps P rhohat) (Set.Icc 0 b) T₀ :=
    ((hsqrt T₀ hmemwin).congr hEq (hEq T₀ hmemwin))
  exact hwithin.mono_of_mem_nhdsWithin hwin

/-! ## The nondecreasing clause of `def:P14-quantities`, density side -/

/-- **`def:P14-quantities`, the nondecreasing clause for `Rho_ε`**: `T ↦ Rho_ε(T)` is monotone on
`[0, ∞)`.

The windows nest (`Set.Ioc 0 S ⊆ Set.Ioc 0 T` for `S ≤ T`), so the lower integrals are ordered;
`hfin` is needed at the **larger** horizon because `ENNReal.toReal` is not monotone across `⊤`.

Interval/regime: the forward half-line `Set.Ici 0`; `hfin` is used only at the larger of the two
horizons compared. -/
theorem monotoneOn_Rho_eps (P : LDParameters d) (rhohat : ℝ → LatticeVec d → ℂ)
    (hfin : ∀ T : ℝ, 0 ≤ T → (∫⁻ t in Set.Ioc 0 T, rhoIntegrand P rhohat t) ≠ ⊤) :
    MonotoneOn (Rho_eps P rhohat) (Set.Ici 0) := by
  intro S _hS T hT hST
  have hT0 : (0 : ℝ) ≤ T := hT
  rw [Rho_eps_eq_sqrt_lintegral_rhoIntegrand, Rho_eps_eq_sqrt_lintegral_rhoIntegrand]
  refine Real.sqrt_le_sqrt (ENNReal.toReal_mono (hfin T hT0) ?_)
  exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hST)

end LandauDamping
