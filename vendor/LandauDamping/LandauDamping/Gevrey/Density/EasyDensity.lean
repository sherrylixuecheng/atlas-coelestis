/-
# The Schur density of `thm:P11-easy` (P11 item 23, the `L²(ν)` input)

`SchurTest.lintegral_diagKernel_sq_le` consumes a density on `ν = (volume ↾ [0,∞)) ⊗ count` over
`ℝ × k*`. The one `thm:P11-easy` feeds it is

    G(τ,k) = 1_{(0,T]}(τ)·⟨τ⟩^{ν}·V(τ,k),      ν = σ − 1 − (d+1)/2,

the `ℓ`-sum of `lem:P11-lsum` with the **inverse** of the decay `eq:P11-mu` carries, so that the
Schur kernels are `N₁` and `Ñ₂` themselves rather than `μ_w`. This file computes its `L²(ν)` norm.

The `⟨τ⟩^{ν}` cancels exactly against item 20's `⟨τ⟩^{-ν}`, which is the whole point of that
exponent: what is left is `‖g(τ)Φ^♭(τ)‖_{L²(0,T]}`, and `Φ^♭ ≤ C_sup·Ener_ε` on `[0,T]` (item 19)
freezes the profile factor, leaving `‖g‖_{L²(0,T]} = N_b[ρ](T)` **exactly** — a `tsum`/`lintegral`
interchange, not an estimate.

`hrho` and `hV` are the two measurability hypotheses; both are disclosed on the module page. `hV` is
the one item 22 already carries (`Vsum` is a `tsum` over `k*` of an *uncountable* supremum, so it is
not measurable without an assumption on the profile), and `hrho` is what turns the `dτ`-integral of
`∑'_ℓ ϱ²` into `N_b[ρ]²` rather than merely bounding it from below.
-/
import Mathlib
import LandauDamping.Gevrey.Density.Lsum
import LandauDamping.Gevrey.Density.SchurBridge
import LandauDamping.Base.SchurTestENN
import LandauDamping.Volterra.Resolvent.Functional

open MeasureTheory
open CylinderFourier
open FieldTrace
open Geometry
open PeriodicBox
open scoped ENNReal

namespace LandauDamping.Density

variable {d : ℕ}

/-! ## `ℝ≥0∞` square-root bookkeeping -/

/-- `(x^{1/2})² = x` in `ℝ≥0∞`. -/
theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ ((1 : ℝ) / 2)) ^ 2 = x := by
  rw [← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-! ## The density -/

/-- **The Schur density of `thm:P11-easy`**: `G(τ,k) = 1_{(0,T]}(τ)·⟨τ⟩^{ν}·V(τ,k)`. -/
noncomputable def easyDensity (P : LDParameters d) (a : ℝ → MixedCoeffField d d)
    (rho : ℝ → LatticeVec d → ℂ) (T : ℝ) (p : SchurTest.X d) : ℝ≥0∞ :=
  Set.indicator (Set.Ioc (0 : ℝ) T)
    (fun s : ℝ => ENNReal.ofReal (jbr s ^ nuP P) * Vsum P a rho s p.2.1) p.1

theorem easyDensity_apply (P : LDParameters d) (a : ℝ → MixedCoeffField d d)
    (rho : ℝ → LatticeVec d → ℂ) {T tau : ℝ} (h : tau ∈ Set.Ioc (0 : ℝ) T)
    (k : SchurTest.Lat d) :
    easyDensity P a rho T (tau, k) = ENNReal.ofReal (jbr tau ^ nuP P) * Vsum P a rho tau k.1 :=
  Set.indicator_of_mem h _

theorem measurable_easyDensity (P : LDParameters d) (a : ℝ → MixedCoeffField d d)
    (rho : ℝ → LatticeVec d → ℂ) (T : ℝ)
    (hV : ∀ k : LatticeVec d, Measurable fun tau : ℝ => Vsum P a rho tau k) :
    Measurable (easyDensity P a rho T) := by
  refine measurable_from_prod_countable_left fun k => ?_
  refine Measurable.indicator ?_ measurableSet_Ioc
  exact (ENNReal.measurable_ofReal.comp (measurable_jbr_rpow (nuP P))).mul (hV k.1)

/-! ## `∫⁻_{(0,T]} g² = N_b[ρ]²` -/

/-- `ϱ(τ,ℓ)` is `ENNReal.ofReal` of P10's weighted modulus, so its square integrates to
`N_b[ρ]`'s per-mode functional. -/
theorem varrho_eq_ofReal_wAbs (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (tau : ℝ)
    (l : LatticeVec d) :
    varrho P rho tau l = ENNReal.ofReal (Volterra.Resolvent.wAbs P rho l tau) := rfl

theorem lintegral_varrho_sq (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (T : ℝ)
    (l : LatticeVec d) :
    (∫⁻ tau in Set.Ioc (0 : ℝ) T, varrho P rho tau l ^ 2)
      = Volterra.Resolvent.NbSqMode P T rho l := by
  rw [Volterra.Resolvent.NbSqMode_eq_lintegral_sq]
  refine lintegral_congr fun tau => ?_
  rw [varrho_eq_ofReal_wAbs, ← ENNReal.ofReal_pow (Volterra.Resolvent.wAbs_nonneg P rho l tau)]

/-- **`∫⁻_{(0,T]} g(τ)² dτ = N_b[ρ](T)²`** — an identity, not an estimate. The `tsum`/`lintegral`
interchange is where `hrho` is spent. -/
theorem lintegral_gfun_sq (P : LDParameters d) (rho : ℝ → LatticeVec d → ℂ) (T : ℝ)
    (hrho : ∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l) :
    (∫⁻ tau in Set.Ioc (0 : ℝ) T, gfun P rho tau ^ 2)
      = Volterra.Resolvent.Nb P T rho ^ 2 := by
  have hmeas : ∀ l : {l : LatticeVec d // l ≠ 0},
      AEMeasurable (fun tau : ℝ => varrho P rho tau l.1 ^ 2)
        (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
    intro l
    refine Measurable.aemeasurable ?_
    exact ((ENNReal.measurable_ofReal.comp
      (Volterra.Resolvent.measurable_wAbs P (hrho l.1))).pow_const 2)
  calc (∫⁻ tau in Set.Ioc (0 : ℝ) T, gfun P rho tau ^ 2)
      = ∫⁻ tau in Set.Ioc (0 : ℝ) T,
          ∑' l : {l : LatticeVec d // l ≠ 0}, varrho P rho tau l.1 ^ 2 := by
        refine lintegral_congr fun tau => ?_
        rw [gfun, sq_rpow_half]
    _ = ∑' l : {l : LatticeVec d // l ≠ 0},
          ∫⁻ tau in Set.Ioc (0 : ℝ) T, varrho P rho tau l.1 ^ 2 := lintegral_tsum hmeas
    _ = ∑' l : {l : LatticeVec d // l ≠ 0}, Volterra.Resolvent.NbSqMode P T rho l.1 :=
        tsum_congr fun l => lintegral_varrho_sq P rho T l.1
    _ = Volterra.Resolvent.Nb P T rho ^ 2 := by rw [Volterra.Resolvent.Nb, sq_rpow_half]

/-! ## The `L²(ν)` bound on the density -/

/-- **The `L²(ν)` norm of the Schur density.**

`‖G‖_{L²(ν)} ≤ latticeBracketConst·E·N_b[ρ](T)` whenever `Φ^♭ ≤ E` on `(0,T]` — item 20 pointwise in
`τ`, then the exact cancellation `⟨τ⟩^{ν}·⟨τ⟩^{-ν} = 1`, then `lintegral_gfun_sq`.

`E` is real-valued rather than `ℝ≥0∞`-valued on purpose: item 19 delivers `E = C_sup·Ener_ε`, and a
finite constant is what lets it be pulled out of the `dτ` integral with `lintegral_const_mul'`. -/
theorem rpow_lintegral_easyDensity_le (P : LDParameters d) (a : ℝ → MixedCoeffField d d)
    (rho : ℝ → LatticeVec d → ℂ) (T : ℝ) (E : ℝ)
    (hrho : ∀ l : LatticeVec d, Measurable fun tau : ℝ => rho tau l)
    (hV : ∀ k : LatticeVec d, Measurable fun tau : ℝ => Vsum P a rho tau k)
    (hPhi : ∀ tau ∈ Set.Ioc (0 : ℝ) T, Phiflat P a tau ≤ ENNReal.ofReal E) :
    (∫⁻ p, (easyDensity P a rho T p) ^ 2 ∂(SchurTest.ν d)) ^ ((1 : ℝ) / 2)
      ≤ ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) * ENNReal.ofReal E
          * Volterra.Resolvent.Nb P T rho := by
  set CL : ℝ≥0∞ := ENNReal.ofReal (latticeBracketConst d (((d : ℝ) + 1) / 2)) with hCL
  -- the pointwise `ℓ²(k*)` bound, at each time
  have hpt : ∀ tau : ℝ, (∑' k : SchurTest.Lat d, (easyDensity P a rho T (tau, k)) ^ 2)
      ≤ Set.indicator (Set.Ioc (0 : ℝ) T)
          (fun s : ℝ => CL ^ 2 * ENNReal.ofReal E ^ 2 * gfun P rho s ^ 2) tau := by
    intro tau
    by_cases hmem : tau ∈ Set.Ioc (0 : ℝ) T
    · rw [Set.indicator_of_mem hmem]
      have hexp : ENNReal.ofReal (jbr tau ^ nuP P) * ENNReal.ofReal (jbr tau ^ (-(nuP P))) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (jbr_pos tau).le _),
          ← Real.rpow_add (jbr_pos tau)]
        norm_num
      have hsum : (∑' k : SchurTest.Lat d, (easyDensity P a rho T (tau, k)) ^ 2)
          = ENNReal.ofReal (jbr tau ^ nuP P) ^ 2
              * ∑' k : SchurTest.Lat d, Vsum P a rho tau k.1 ^ 2 := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [easyDensity_apply P a rho hmem k, mul_pow]
      have hsub : (∑' k : SchurTest.Lat d, Vsum P a rho tau k.1 ^ 2)
          ≤ ∑' k : LatticeVec d, Vsum P a rho tau k ^ 2 :=
        tsum_comp_le_tsum_of_injective
          (f := (Subtype.val : SchurTest.Lat d → LatticeVec d)) Subtype.val_injective
          (fun k : LatticeVec d => Vsum P a rho tau k ^ 2)
      have hlsum : (∑' k : LatticeVec d, Vsum P a rho tau k ^ 2)
          ≤ (CL * ENNReal.ofReal (jbr tau ^ (-(nuP P))) * gfun P rho tau * Phiflat P a tau) ^ 2 :=
        le_sq_of_rpow_half_le (eLpNorm_Vsum_le P a rho tau)
      have hPhitau : Phiflat P a tau ≤ ENNReal.ofReal E := hPhi tau hmem
      calc (∑' k : SchurTest.Lat d, (easyDensity P a rho T (tau, k)) ^ 2)
          = ENNReal.ofReal (jbr tau ^ nuP P) ^ 2
              * ∑' k : SchurTest.Lat d, Vsum P a rho tau k.1 ^ 2 := hsum
        _ ≤ ENNReal.ofReal (jbr tau ^ nuP P) ^ 2
              * (CL * ENNReal.ofReal (jbr tau ^ (-(nuP P))) * gfun P rho tau
                  * Phiflat P a tau) ^ 2 := mul_le_mul' le_rfl (le_trans hsub hlsum)
        _ = (ENNReal.ofReal (jbr tau ^ nuP P) * ENNReal.ofReal (jbr tau ^ (-(nuP P)))) ^ 2
              * (CL * gfun P rho tau * Phiflat P a tau) ^ 2 := by ring
        _ = CL ^ 2 * Phiflat P a tau ^ 2 * gfun P rho tau ^ 2 := by rw [hexp]; ring
        _ ≤ CL ^ 2 * ENNReal.ofReal E ^ 2 * gfun P rho tau ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hPhitau 2)) le_rfl
    · rw [Set.indicator_of_notMem hmem]
      have hz : ∀ k : SchurTest.Lat d, (easyDensity P a rho T (tau, k)) ^ 2 = 0 := by
        intro k
        rw [easyDensity, Set.indicator_of_notMem hmem]
        simp
      simp only [hz]
      simp
  -- assemble
  have hnu : (∫⁻ p, (easyDensity P a rho T p) ^ 2 ∂(SchurTest.ν d))
      = ∫⁻ tau in Set.Ici (0 : ℝ), ∑' k : SchurTest.Lat d, (easyDensity P a rho T (tau, k)) ^ 2 :=
    SchurTest.lintegral_nu_eq ((measurable_easyDensity P a rho T hV).pow_const 2)
  have hind : (∫⁻ tau in Set.Ici (0 : ℝ), Set.indicator (Set.Ioc (0 : ℝ) T)
        (fun s : ℝ => CL ^ 2 * ENNReal.ofReal E ^ 2 * gfun P rho s ^ 2) tau)
      = ∫⁻ tau in Set.Ioc (0 : ℝ) T, CL ^ 2 * ENNReal.ofReal E ^ 2 * gfun P rho tau ^ 2 := by
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self)]
  have hconst : CL ^ 2 * ENNReal.ofReal E ^ 2 ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_ <;> exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hsq : (∫⁻ p, (easyDensity P a rho T p) ^ 2 ∂(SchurTest.ν d))
      ≤ (CL * ENNReal.ofReal E * Volterra.Resolvent.Nb P T rho) ^ 2 := by
    calc (∫⁻ p, (easyDensity P a rho T p) ^ 2 ∂(SchurTest.ν d))
        = ∫⁻ tau in Set.Ici (0 : ℝ),
            ∑' k : SchurTest.Lat d, (easyDensity P a rho T (tau, k)) ^ 2 := hnu
      _ ≤ ∫⁻ tau in Set.Ici (0 : ℝ), Set.indicator (Set.Ioc (0 : ℝ) T)
            (fun s : ℝ => CL ^ 2 * ENNReal.ofReal E ^ 2 * gfun P rho s ^ 2) tau :=
          lintegral_mono hpt
      _ = ∫⁻ tau in Set.Ioc (0 : ℝ) T,
            CL ^ 2 * ENNReal.ofReal E ^ 2 * gfun P rho tau ^ 2 := hind
      _ = CL ^ 2 * ENNReal.ofReal E ^ 2 * ∫⁻ tau in Set.Ioc (0 : ℝ) T, gfun P rho tau ^ 2 :=
          lintegral_const_mul' _ _ hconst
      _ = CL ^ 2 * ENNReal.ofReal E ^ 2 * Volterra.Resolvent.Nb P T rho ^ 2 := by
          rw [lintegral_gfun_sq P rho T hrho]
      _ = (CL * ENNReal.ofReal E * Volterra.Resolvent.Nb P T rho) ^ 2 := by ring
  exact rpow_half_le_of_le_sq hsq

end LandauDamping.Density
