import LandauDamping.Gevrey.Commutator.Symbol

/-!
# Gevrey commutator -- the FTC bound and the commutator core (`lem:B-comm`, `lemma_002`)

Two declarations, and they are the load-bearing pair of the P03-B packet.

`Symbol` supplied a θ-**uniform** pointwise bound on the segment derivative. This module spends
it twice:

* **B2.1--B2.2** (`abs_symbolBE_sub_le`) -- represent the E-symbol increment as
  `symbolBE X − symbolBE Y = ∫₀¹ (segment derivative) dθ` by the fundamental theorem of calculus,
  then bound the integral by `‖Z‖ ·` the uniform bound. Interval length `1` is what makes the
  integral-to-sup step lossless.
* **B2.5** (`symbolBE_commutator_core`) -- absorb that bound back into the trailing E-symbol
  `symbolBE Y`, turning an additive estimate into the multiplicative form the packet states.

## Why the absorption is an identity, not an estimate

The final step looks like it should lose a constant, and does not. With `P = ⟨Y⟩ > 0` the two rpow
identities `P^{σ+s} = P^{σ+1}/P^{1-s}` and `P^σ = P^{σ+1}/P` give

    (λ/P^{1-s} + 1/P) · P^{σ+1}  =  λ·P^{σ+s} + P^σ

**exactly**. So the polynomial factor of the pointwise bound *is* the absorption coefficient times
`⟨Y⟩^{σ+1}`, and folding it into `symbolBE Y = exp(λ⟨Y⟩ˢ)·⟨Y⟩^{σ+1}` costs nothing. The only
inequality spent in B2.5 is the final `‖Z‖ ≤ ⟨Z⟩`.

## Migration notes -- none needed

As in `Symbol`: everything runs on `EuclideanSpace ℝ (Fin n)` for generic `n`, with no lattice
slot, no velocity-frequency re-typing and no `n = d` welding. The port is verbatim.

## Provenance

Migrated from `PDE/Asymptotics/LandauDamping/GevreyCommutator.lean` lines 408-564 at TestProject
tag `phase4-reference` -- the second of four pieces the 960-line source splits into. Both
declarations carried over under their own names; statements and proofs verbatim.
-/

namespace LandauDamping

open scoped InnerProductSpace

variable {n : ℕ}

/-- **B2.1--B2.2 (`lem:B-comm`, FTC representation + integral→sup bound).** For `X = Y + Z` with
the support hypothesis `⟨Z⟩ ≤ (1/8)·⟨Y⟩`,

`|symbolBE X − symbolBE Y| ≤ ‖Z‖ · C_{s,σ}·exp(λ⟨Y⟩ˢ)·exp(c₀λ⟨Z⟩ˢ)·(λ⟨Y⟩^{σ+s} + ⟨Y⟩^σ)`.

Route: the segment derivative is continuous (hence interval-integrable), so
`intervalIntegral.integral_eq_sub_of_hasDerivAt` represents the increment as an integral over
`[0,1]`; at each `θ` the integrand is bounded by `‖Z‖ ·` the θ-independent `hProfileDeriv_le`,
using `jbr_segment_mem_window` for the window and `abs_jbr_segment_sub_le` for the tangent input;
`intervalIntegral.norm_integral_le_of_norm_le_const` closes it.

Regime: `0 ≤ λ`, `0 < s < 1`, `0 ≤ σ`, and the support hypothesis stated on `⟨Z⟩` — from which
`‖Z‖ ≤ (1/8)⟨Y⟩` follows by `norm_le_jbr`, which is what the window lemma actually wants.
**Interval length `1` is doing real work**: the integral-to-sup bound carries a factor of the
interval length, so on `[0,1]` the pointwise bound passes through unscaled. -/
theorem abs_symbolBE_sub_le (lam s σ : ℝ) (Y Z X : EuclideanSpace ℝ (Fin n))
    (hlam : 0 ≤ lam) (hs : 0 < s) (hs1 : s < 1) (hσ : 0 ≤ σ)
    (hX : X = Y + Z) (hZ : jbr Z ≤ (1 / 8) * jbr Y) :
    |symbolBE lam s σ X - symbolBE lam s σ Y| ≤
      ‖Z‖ * (profileDerivConst s σ * Real.exp (lam * jbr Y ^ s)
        * Real.exp ((s * (8 : ℝ) ^ (s - 1)) * lam * jbr Z ^ s)
        * (lam * jbr Y ^ (σ + s) + jbr Y ^ σ)) := by
  set K : ℝ := profileDerivConst s σ * Real.exp (lam * jbr Y ^ s)
      * Real.exp ((s * (8 : ℝ) ^ (s - 1)) * lam * jbr Z ^ s)
      * (lam * jbr Y ^ (σ + s) + jbr Y ^ σ) with hK
  -- Support: `‖Z‖ ≤ (1/8)·⟨Y⟩` from `‖Z‖ ≤ ⟨Z⟩ ≤ (1/8)·⟨Y⟩`.
  have hZnorm : ‖Z‖ ≤ (1 / 8) * jbr Y := (norm_le_jbr Z).trans hZ
  -- Continuity of the affine path and its Japanese bracket.
  have hpath : Continuous (fun θ : ℝ => Y + θ • Z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hu : Continuous (fun θ : ℝ => jbr (Y + θ • Z)) := by
    simp only [jbr]
    exact (continuous_const.add ((hpath.norm).pow 2)).sqrt
  -- Continuity of the segment-derivative integrand.
  have hcont : Continuous (fun θ : ℝ =>
      hProfileDeriv lam s σ (jbr (Y + θ • Z)) * (⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z))) := by
    have hfac1 : Continuous (fun θ : ℝ => hProfileDeriv lam s σ (jbr (Y + θ • Z))) := by
      simp only [hProfileDeriv]
      have e1 : Continuous (fun θ : ℝ => Real.exp (lam * jbr (Y + θ • Z) ^ s)) :=
        Real.continuous_exp.comp
          (continuous_const.mul (hu.rpow_const (p := s) (fun _ => Or.inr hs.le)))
      have e2 : Continuous (fun θ : ℝ => lam * s * jbr (Y + θ • Z) ^ (σ + s)) :=
        continuous_const.mul (hu.rpow_const (p := σ + s) (fun _ => Or.inr (by linarith)))
      have e3 : Continuous (fun θ : ℝ => (σ + 1) * jbr (Y + θ • Z) ^ σ) :=
        continuous_const.mul (hu.rpow_const (p := σ) (fun _ => Or.inr hσ))
      exact e1.mul (e2.add e3)
    have hfac2 : Continuous (fun θ : ℝ => (⟪Y + θ • Z, Z⟫_ℝ : ℝ) / jbr (Y + θ • Z)) :=
      (hpath.inner continuous_const).div hu (fun _ => (jbr_pos _).ne')
    exact hfac1.mul hfac2
  -- FTC representation of the E-symbol increment on `[0,1]`.
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := fun θ : ℝ => symbolBE lam s σ (Y + θ • Z))
    (fun θ _ => symbolBE_segment_hasDerivAt lam s σ Y Z θ) (hcont.intervalIntegrable 0 1)
  -- Pointwise bound of the integrand by `‖Z‖ · K` on the interval.
  have hbnd : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖hProfileDeriv lam s σ (jbr (Y + θ • Z)) * (⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z))‖
        ≤ ‖Z‖ * K := by
    intro θ hθ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    obtain ⟨hθ0', hθ1⟩ := hθ
    have hθ0 : (0 : ℝ) ≤ θ := le_of_lt hθ0'
    have hwin := jbr_segment_mem_window Y Z hθ0 hθ1 hZnorm
    have hrPnZ : jbr (Y + θ • Z) ≤ jbr Y + ‖Z‖ := by
      have := (abs_le.mp (abs_jbr_segment_sub_le Y Z hθ0 hθ1)).2; linarith
    have hd_nonneg : 0 ≤ hProfileDeriv lam s σ (jbr (Y + θ • Z)) :=
      hProfileDeriv_nonneg lam s σ hlam hs.le hσ (jbr_pos _)
    have hprof_le : hProfileDeriv lam s σ (jbr (Y + θ • Z)) ≤ K := by
      rw [hK]
      exact hProfileDeriv_le (P := jbr Y) (nZ := ‖Z‖) (bZ := jbr Z)
        hlam hs hs1 hσ (one_le_jbr Z) (norm_nonneg Z) (norm_le_jbr Z) hZ
        hwin.1 hwin.2 hrPnZ (jbr_pos _)
    have hderiv_le : |⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z)| ≤ ‖Z‖ :=
      abs_jbr_segment_deriv_le Y Z θ
    calc ‖hProfileDeriv lam s σ (jbr (Y + θ • Z)) * (⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z))‖
        = hProfileDeriv lam s σ (jbr (Y + θ • Z)) * |⟪Y + θ • Z, Z⟫_ℝ / jbr (Y + θ • Z)| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nonneg]
      _ ≤ hProfileDeriv lam s σ (jbr (Y + θ • Z)) * ‖Z‖ :=
          mul_le_mul_of_nonneg_left hderiv_le hd_nonneg
      _ ≤ K * ‖Z‖ := mul_le_mul_of_nonneg_right hprof_le (norm_nonneg Z)
      _ = ‖Z‖ * K := mul_comm _ _
  -- Integral→sup bound (interval length `|1 - 0| = 1`), then FTC substitution.
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
  rw [hftc] at hint
  simp only [one_smul, zero_smul, add_zero] at hint
  rw [Real.norm_eq_abs] at hint
  rw [hX]
  simpa using hint

/-- **B2.5 (`lem:B-comm`, `lemma_002` / MR-B2) -- the Gevrey commutator core estimate.** For
`X = Y + Z` with `⟨Z⟩ ≤ (1/8)·⟨Y⟩`,

`|symbolBE X − symbolBE Y| ≤ C_{s,σ}·⟨Z⟩·(λ/⟨Y⟩^{1-s} + 1/⟨Y⟩)·exp(c₀λ⟨Z⟩ˢ)·symbolBE Y`

with `C_{s,σ} = (9/8)^{σ+1}·max(s,σ+1)` and `c₀ = s·8^{s-1}`. This is the primary E-symbol API,
consumed by the bridge to the repository `symbolB` in slice 4.

Route: `abs_symbolBE_sub_le` gives `‖Z‖ · Kbound`; the rpow identity
`(λ/P^{1-s} + 1/P)·P^{σ+1} = λP^{σ+s} + P^σ` folds `Kbound` into the trailing `symbolBE Y`
**exactly** (see the module note); then `norm_le_jbr` upgrades `‖Z‖` to `⟨Z⟩`, all factors being
nonnegative.

Regime: `0 ≤ λ`, `0 < s < 1`, `0 ≤ σ`, and the support hypothesis. The multiplicative form is what
makes this usable as a commutator estimate: the right-hand side is the symbol itself times a factor
that is **small when `⟨Y⟩` is large**, since `λ/⟨Y⟩^{1-s} + 1/⟨Y⟩ → 0`. That decay in the
high-frequency regime is the point of the whole block. -/
theorem symbolBE_commutator_core (lam s σ : ℝ) (Y Z X : EuclideanSpace ℝ (Fin n))
    (hlam : 0 ≤ lam) (hs : 0 < s) (hs1 : s < 1) (hσ : 0 ≤ σ)
    (hX : X = Y + Z) (hZ : jbr Z ≤ (1 / 8) * jbr Y) :
    |symbolBE lam s σ X - symbolBE lam s σ Y| ≤
      profileDerivConst s σ * jbr Z * (lam / jbr Y ^ (1 - s) + 1 / jbr Y)
        * Real.exp ((s * (8 : ℝ) ^ (s - 1)) * lam * jbr Z ^ s) * symbolBE lam s σ Y := by
  have hP : 0 < jbr Y := jbr_pos Y
  have hbase := abs_symbolBE_sub_le lam s σ Y Z X hlam hs hs1 hσ hX hZ
  -- The rpow absorption identity: `(λ/P^(1−s)+1/P)·P^(σ+1) = λ·P^(σ+s) + P^σ` (P = ⟨Y⟩ > 0).
  have hcore : (lam / jbr Y ^ (1 - s) + 1 / jbr Y) * jbr Y ^ (σ + 1)
      = lam * jbr Y ^ (σ + s) + jbr Y ^ σ := by
    have h1s_ne : jbr Y ^ (1 - s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hP _)
    have hY_ne : jbr Y ≠ 0 := ne_of_gt hP
    -- Express the RHS powers in the `jbr Y ^ (σ+1)` basis (single-occurrence rewrites).
    have hden1 : jbr Y ^ (σ + s) = jbr Y ^ (σ + 1) / jbr Y ^ (1 - s) := by
      rw [eq_div_iff h1s_ne, ← Real.rpow_add hP]; congr 1; ring
    have hden2 : jbr Y ^ σ = jbr Y ^ (σ + 1) / jbr Y := by
      rw [eq_div_iff hY_ne]
      nth_rewrite 2 [← Real.rpow_one (jbr Y)]
      rw [← Real.rpow_add hP]
    rw [hden1, hden2]
    field_simp
  -- Name the θ-independent bound `Kbound`.
  set Kbound : ℝ := profileDerivConst s σ * Real.exp (lam * jbr Y ^ s)
      * Real.exp ((s * (8 : ℝ) ^ (s - 1)) * lam * jbr Z ^ s)
      * (lam * jbr Y ^ (σ + s) + jbr Y ^ σ) with hKdef
  -- `Kbound ≥ 0`.
  have hKnn : 0 ≤ Kbound := by
    rw [hKdef]
    have hmax : (0 : ℝ) ≤ max s (σ + 1) := le_trans (by linarith) (le_max_right s (σ + 1))
    have hC : 0 ≤ profileDerivConst s σ := by
      unfold profileDerivConst
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hmax
    have hpoly : 0 ≤ lam * jbr Y ^ (σ + s) + jbr Y ^ σ :=
      add_nonneg (mul_nonneg hlam (Real.rpow_nonneg hP.le _)) (Real.rpow_nonneg hP.le _)
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le) hpoly
  -- The target RHS equals `⟨Z⟩ · Kbound` after the absorption identity.
  have htarget_eq :
      profileDerivConst s σ * jbr Z * (lam / jbr Y ^ (1 - s) + 1 / jbr Y)
          * Real.exp ((s * (8 : ℝ) ^ (s - 1)) * lam * jbr Z ^ s) * symbolBE lam s σ Y
        = jbr Z * Kbound := by
    rw [hKdef]
    simp only [symbolBE]
    rw [← hcore]
    ring
  refine hbase.trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_le_jbr Z) hKnn).trans ?_
  exact htarget_eq.ge

end LandauDamping
