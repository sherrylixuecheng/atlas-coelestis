import LandauDamping.Gevrey.EnergyBootstrap.Master

/-!
# `cor:P09-improve`, `cor:P09-diss`, and why the single-`K` statement is not obtainable

The two bootstrap corollaries of `thm:P09-master`, and the two negative results that say why they
are stated with **two** bootstrap constants rather than one.

## The two constants, and their order

The quantifier order is *not* symmetric (`rem:P09-quantifiers`):

    fixed data ⇝ C_⋆, C_♯, C_{b,1}, C_{b,2}, N_m ⇝ K_ρ ⇝ K_E by eq:P09-KE ⇝ ε₀ by eq:P09-eps2

`K_ρ` is P13's to choose (fixed by the linear Volterra theory); `K_E` is P09's and may depend on
`K_ρ`; `ε₀` is chosen last. Reversing the middle two arrows is exactly the defect
`prop:P09-singleK` records. Here the order is carried by the hypotheses being separate free reals
`Krho`, `KE` with `hKEchoice` relating them in the one admissible direction.

## The single-`K` improvement is NOT stated, in any form

`prop:P09-improve-verbatim` — *"for `K` large enough and `ε₀` small enough,
`Ener_ε(T) ≤ 2Kε₀`"* — is **false as a derivation from P07 and P08**, and this module states its
operative refutation (`singleK_iff`, `singleK_unobtainable`) instead of the proposition. The
reason is a homogeneity count, not a lossy step: the background forcing is *linear* in `f_ε` and
of size `ρ_ε(T)`, so it enters the energy additively, and single-`K` closure would need
`16N_mC_⋆C_{b,1} ≤ 2 − 2√(N_m)/K` — a constraint between constants fixed **before** `K` and `ε₀`,
which enlarging `K` and shrinking `ε₀` cannot produce.

The precedent for declining to state a false verbatim proposition is
`nonlinear_commutator_estimate_absorbed` (P08), which declines `prop:P08-verbatim` the same way.
Register entry `DEC-P09-twoK` carries the consequent change to P01's admissibility.

## Where `I₁` and `I₂` come from

`hI1`/`hI2` are `lem:P09-timeweight` at `q = 1` and `q = 2`, i.e.
`AnalysisBase.OneDimIntegralEstimates.integral_sqrt_one_add_sq_rpow_mul_le` after `jbr_real`
rewrites `jbr τ` to `Real.sqrt (1 + τ²)`; `Rho` is `Rho_ε(T)`. They are separate hypotheses here
because the two constants `C_{b,1} ≠ C_{b,2}` enter in **different places** — `C_{b,1}` fixes
`K_E` and `C_{b,2}` fixes `ε₀` — so merging them into one `C_b` loses information
(`rem:P09-Cb`, correction C3).
-/

namespace LandauDamping.EnergyBootstrap

open MeasureTheory

variable {T Nm Cstar Csharp Cb1 Cb2 Krho KE eps0 Rho : ℝ} {E Q D R G dotlam : ℝ → ℝ}

/-- **`eq:P09-Ibounds`.** The two weighted density integrals, bounded through
`lem:P09-timeweight` and the density half of the bootstrap hypothesis `eq:P09-boot`. -/
theorem I_bound_of_boot {I Cb : ℝ} (hCb : 0 ≤ Cb) (hI : I ≤ Cb * Rho)
    (hboot : Rho ≤ 4 * Krho * eps0) : I ≤ 4 * Cb * Krho * eps0 := by
  have h : Cb * Rho ≤ Cb * (4 * Krho * eps0) := mul_le_mul_of_nonneg_left hboot hCb
  linarith

/-- **`cor:P09-improve` (`eq:P09-improved`) — the energy improvement, with two constants.**

Under `thm:P09-master`'s hypotheses, `𝖤(0) ≤ ε₀`, the density half of the bootstrap
`ρ_ε(T) ≤ 4K_ρε₀`, the choice `eq:P09-KE` of `K_E` and the smallness `eq:P09-eps2` of `ε₀`,

    Ener_ε(T) ≤ (2√(N_m) + 16N_mC_⋆C_{b,1}K_ρ)ε₀ ≤ 2K_Eε₀ .

The energy half of the source's bootstrap hypothesis, `Ener_ε(T) ≤ 4K_Eε₀`, does **not** appear:
in Lean its only role here — finiteness of `𝓜`, `rem:P09-closure`(i) — is carried by the field
`bddE` of `EnergyScalars`. It re-appears where the source's audit (A5) says it is genuinely
used, as the hypothesis `hEner` of `dissipation_bound` below and as the ceiling `𝒦` of
`absorption_of_bootstrap`. -/
theorem energy_improvement (hS : EnergyScalars T Nm Cstar Csharp E Q D R G dotlam)
    (hE0 : E 0 ≤ eps0) (heps0 : 0 < eps0) (hKrho : 1 ≤ Krho) (_hKE : 1 ≤ KE)
    (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2) (_hRho : 0 ≤ Rho)
    (hI1 : (∫ τ in Set.Ioc 0 T, jbr τ * R τ) ≤ Cb1 * Rho)
    (hI2 : (∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * R τ) ≤ Cb2 * Rho)
    (hboot : Rho ≤ 4 * Krho * eps0)
    (hKEchoice : Real.sqrt Nm + 8 * Nm * Cstar * Cb1 * Krho ≤ KE)
    (heps2 : eps0 ≤ 1 / (16 * Nm * Csharp * Cb2 * Krho)) :
    sSup (E '' Set.Icc 0 T) ≤ (2 * Real.sqrt Nm + 16 * Nm * Cstar * Cb1 * Krho) * eps0
      ∧ sSup (E '' Set.Icc 0 T) ≤ 2 * KE * eps0 := by
  have hNm0 : (0 : ℝ) ≤ Nm := le_trans zero_le_one hS.hNm
  have hKrho0 : (0 : ℝ) ≤ Krho := le_trans zero_le_one hKrho
  -- `eq:P09-Ibounds`
  have hI1' : (∫ τ in Set.Ioc 0 T, jbr τ * R τ) ≤ 4 * Cb1 * Krho * eps0 :=
    I_bound_of_boot hCb1 hI1 hboot
  have hI2' : (∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * R τ) ≤ 4 * Cb2 * Krho * eps0 :=
    I_bound_of_boot hCb2 hI2 hboot
  -- `eq:P09-small2` from `eq:P09-eps2`
  have hden : (0 : ℝ) ≤ 16 * Nm * Csharp * Cb2 * Krho :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNm0) hS.hCsharp) hCb2) hKrho0
  have hprod : (16 * Nm * Csharp * Cb2 * Krho) * eps0 ≤ 1 := by
    rcases eq_or_lt_of_le hden with hz | hpos
    · rw [← hz]; norm_num
    · calc (16 * Nm * Csharp * Cb2 * Krho) * eps0
          ≤ (16 * Nm * Csharp * Cb2 * Krho) * (1 / (16 * Nm * Csharp * Cb2 * Krho)) :=
            mul_le_mul_of_nonneg_left heps2 hden
        _ = 1 := by rw [mul_one_div, div_self (ne_of_gt hpos)]
  have hCsCb : (0 : ℝ) ≤ 4 * Nm * Csharp :=
    mul_nonneg (mul_nonneg (by norm_num) hNm0) hS.hCsharp
  have hsmall : 4 * Nm * Csharp * (∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * R τ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hI2' hCsCb
    linarith
  -- `eq:P09-master`
  have hmaster := hS.sup_le hsmall
  have hsNm : (0 : ℝ) ≤ Real.sqrt Nm := Real.sqrt_nonneg Nm
  have hterm1 : 2 * Real.sqrt Nm * E 0 ≤ 2 * Real.sqrt Nm * eps0 :=
    mul_le_mul_of_nonneg_left hE0 (by linarith)
  have hCstar4 : (0 : ℝ) ≤ 4 * Nm * Cstar :=
    mul_nonneg (mul_nonneg (by norm_num) hNm0) hS.hCstar
  have hterm2 : 4 * Nm * Cstar * (∫ τ in Set.Ioc 0 T, jbr τ * R τ)
      ≤ 16 * Nm * Cstar * Cb1 * Krho * eps0 := by
    have := mul_le_mul_of_nonneg_left hI1' hCstar4
    linarith
  have hfirst : sSup (E '' Set.Icc 0 T)
      ≤ (2 * Real.sqrt Nm + 16 * Nm * Cstar * Cb1 * Krho) * eps0 := by nlinarith [hmaster]
  refine ⟨hfirst, hfirst.trans ?_⟩
  -- the second inequality of `eq:P09-improved`, from `eq:P09-KE`
  have h2KE : 2 * Real.sqrt Nm + 16 * Nm * Cstar * Cb1 * Krho ≤ 2 * KE := by linarith
  exact mul_le_mul_of_nonneg_right h2KE heps0.le

/-- **`cor:P09-diss` (`eq:P09-dissbound`) — the dissipation bound.**

    Diss_ε(T)² = ∫₀^T(−λ̇)𝖣 ≤ (1 + 32C_⋆C_{b,1}K_ρK_E + 128C_♯C_{b,2}K_ρK_E²ε₀)ε₀² .

This is where the **energy** half of the bootstrap hypothesis, `Ener_ε(T) ≤ 4K_Eε₀`, is genuinely
used (`hEner`); `energy_improvement` above does not need it. The identification of the left side
with `Diss_ε(T)²` is `eq:P09-P01quantities` and belongs to the instantiation slice (register entry
`MATH-P09-carrier-seam`), so the bound is stated at the integral itself. -/
theorem dissipation_bound (hS : EnergyScalars T Nm Cstar Csharp E Q D R G dotlam)
    (hE0 : E 0 ≤ eps0) (heps0 : 0 < eps0) (hKrho : 1 ≤ Krho) (hKE : 1 ≤ KE)
    (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2) (_hRho : 0 ≤ Rho)
    (hI1 : (∫ τ in Set.Ioc 0 T, jbr τ * R τ) ≤ Cb1 * Rho)
    (hI2 : (∫ τ in Set.Ioc 0 T, jbr τ ^ (2 : ℝ) * R τ) ≤ Cb2 * Rho)
    (hboot : Rho ≤ 4 * Krho * eps0)
    (hEner : sSup (E '' Set.Icc 0 T) ≤ 4 * KE * eps0) :
    (∫ τ in Set.Ioc 0 T, dotlam τ * D τ)
      ≤ (1 + 32 * Cstar * Cb1 * Krho * KE + 128 * Csharp * Cb2 * Krho * KE ^ 2 * eps0)
          * eps0 ^ 2 := by
  set M : ℝ := sSup (E '' Set.Icc 0 T) with hM
  set I₁ : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, jbr τ * R τ with hI₁def
  set I₂ : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, jbr τ ^ (2 : ℝ) * R τ with hI₂def
  have h0T : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_refl 0, hS.hT⟩
  have hKrho0 : (0 : ℝ) ≤ Krho := le_trans zero_le_one hKrho
  have hKE0 : (0 : ℝ) ≤ KE := le_trans zero_le_one hKE
  have hE00 : (0 : ℝ) ≤ E 0 := hS.Enn 0 h0T
  have hMnn : (0 : ℝ) ≤ M := le_trans hE00 (le_csSup hS.bddE ⟨0, h0T, rfl⟩)
  have hmemT : ∀ τ ∈ Set.Ioc (0 : ℝ) T, τ ∈ Set.Icc (0 : ℝ) T := fun τ hτ => ⟨hτ.1.le, hτ.2⟩
  have hI₁nn : (0 : ℝ) ≤ I₁ :=
    setIntegral_nonneg measurableSet_Ioc fun τ hτ =>
      mul_nonneg (jbr_pos τ).le (hS.Rnn τ (hmemT τ hτ))
  have hI₂nn : (0 : ℝ) ≤ I₂ :=
    setIntegral_nonneg measurableSet_Ioc fun τ hτ =>
      mul_nonneg (Real.rpow_nonneg (jbr_pos τ).le _) (hS.Rnn τ (hmemT τ hτ))
  have hI1' : I₁ ≤ 4 * Cb1 * Krho * eps0 := I_bound_of_boot hCb1 hI1 hboot
  have hI2' : I₂ ≤ 4 * Cb2 * Krho * eps0 := I_bound_of_boot hCb2 hI2 hboot
  have hKeps : (0 : ℝ) ≤ 4 * KE * eps0 := by positivity
  -- the three substitutions, one product at a time
  have hE0sq : E 0 ^ 2 ≤ eps0 ^ 2 := pow_le_pow_left₀ hE00 hE0 2
  have hMI1 : M * I₁ ≤ (4 * KE * eps0) * (4 * Cb1 * Krho * eps0) :=
    mul_le_mul hEner hI1' hI₁nn hKeps
  have hMsq : M ^ 2 ≤ (4 * KE * eps0) ^ 2 := pow_le_pow_left₀ hMnn hEner 2
  have hMI2 : M ^ 2 * I₂ ≤ (4 * KE * eps0) ^ 2 * (4 * Cb2 * Krho * eps0) :=
    mul_le_mul hMsq hI2' hI₂nn (by positivity)
  have hstep1 : 2 * Cstar * M * I₁ ≤ 2 * Cstar * ((4 * KE * eps0) * (4 * Cb1 * Krho * eps0)) := by
    have h := mul_le_mul_of_nonneg_left hMI1 (by linarith [hS.hCstar] : (0 : ℝ) ≤ 2 * Cstar)
    linarith [h]
  have hstep2 : 2 * Csharp * M ^ 2 * I₂
      ≤ 2 * Csharp * ((4 * KE * eps0) ^ 2 * (4 * Cb2 * Krho * eps0)) := by
    have h := mul_le_mul_of_nonneg_left hMI2 (by linarith [hS.hCsharp] : (0 : ℝ) ≤ 2 * Csharp)
    linarith [h]
  calc (∫ τ in Set.Ioc (0 : ℝ) T, dotlam τ * D τ)
      ≤ E 0 ^ 2 + 2 * Cstar * M * I₁ + 2 * Csharp * M ^ 2 * I₂ := hS.dissipation_le
    _ ≤ eps0 ^ 2 + 2 * Cstar * ((4 * KE * eps0) * (4 * Cb1 * Krho * eps0))
          + 2 * Csharp * ((4 * KE * eps0) ^ 2 * (4 * Cb2 * Krho * eps0)) := by linarith
    _ = (1 + 32 * Cstar * Cb1 * Krho * KE + 128 * Csharp * Cb2 * Krho * KE ^ 2 * eps0)
          * eps0 ^ 2 := by ring

/-! ## The two negative results, `prop:P09-singleK` -/

/-- **`prop:P09-singleK`(i) (`eq:P09-singleK`).** With `K_ρ = K_E = K`, the improvement
`eq:P09-improved` yields the single-`K` conclusion `Ener_ε(T) ≤ 2Kε₀` **if and only if**

    16N_mC_⋆C_{b,1} ≤ 2 − 2√(N_m)/K .

Divide by `ε₀ > 0`, then by `K > 0`. Both sides are inequalities between the *constants*; no
bootstrap quantity appears. -/
theorem singleK_iff {K : ℝ} (hK : 0 < K) (heps0 : 0 < eps0) :
    ((2 * Real.sqrt Nm + 16 * Nm * Cstar * Cb1 * K) * eps0 ≤ 2 * K * eps0
      ↔ 16 * Nm * Cstar * Cb1 ≤ 2 - 2 * Real.sqrt Nm / K) := by
  have hK' : K ≠ 0 := ne_of_gt hK
  have hrw : 2 - 2 * Real.sqrt Nm / K = (2 * K - 2 * Real.sqrt Nm) / K := by field_simp
  rw [hrw, le_div_iff₀ hK]
  constructor
  · intro h
    have h' := le_of_mul_le_mul_right h heps0
    linarith
  · intro h
    have h' : 2 * Real.sqrt Nm + 16 * Nm * Cstar * Cb1 * K ≤ 2 * K := by linarith
    exact mul_le_mul_of_nonneg_right h' heps0.le

/-- **`prop:P09-singleK`(ii), in its operative contrapositive form.**

Clause (ii)'s prose — *"the left-hand side of `eq:P09-singleK` is independent of `K` and of `ε₀`,
hence no choice of `K` large enough and `ε₀` small enough produces it"* — is a statement about how
the constants are **built**, not a proposition. What is formalized here is exactly its operative
content: if the fixed data already satisfy `2 ≤ 16N_mC_⋆C_{b,1}`, then the single-`K` conclusion
fails for **every** `K > 0` and **every** `ε₀ > 0`.

The mechanism is that the right-hand side `2 − 2√(N_m)/K` is strictly below `2` for every `K`,
because `√(N_m) ≥ 1` (the multi-index set is nonempty). Clause (iii) — that with `K_E` chosen
after `K_ρ` the conclusion does hold — is `energy_improvement`. -/
theorem singleK_unobtainable (hNm : 1 ≤ Nm) (hbig : 2 ≤ 16 * Nm * Cstar * Cb1) :
    ∀ K, 0 < K → ∀ e, 0 < e →
      ¬ ((2 * Real.sqrt Nm + 16 * Nm * Cstar * Cb1 * K) * e ≤ 2 * K * e) := by
  intro K hK e he hcon
  have hiff := (singleK_iff (Nm := Nm) (Cstar := Cstar) (Cb1 := Cb1) hK he).mp hcon
  have hs : (1 : ℝ) ≤ Real.sqrt Nm := by
    rw [Real.one_le_sqrt]
    exact hNm
  have hpos : (0 : ℝ) < 2 * Real.sqrt Nm / K := by
    apply div_pos _ hK
    linarith
  linarith

end LandauDamping.EnergyBootstrap
