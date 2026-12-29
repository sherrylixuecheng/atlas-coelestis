import CoelestisStatements.Thermodynamics.CoolingRealLineMeasureWeight
/-!
# TH-35 · Mixture identity for every `L²` weight state (finite and measure displacements)

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4,
Supplementary Result 1, Suppl. eqs. (68), (71)–(73): the reduced map of the weight protocol is
`∫ dk p(k) u_k ρ u_k†` with `p(k)` the momentum distribution of the weight state.

**Setting.** As in rounds 14–15: weight `L²(ℝ)` (`MoWeightL2`), translations `T_d`
(`moShiftL2`), protocols `U = Σ_{d ∈ D} V_d ⊗ T_d` (`moRealOutput`, finite `D ⊂ ℝ`) and
`U = ∫ A_t ⊗ T_t dν(t)` (`moMeasOutput`, `ν` s-finite, entries of `A` `ν`-integrable), the weight
in a pure state `ψ`. Rounds 14–15 proved the mixture identities TH-35.21 and TH-35.24 only for
Schwartz `φ`, with density `|φ̂|²`. Here the density is `|(𝓕ψ)(ξ)|²` (`moL2Density`) with
Mathlib's `L²` Fourier transform (`MeasureTheory.Lp.fourierTransformₗᵢ`, the Plancherel
extension), and `ψ` ranges over all of `L²(ℝ)`. No normalisation of `ψ` is assumed.

**Proof sketch.** `moChiMul c` is multiplication by `e^{2πicξ}` on `L²(ℝ)` (a `1`-Lipschitz map,
built from `MemLp.smul` with exponents `(∞, 2, 2)`). `mo_l2_fourier_shift`:
`𝓕(T_d ψ) = e^{−2πidξ} 𝓕ψ` for every `ψ`: true for Schwartz `ψ` (round 14's `mo_fourier_shift`),
both sides continuous in `ψ`, Schwartz functions dense (`DenseRange.induction_on`).
`mo_l2_coeff_fourier`: Plancherel (`Lp.inner_fourier_eq`) and the pointwise `L²` inner product give
`⟨T_{d'}ψ, T_dψ⟩ = ∫ |𝓕ψ|² e^{2πi(d'−d)ξ} dξ`. From this kernel the round-14 and round-15
computations go through verbatim with `|𝓕ψ|²` in place of `|φ̂|²`; the round-15 Fubini step is
redone with an a.e.-measurable kernel (`mo_meas_swap_ae`), since `|𝓕ψ|²` need not be continuous.

**Results.** `mo_real_mixture_l2` (TH-35.21 for every `ψ`), `mo_meas_mixture_l2` (TH-35.24 for
every `ψ`), the rank-finite versions `mo_real_mixture_l2_finite`, `mo_meas_mixture_l2_finite`
(`Σ_j p_j |ψ_j⟩⟨ψ_j|`, output extended linearly, density `Σ_j p_j |𝓕ψ_j|²`), the kernel
`mo_l2_coeff_fourier`, the mass `∫ |𝓕ψ|² = ‖ψ‖²` and the consistency `mo_l2_density_schwartz`
(`|𝓕(φ.toLp)|² = |φ̂|²` a.e.).

Not covered: trace-class weight states of infinite rank; the equivalence `U` unitary ⇔ `u_ξ`
unitary (round 15); the measure reading of Suppl. eq. (68) is round 15's. The `L²` route and the
proofs are our own.

Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform SchwartzMap ENNReal
namespace Coelestis.Thermodynamics

section L2Mixture

/-- Weight density `|(𝓕ψ)(ξ)|²` of an `L²` weight state, with Mathlib's `L²` Fourier transform
(`MeasureTheory.Lp.fourierTransformₗᵢ`, the Plancherel extension of the Schwartz transform). -/
noncomputable def moL2Density (ψ : MoWeightL2) (ξ : ℝ) : ℝ := ‖(𝓕 ψ : MoWeightL2) ξ‖ ^ 2

theorem mo_l2_fourier_continuous : Continuous fun ψ : MoWeightL2 => (𝓕 ψ : MoWeightL2) := by
  sorry

/-! Proof-only `moChiMul` block of the proof file, mirrored verbatim with its proofs (owner decision
2026-12-28) so that both trees declare the same definitions. No theorem statement uses them. -/

section ProofOnlyMirror

theorem mo_chi_memLp_top (c : ℝ) : MemLp (fun ξ : ℝ => moChi (c * ξ)) ∞ volume :=
  memLp_top_of_bound (mo_chi_continuous c).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (mo_chi_norm _).le)

/-- Multiplication by the phase `e^{2πicξ}` on `L²(ℝ)` (proof-only: it embeds a proof, so it and
its lemmas up to `mo_l2_fourier_shift` are not mirrored in the statement tree). -/
noncomputable def moChiMul (c : ℝ) (g : MoWeightL2) : MoWeightL2 :=
  MemLp.toLp _ ((mo_chi_memLp_top c).smul (r := 2) (Lp.memLp g))

theorem mo_chi_mul_coeFn (c : ℝ) (g : MoWeightL2) :
    ⇑(moChiMul c g) =ᵐ[volume] fun ξ => moChi (c * ξ) * g ξ :=
  MemLp.coeFn_toLp _

theorem mo_chi_mul_sub (c : ℝ) (g₁ g₂ : MoWeightL2) :
    moChiMul c (g₁ - g₂) = moChiMul c g₁ - moChiMul c g₂ := by
  apply Lp.ext
  filter_upwards [mo_chi_mul_coeFn c (g₁ - g₂), mo_chi_mul_coeFn c g₁, mo_chi_mul_coeFn c g₂,
    Lp.coeFn_sub g₁ g₂, Lp.coeFn_sub (moChiMul c g₁) (moChiMul c g₂)] with ξ h1 h2 h3 h4 h5
  rw [h5, h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
  ring

theorem mo_chi_mul_norm_le (c : ℝ) (g : MoWeightL2) : ‖moChiMul c g‖ ≤ ‖g‖ :=
  Lp.norm_le_norm_of_ae_le (by
    filter_upwards [mo_chi_mul_coeFn c g] with ξ h
    rw [h, norm_mul, mo_chi_norm, one_mul])

theorem mo_chi_mul_continuous (c : ℝ) : Continuous (moChiMul c) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← mo_chi_mul_sub, NNReal.coe_one, one_mul]
  exact mo_chi_mul_norm_le c _

/-- **Fourier transform of a translate in `L²`**: `𝓕(T_d ψ) = e^{−2πidξ} 𝓕ψ` for every
`ψ ∈ L²(ℝ)` (Schwartz case `mo_fourier_shift`, then density; both sides continuous in `ψ`). -/
theorem mo_l2_fourier_shift (d : ℝ) (ψ : MoWeightL2) :
    (𝓕 (moShiftL2 d ψ) : MoWeightL2) = moChiMul (-d) (𝓕 ψ) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on ψ
    (isClosed_eq (mo_l2_fourier_continuous.comp (moShiftL2 d).continuous)
      ((mo_chi_mul_continuous _).comp mo_l2_fourier_continuous)) fun φ => ?_
  simp only [SchwartzMap.toLpCLM_apply]
  rw [mo_shift_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (SchwartzMap.compSubConstCLM ℂ d φ)).coeFn_toLp two_ne_zero,
    mo_chi_mul_coeFn (-d) ((𝓕 φ).toLp 2), (𝓕 φ).coeFn_toLp two_ne_zero] with ξ h1 h2 h3
  rw [h1, h2, h3, mo_fourier_shift, neg_mul]

end ProofOnlyMirror

/-- **Plancherel kernel for every `L²` weight state**:
`c_{dd'} = ⟨T_{d'}ψ, T_dψ⟩ = ∫ |(𝓕ψ)(ξ)|² e^{2πi(d'−d)ξ} dξ`. -/
theorem mo_l2_coeff_fourier (ψ : MoWeightL2) (d d' : ℝ) :
    moRealCoeff ψ d d' = ∫ ξ, (moL2Density ψ ξ : ℂ) * moChi ((d' - d) * ξ) := by
  sorry

theorem mo_l2_density_nonneg (ψ : MoWeightL2) (ξ : ℝ) : 0 ≤ moL2Density ψ ξ := by
  sorry

theorem mo_l2_density_integrable (ψ : MoWeightL2) : Integrable (moL2Density ψ) := by
  sorry

theorem mo_l2_weighted_integrable (ψ : MoWeightL2) (c : ℝ) :
    Integrable (fun ξ => (moL2Density ψ ξ : ℂ) * moChi (c * ξ)) := by
  sorry

/-- Total mass: `∫ |𝓕ψ|² = ‖ψ‖²`. -/
theorem mo_l2_density_integral (ψ : MoWeightL2) : ∫ ξ, moL2Density ψ ξ = ‖ψ‖ ^ 2 := by
  sorry

/-- Consistency with rounds 14–15: for Schwartz `φ` the `L²` density is `|φ̂|²` a.e. -/
theorem mo_l2_density_schwartz (φ : 𝓢(ℝ, ℂ)) :
    moL2Density (φ.toLp 2) =ᵐ[volume] moRealDensity φ := by
  sorry

theorem mo_real_entry_expand_gen {Y : Type*} [Fintype Y] (D : Finset ℝ)
    (V : ℝ → Matrix Y Y ℂ) (r : ℝ) (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    (r : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' =
      ∑ d ∈ D, ∑ d' ∈ D, (r : ℂ) * moChi ((d' - d) * ξ) * (V d * M * (V d')ᴴ) y y' := by
  sorry

theorem mo_real_entry_integrable_l2 {Y : Type*} [Fintype Y] (D : Finset ℝ)
    (V : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2) (M : Matrix Y Y ℂ) (y y' : Y) :
    Integrable fun ξ =>
      (moL2Density ψ ξ : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  sorry

/-- **Lebesgue-integral mixture of unitaries for every `L²` weight state** (finitely many real
displacements; extends TH-35.21 from Schwartz `φ` to every `ψ ∈ L²(ℝ)`): entrywise,
`Tr_W(U (M ⊗ |ψ⟩⟨ψ|) U†) = ∫ |(𝓕ψ)(ξ)|² u_ξ M u_ξ† dξ`. No hypothesis on `ψ`, `D` or `V`. -/
theorem mo_real_mixture_l2 {Y : Type*} [Fintype Y] [DecidableEq Y] (D : Finset ℝ)
    (V : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2) (M : Matrix Y Y ℂ) (y y' : Y) :
    moRealOutput D V ψ M y y' =
      ∫ ξ, (moL2Density ψ ξ : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  sorry

/-- Rank-finite weight states `Σ_j p_j |ψ_j⟩⟨ψ_j|` (output extended linearly): the mixture
identity with density `Σ_j p_j |𝓕ψ_j|²`. -/
theorem mo_real_mixture_l2_finite {Y K : Type*} [Fintype Y] [DecidableEq Y] [Fintype K]
    (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    (M : Matrix Y Y ℂ) (y y' : Y) :
    (∑ j, (p j : ℂ) • moRealOutput D V (ψ j) M) y y' =
      ∫ ξ, ((∑ j, p j * moL2Density (ψ j) ξ : ℝ) : ℂ) *
        (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  sorry

/-- Fubini on `ν × volume` for an a.e.-strongly-measurable kernel dominated by an integrable
`g(ξ)` (round 15's `mo_meas_swap` without continuity). -/
theorem mo_meas_swap_ae (ν : Measure ℝ) [SFinite ν] (a : ℝ → ℂ) (ha : Integrable a ν)
    (f : ℝ → ℝ → ℂ) (hf : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2) (ν.prod volume))
    (g : ℝ → ℝ) (hg : Integrable g) (hfg : ∀ t ξ, ‖f t ξ‖ ≤ g ξ) :
    ∫ t, a t * (∫ ξ, f t ξ) ∂ν = ∫ ξ, ∫ t, a t * f t ξ ∂ν := by
  sorry

theorem mo_l2_density_aesm (ψ : MoWeightL2) :
    AEStronglyMeasurable (fun ξ => (moL2Density ψ ξ : ℂ)) volume := by
  sorry

theorem mo_meas_pair_integrable_l2 (ν : Measure ℝ) (ψ : MoWeightL2) (a b : ℝ → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    Integrable fun ξ => (moL2Density ψ ξ : ℂ) *
      (star (moMeasSymbol ν b ξ) * moMeasSymbol ν a ξ) := by
  sorry

/-- **Kernel of the measure protocol for every `L²` weight state**:
`⟨∫ b(s) T_s ψ dν, ∫ a(t) T_t ψ dν⟩ = ∫ |(𝓕ψ)(ξ)|² conj(b̂(ξ)) â(ξ) dξ`. -/
theorem mo_meas_inner_l2 (ν : Measure ℝ) [SFinite ν] (ψ : MoWeightL2) (a b : ℝ → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    inner ℂ (moMeasApply ν b ψ) (moMeasApply ν a ψ) =
      ∫ ξ, (moL2Density ψ ξ : ℂ) * (star (moMeasSymbol ν b ξ) * moMeasSymbol ν a ξ) := by
  sorry

theorem mo_meas_entry_expand_gen {Y : Type*} [Fintype Y] (ν : Measure ℝ)
    (A : ℝ → Matrix Y Y ℂ) (r : ℝ) (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    (r : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' =
      ∑ x, ∑ x', M x x' * ((r : ℂ) *
        (star (moMeasSymbol ν (fun t => A t y' x') ξ) * moMeasSymbol ν (fun t => A t y x) ξ)) := by
  sorry

theorem mo_meas_entry_integrable_l2 {Y : Type*} [Fintype Y] (ν : Measure ℝ)
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) (ψ : MoWeightL2)
    (M : Matrix Y Y ℂ) (y y' : Y) :
    Integrable fun ξ =>
      (moL2Density ψ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  sorry

/-- **Mixture identity for a displacement measure and every `L²` weight state** (extends
TH-35.24 from Schwartz `φ` to every `ψ ∈ L²(ℝ)`): entrywise,
`Tr_W(U (M ⊗ |ψ⟩⟨ψ|) U†) = ∫ |(𝓕ψ)(ξ)|² u_ξ M u_ξ† dξ`, `u_ξ = ∫ e^{−2πitξ} A_t dν(t)`. -/
theorem mo_meas_mixture_l2 {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) (ψ : MoWeightL2)
    (M : Matrix Y Y ℂ) (y y' : Y) :
    moMeasOutput ν A ψ M y y' =
      ∫ ξ, (moL2Density ψ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  sorry

/-- Rank-finite weight states for a displacement measure: density `Σ_j p_j |𝓕ψ_j|²`. -/
theorem mo_meas_mixture_l2_finite {Y K : Type*} [Fintype Y] [DecidableEq Y] [Fintype K]
    (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (p : K → ℝ) (ψ : K → MoWeightL2)
    (M : Matrix Y Y ℂ) (y y' : Y) :
    (∑ j, (p j : ℂ) • moMeasOutput ν A (ψ j) M) y y' =
      ∫ ξ, ((∑ j, p j * moL2Density (ψ j) ξ : ℝ) : ℂ) *
        (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  sorry

end L2Mixture

end Coelestis.Thermodynamics
