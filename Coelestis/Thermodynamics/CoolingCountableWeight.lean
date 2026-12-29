import Coelestis.Thermodynamics.CoolingCountableBath
/-!
# TH-35 · Countable bath with the real-line weight register

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
The paper's bath may have an infinite-dimensional Hilbert space with finitely many levels below
each energy (arXiv v4 Suppl. §I.2, `I(E)`, Suppl. eq. (26)), and its weight is the real line with
`U = ∫ dx A_x ⊗ e^{ixΠ}` commuting with translations (arXiv v4 eq. (6), Suppl. eq. (68)); the
reduced map is the momentum average `∫ dk p(k) u_k ρ u_k†` (Suppl. Result 1, eqs. (72)–(73)).
Round 20 treats a countable bath without the weight; rounds 14–19 treat the weight with a finite
bath. This module combines them.

**Setting.** Finite system `σ`; bath any type `ι` with energies `E` and summable Gibbs weights at
`β ≥ 0` (`Z_B < ∞`; this already makes `ι` countable and every `I(E)` finite). Weight `L²(ℝ)`
(`MoWeightL2`) in the state `ρ_W = Σ_j p_j |ψ_j⟩⟨ψ_j|` (countable `K`, `p_j ≥ 0`, `Σ p_j = 1`,
`‖ψ_j‖ = 1`). Protocol `U = ∫ A_t ⊗ T_t dν(t)` with a matrix family `A_t` on the infinite index
set `σ × ι`, entries `ν`-integrable, `ν` s-finite; on a basis tensor
`(U (e_x ⊗ ψ))_y = ∫ A_t y x T_t ψ dν(t)` (`moMeasApply`, round 15's `mo_meas_op_single`).
Initial state `lam ⊗ γ_B ⊗ ρ_W` with diagonal `lam`.

**Explicit hypotheses.**
* `hSymb`: for every momentum `ξ` the symbol `u_ξ = ∫ e^{-2πitξ} A_t dν(t)` (entrywise
  `moMeasSymbol`) is the matrix of a unitary operator `u ξ` on `ℓ²(σ × ι)`; this is round 15's
  `hUnit` with the finite matrix replaced by an `ℓ²` operator;
* `hCap` (work cap in support form, as in round 15): if `E_SB(y) - E_SB(x) > w` then
  `A_t y x = 0` for `ν`-almost every `t`.

**Transition.** For the diagonal input `Σ_x q_x |x⟩⟨x| ⊗ ρ_W`, the population of `y` after
`U` and the partial trace over the weight is `Σ_x q_x P_{yx}` with
`P_{yx} = Σ_j p_j ‖(U (e_x ⊗ ψ_j))_y‖²` (`moMeasTransitionI`). For a finite bath this is the
diagonal of round 17's reduced output (`mo_meas_transition_diag_output`).

**Results.**
* `mo_meas_transition_hasSum` (Suppl. Result 1, diagonal form): `P_{yx} = ∫ p(ξ) |u_ξ(y,x)|² dξ`
  with the weight density `p = Σ_j p_j |𝓕ψ_j|²`.
* `mo_meas_transition_doubly_stochastic`: `P` is doubly stochastic on the infinite set
  `σ × ι`. Each `|u_ξ(y,x)|²` is (round 20's `mo_l2_transition_doubly_stochastic`), and a probability average of doubly
  stochastic kernels is doubly stochastic (`mo_hasSum_integral_of_hasSum_one`, monotone
  convergence).
* `mo_meas_countable_excited_population_floor`: round 20's counting floor (TH-35.41) for this `P`.
* `mo_meas_countable_final_temperature_lower_bound`, the eventual time law for general `ν`
  (`mo_meas_countable_power_entropy_eventual_time_bound`) and the arXiv v4 eq. (14) radiation form
  (`mo_meas_countable_radiation_eventual_time_bound`). Round 19 showed that the time law needs only
  the floor inequality, and round 20's counting step applies unchanged.

**Proof sketch.** `‖∫ a(t) T_t ψ dν‖² = ∫ |𝓕ψ|² |â|²` (round 17's two-state Fourier identity),
then round 17's sum–integral exchange over `j`. For each `ξ`, `x ↦ |u_ξ(y,x)|²` and
`y ↦ |u_ξ(y,x)|²` sum to one. Integrate against the probability density `p` with
`lintegral_tsum`. The work cap passes from `A` to `P`, since `moMeasApply` of an a.e.-zero
coefficient vanishes.

Retained: diagonal initial system state; `u_ξ` unitary as data (round 18's equivalence with `U`
unitary is for a finite bath); the bath bridges `hLow`/`hUp` (slack `κ`) and `log Z_B ≤ cV`; the
access laws (arXiv v4 eqs. (12)–(13)) as premises, as in the paper. Not covered: unitarity stated on
`U` itself over `ℓ²(σ × ι) ⊗ L²(ℝ)`; coherent initial system states with a countable bath.
Catalogue: TH-35 (proposals TH-35.46–TH-35.50 in `B-TH35/catalog-draft.toml`). The proofs are our
own.
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped ENNReal
namespace Coelestis.Thermodynamics

section CountableWeight

/-- Weight-averaged transition of the real-line weight protocol `U = ∫ A_t ⊗ T_t dν(t)` on system
× bath levels: `P_{yx} = Σ_j p_j ‖(U (e_x ⊗ ψ_j))_y‖²`, with `(U (e_x ⊗ ψ))_y = ∫ A_t y x T_t ψ dν(t)`.
The index type `Y` may be infinite. -/
noncomputable def moMeasTransitionI {Y K : Type*} (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (p : K → ℝ) (ψ : K → MoWeightL2) (y x : Y) : ℝ :=
  ∑' j, p j * ‖moMeasApply ν (fun t => A t y x) (ψ j)‖ ^ 2

/-- Summable Gibbs weights force a countable bath (every weight is positive). -/
theorem mo_countable_of_summable_exp {ι : Type*} {β : ℝ} {E : ι → ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) : Countable ι := by
  have h := hSum.countable_support
  have hU : Function.support (fun b => Real.exp (-β * E b)) = Set.univ :=
    Set.eq_univ_of_forall fun b => (Real.exp_pos _).ne'
  rw [hU] at h
  exact Set.countable_univ_iff.1 h

/-- A probability average of a pointwise probability distribution is a probability distribution:
if `f ≥ 0` is integrable and `Σ_y g_y(ξ) = 1` with `g_y ≥ 0` continuous, then
`Σ_y ∫ f g_y = ∫ f` (monotone convergence). -/
theorem mo_hasSum_integral_of_hasSum_one {Y : Type*} [Countable Y] (f : ℝ → ℝ) (g : Y → ℝ → ℝ)
    (hf : Integrable f) (hf0 : ∀ ξ, 0 ≤ f ξ) (hg0 : ∀ y ξ, 0 ≤ g y ξ)
    (hgc : ∀ y, Continuous (g y)) (hg : ∀ ξ, HasSum (fun y => g y ξ) 1) :
    HasSum (fun y => ∫ ξ, f ξ * g y ξ) (∫ ξ, f ξ) := by
  have hle : ∀ y ξ, g y ξ ≤ 1 := fun y ξ => le_hasSum (hg ξ) y (fun z _ => hg0 z ξ)
  have hint : ∀ y, Integrable (fun ξ => f ξ * g y ξ) := fun y =>
    hf.mono (hf.aestronglyMeasurable.mul (hgc y).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 ξ) (hg0 y ξ)),
          abs_of_nonneg (hf0 ξ)]
        exact mul_le_of_le_one_right (hf0 ξ) (hle y ξ))
  have hnn : ∀ y, 0 ≤ ∫ ξ, f ξ * g y ξ := fun y =>
    integral_nonneg fun ξ => mul_nonneg (hf0 ξ) (hg0 y ξ)
  have hL : ∑' y, ENNReal.ofReal (∫ ξ, f ξ * g y ξ) = ENNReal.ofReal (∫ ξ, f ξ) := by
    have h1 : ∀ y, ENNReal.ofReal (∫ ξ, f ξ * g y ξ) =
        ∫⁻ ξ, ENNReal.ofReal (f ξ * g y ξ) := fun y =>
      ofReal_integral_eq_lintegral_ofReal (hint y)
        (Eventually.of_forall fun ξ => mul_nonneg (hf0 ξ) (hg0 y ξ))
    simp_rw [h1]
    rw [← lintegral_tsum fun y => (hint y).aestronglyMeasurable.aemeasurable.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hf0)]
    refine lintegral_congr fun ξ => ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hf0 ξ) (hg0 y ξ))
      ((hg ξ).summable.mul_left (f ξ)), tsum_mul_left, (hg ξ).tsum_eq, mul_one]
  have hne : ∑' y, ENNReal.ofReal (∫ ξ, f ξ * g y ξ) ≠ ⊤ := by
    rw [hL]; exact ENNReal.ofReal_ne_top
  have hs : Summable fun y => ∫ ξ, f ξ * g y ξ := by
    have := ENNReal.summable_toReal hne
    simpa only [ENNReal.toReal_ofReal (hnn _)] using this
  refine hs.hasSum_iff.2 ?_
  have h2 := ENNReal.ofReal_tsum_of_nonneg hnn hs
  rw [hL] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) (integral_nonneg hf0)).1 h2

/-- `‖∫ a(t) T_t ψ dν(t)‖² = ∫ |𝓕ψ(ξ)|² |â(ξ)|² dξ` (round 17's Fourier identity with `φ = ψ`). -/
theorem mo_meas_apply_norm_sq (ν : Measure ℝ) [SFinite ν] (a : ℝ → ℂ) (ha : Integrable a ν)
    (ψ : MoWeightL2) :
    ‖moMeasApply ν a ψ‖ ^ 2 = ∫ ξ, moL2Density ψ ξ * ‖moMeasSymbol ν a ξ‖ ^ 2 := by
  have h := mo_meas_inner_two ν ψ ψ a a ha ha
  rw [inner_self_eq_norm_sq_to_K] at h
  have hpt : ∀ ξ, moL2Cross ψ ψ ξ * (star (moMeasSymbol ν a ξ) * moMeasSymbol ν a ξ) =
      ((moL2Density ψ ξ * ‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [moL2Cross, RCLike.inner_apply', Complex.conj_mul', moL2Density, Complex.star_def,
      Complex.conj_mul']
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← integral_complex_ofReal]
  exact h.trans (integral_congr_ae (Eventually.of_forall fun ξ => hpt ξ))

/-- **Momentum-average form of the weight-averaged transition** (Suppl. Result 1, diagonal
entries, countable index set): `Σ_j p_j ‖(U (e_x ⊗ ψ_j))_y‖²` converges to
`∫ (Σ_j p_j |𝓕ψ_j|²)(ξ) |u_ξ(y,x)|² dξ`. -/
theorem mo_meas_transition_hasSum {Y K : Type*} [Countable K] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) (p : K → ℝ)
    (ψ : K → MoWeightL2) (hp : ∀ j, 0 ≤ p j) (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1)
    (y x : Y) :
    HasSum (fun j => p j * ‖moMeasApply ν (fun t => A t y x) (ψ j)‖ ^ 2)
      (∫ ξ, moL2MixDensity p ψ ξ * ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) := by
  set a : ℝ → ℂ := fun t => A t y x with ha_def
  have ha : Integrable a ν := hA y x
  have hg : Continuous fun ξ => ((‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((mo_meas_symbol_continuous ν a ha).norm.pow 2)
  have hgC : ∀ ξ, ‖((‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ)‖ ≤ (∫ t, ‖a t‖ ∂ν) ^ 2 := by
    intro ξ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (mo_meas_symbol_norm_le ν a ha ξ) 2
  have h := mo_l2_mix_hasSum p ψ hp hps hψ _ hg _ hgC
  have hterm : ∀ j, (p j : ℂ) * ∫ ξ, (moL2Density (ψ j) ξ : ℂ) *
      ((‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ) = ((p j * ‖moMeasApply ν a (ψ j)‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [mo_meas_apply_norm_sq ν a ha (ψ j)]
    have hfun : (fun ξ => (moL2Density (ψ j) ξ : ℂ) * ((‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ)) =
        fun ξ => ((moL2Density (ψ j) ξ * ‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ) := by
      funext ξ; push_cast; ring
    rw [hfun, integral_complex_ofReal, Complex.ofReal_mul]
  have hlim : ∫ ξ, (moL2MixDensity p ψ ξ : ℂ) * ((‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ) =
      ((∫ ξ, moL2MixDensity p ψ ξ * ‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hfun : (fun ξ => (moL2MixDensity p ψ ξ : ℂ) * ((‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ)) =
        fun ξ => ((moL2MixDensity p ψ ξ * ‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ) := by
      funext ξ; push_cast; ring
    rw [hfun, integral_complex_ofReal]
  have h2 : HasSum (fun j => ((p j * ‖moMeasApply ν a (ψ j)‖ ^ 2 : ℝ) : ℂ))
      ((∫ ξ, moL2MixDensity p ψ ξ * ‖moMeasSymbol ν a ξ‖ ^ 2 : ℝ) : ℂ) := by
    convert h using 1
    · funext j; exact (hterm j).symm
    · exact hlim.symm
  exact Complex.hasSum_ofReal.1 h2

/-- Diagonal entry of round 15's reduced output for a diagonal input:
`Tr_W(U (diag q ⊗ |ψ⟩⟨ψ|) U†)_{yy} = Σ_x q_x ‖(U (e_x ⊗ ψ))_y‖²`. -/
theorem mo_meas_output_diag {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    (A : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2) (q : Y → ℂ) (y : Y) :
    moMeasOutput ν A ψ (Matrix.diagonal q) y y =
      ∑ x, q x * ((‖moMeasApply ν (fun t => A t y x) ψ‖ ^ 2 : ℝ) : ℂ) := by
  unfold moMeasOutput
  simp only [Matrix.sum_apply, Matrix.smul_apply, moWeightTraceRankOne, Matrix.of_apply,
    Matrix.diagonal_apply, mo_meas_op_single, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x (fun x' _ hx' => by simp [Ne.symm hx']) (by simp)]
  simp [inner_self_eq_norm_sq_to_K]

/-- **Consistency with the finite-bath model** (rounds 15–17): for a finite index set and a
diagonal input `diag q`, the diagonal of round 17's infinite-rank reduced output
`Σ'_j p_j Tr_W(U (diag q ⊗ |ψ_j⟩⟨ψ_j|) U†)` is `Σ_x q_x P_{yx}` with `P = moMeasTransitionI`. -/
theorem mo_meas_transition_diag_output {Y K : Type*} [Fintype Y] [DecidableEq Y] [Countable K]
    (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (p : K → ℝ) (ψ : K → MoWeightL2)
    (hp : ∀ j, 0 ≤ p j) (hps : Summable p) (hψ : ∀ j, ‖ψ j‖ ≤ 1) (q : Y → ℝ) (y : Y) :
    (∑' j, (p j : ℂ) • moMeasOutput ν A (ψ j) (Matrix.diagonal fun x => (q x : ℂ))) y y =
      ((∑ x, q x * moMeasTransitionI ν A p ψ y x : ℝ) : ℂ) := by
  have hS := (mo_meas_mixture_l2_hasSum ν A hA p ψ hp hps hψ
    (Matrix.diagonal fun x => (q x : ℂ))).summable
  rw [Matrix.tsum_apply hS]
  simp only [Matrix.smul_apply, mo_meas_output_diag, smul_eq_mul]
  have hx : ∀ x, HasSum (fun j => (p j : ℂ) *
      ((q x : ℂ) * ((‖moMeasApply ν (fun t => A t y x) (ψ j)‖ ^ 2 : ℝ) : ℂ)))
      ((q x * moMeasTransitionI ν A p ψ y x : ℝ) : ℂ) := by
    intro x
    have h0 : HasSum (fun j => p j * ‖moMeasApply ν (fun t => A t y x) (ψ j)‖ ^ 2)
        (moMeasTransitionI ν A p ψ y x) :=
      (mo_meas_transition_hasSum ν A hA p ψ hp hps hψ y x).summable.hasSum
    have h2 := Complex.hasSum_ofReal.2 (h0.mul_left (q x))
    convert h2 using 1
    funext j
    push_cast
    ring
  rw [Complex.ofReal_sum]
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun x _ => (hx x).summable)]
  exact Finset.sum_congr rfl fun x _ => (hx x).tsum_eq

/-- The work cap passes from the displacement family to the transition: an a.e.-vanishing
coefficient gives `P_{yx} = 0`. -/
theorem mo_meas_transition_eq_zero {Y K : Type*} (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (p : K → ℝ) (ψ : K → MoWeightL2) (y x : Y) (h : ∀ᵐ t ∂ν, A t y x = 0) :
    moMeasTransitionI ν A p ψ y x = 0 := by
  have h0 : ∀ j, moMeasApply ν (fun t => A t y x) (ψ j) = 0 := by
    intro j
    unfold moMeasApply
    rw [integral_congr_ae (g := fun _ => (0 : MoWeightL2)) (h.mono fun t ht => by simp [ht]),
      integral_zero]
  unfold moMeasTransitionI
  simp [h0]

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ]

/-- **The weight-averaged transition is doubly stochastic on system × countable bath**: if every
symbol `u_ξ` is the matrix of a unitary on `ℓ²(σ × ι)` and the weight state is normalised, then
`P_{yx} = Σ_j p_j ‖(U (e_x ⊗ ψ_j))_y‖²` is nonnegative with every row and column summing to one. -/
theorem mo_meas_transition_doubly_stochastic [DecidableEq ι] [Countable ι] {K : Type*}
    [Countable K] (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (u : ℝ → lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2)
    (hSymb : ∀ ξ y x, (u ξ (lp.single 2 x (1 : ℂ))) y = moMeasSymbol ν (fun t => A t y x) ξ)
    (p : K → ℝ) (ψ : K → MoWeightL2) (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1)
    (hψ : ∀ j, ‖ψ j‖ = 1) :
    (∀ y x, 0 ≤ moMeasTransitionI ν A p ψ y x) ∧
      (∀ y, HasSum (fun x => moMeasTransitionI ν A p ψ y x) 1) ∧
      (∀ x, HasSum (fun y => moMeasTransitionI ν A p ψ y x) 1) := by
  have hψ1 : ∀ j, ‖ψ j‖ ≤ 1 := fun j => (hψ j).le
  have hps : Summable p := hp1.summable
  have hf : Integrable (moL2MixDensity p ψ) := mo_l2_mix_density_integrable p ψ hp hps hψ1
  have hf0 : ∀ ξ, 0 ≤ moL2MixDensity p ψ ξ := mo_l2_mix_density_nonneg p ψ hp
  have hf1 : ∫ ξ, moL2MixDensity p ψ ξ = 1 := by
    rw [mo_l2_mix_density_integral p ψ hp hps hψ1]
    simp only [hψ, one_pow, mul_one]
    exact hp1.tsum_eq
  have hP : ∀ y x, moMeasTransitionI ν A p ψ y x =
      ∫ ξ, moL2MixDensity p ψ ξ * ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2 :=
    fun y x => (mo_meas_transition_hasSum ν A hA p ψ hp hps hψ1 y x).tsum_eq
  have hT : ∀ ξ y x, moL2Transition (u ξ) y x = ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2 := by
    intro ξ y x
    rw [moL2Transition, hSymb]
  have hcont : ∀ y x, Continuous fun ξ => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2 :=
    fun y x => (mo_meas_symbol_continuous ν _ (hA y x)).norm.pow 2
  refine ⟨fun y x => ?_, fun y => ?_, fun x => ?_⟩
  · unfold moMeasTransitionI
    exact tsum_nonneg fun j => mul_nonneg (hp j) (sq_nonneg _)
  · have h := mo_hasSum_integral_of_hasSum_one (moL2MixDensity p ψ)
      (fun x ξ => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) hf hf0
      (fun _ _ => sq_nonneg _) (fun x => hcont y x)
      (fun ξ => by simpa only [hT] using (mo_l2_transition_doubly_stochastic (u ξ)).2.1 y)
    rw [hf1] at h
    simpa only [hP] using h
  · have h := mo_hasSum_integral_of_hasSum_one (moL2MixDensity p ψ)
      (fun y ξ => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) hf hf0
      (fun _ _ => sq_nonneg _) (fun y => hcont y x)
      (fun ξ => by simpa only [hT] using (mo_l2_transition_doubly_stochastic (u ξ)).2.2 x)
    rw [hf1] at h
    simpa only [hP] using h

/-- **Counting floor for a countable bath and the real-line weight register**: weight `L²(ℝ)` in
an infinite-rank state, `U = ∫ A_t ⊗ T_t dν(t)` with every symbol `u_ξ` unitary on `ℓ²(σ × ι)`,
work cap in support form, bath with summable Gibbs weights, diagonal system state `lam ≥ lamMin`:
the final excited population is at least `lamMin e^{-βX}/Z_B (d I(X) - g I(X + J + w))`. -/
theorem mo_meas_countable_excited_population_floor [Nonempty ι] [DecidableEq ι] {K : Type*}
    [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ)
    (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (u : ℝ → lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) {β J w X lamMin : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hlam : ∀ s, lamMin ≤ lam s) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hSymb : ∀ ξ y x, (u ξ (lp.single 2 x (1 : ℂ))) y = moMeasSymbol ν (fun t => A t y x) ξ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloorI β E G lamMin J w X ≤
      moFinalExcitedI β lam E G (moMeasTransitionI ν A p ψ) := by
  have : Countable ι := mo_countable_of_summable_exp hSum
  obtain ⟨hn, hrow, hcol⟩ := mo_meas_transition_doubly_stochastic ν A hA u hSymb p ψ hp hp1 hψ
  exact mo_countable_excited_population_floor ε E lam G _ hSum hβ hlamMin hlam hn hrow hcol
    hGround hTop (fun y x hne => by
      by_contra hlt
      exact hne (mo_meas_transition_eq_zero ν A p ψ y x (hCap y x (not_le.1 hlt))))

/-- Final-temperature bound for a countable bath and the real-line weight register:
`T' ≥ Δ / log(d/(g L))` with the countable counting floor `L > 0`. -/
theorem mo_meas_countable_final_temperature_lower_bound [Nonempty ι] [DecidableEq ι] {K : Type*}
    [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ)
    (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (u : ℝ → lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) {β Δ J w X lamMin T' : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T')
    (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hSymb : ∀ ξ y x, (u ξ (lp.single 2 x (1 : ℂ))) y = moMeasSymbol ν (fun t => A t y x) ξ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moFinalExcitedI β lam E G (moMeasTransitionI ν A p ψ) = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloorI β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloorI β E G lamMin J w X)) ≤ T' := by
  have : Countable ι := mo_countable_of_summable_exp hSum
  obtain ⟨hn, hrow, hcol⟩ := mo_meas_transition_doubly_stochastic ν A hA u hSymb p ψ hp hp1 hψ
  exact mo_countable_final_temperature_lower_bound ε E lam G _ hSum hβ hΔ hT' hlamMin hlam hn
    hrow hcol hGne hGround hGap hTop (fun y x hne => by
      by_contra hlt
      exact hne (mo_meas_transition_eq_zero ν A p ψ y x (hCap y x (not_le.1 hlt)))) hFinal hL

/-- **Eventual time law (general `ν`) for a countable bath and the real-line weight register**:
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^p) · t^{-(D+p)}`, `p = 1/(1-ν)`, for `t ≥ t₀`. -/
theorem mo_meas_countable_power_entropy_eventual_time_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ)
    (lam : σ → ℝ) (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (u : ℝ → lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u' c V₀ u₀ : ℝ} (D : ℕ)
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hSymb : ∀ ξ y x, (u ξ (lp.single 2 x (1 : ℂ))) y = moMeasSymbol ν' (fun t => A t y x) ξ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν', A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moFinalExcitedI β lam E G (moMeasTransitionI ν' A p ψ) = moGibbsExcited ε G T')
    (hα : 0 < α) (hν0 : 0 < ν) (hν1 : ν < 1) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u')
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u' * t) (hJTime : J ≤ u' * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u' / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ (1 / (1 - ν))) *
      t ^ (-((D : ℝ) + 1 / (1 - ν))) ≤ T' := by
  have : Countable ι := mo_countable_of_summable_exp hSum
  obtain ⟨hn, hrow, hcol⟩ :=
    mo_meas_transition_doubly_stochastic ν' A hA u hSymb p ψ hp hp1 hψ
  exact mo_countable_power_entropy_eventual_time_bound ε E lam G _ D hSum hβ hΔ hT' hlamMin hlam
    hn hrow hcol hGne hGround hGap hTop (fun y x hne => by
      by_contra hlt
      exact hne (mo_meas_transition_eq_zero ν' A p ψ y x (hCap y x (not_le.1 hlt))))
    hFinal hα hν0 hν1 hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V
    hu₀ hGrow ht₀

/-- **Masanes–Oppenheim time law (arXiv v4 eq. (14) form) for a countable bath and the
real-line weight register**: radiation bath `ν = D/(D+1)` with countably many levels and finite
`Z_B`, weight `L²(ℝ)` in an infinite-rank state, `U = ∫ A_t ⊗ T_t dν'(t)` with every symbol unitary
on `ℓ²(σ × ι)` and work cap `w`: `T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}` for `t ≥ t₀`. -/
theorem mo_meas_countable_radiation_eventual_time_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ)
    (lam : σ → ℝ) (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (u : ℝ → lp (fun _ : σ × ι => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => ℂ) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u' c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hSymb : ∀ ξ y x, (u ξ (lp.single 2 x (1 : ℂ))) y = moMeasSymbol ν' (fun t => A t y x) ξ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν', A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moFinalExcitedI β lam E G (moMeasTransitionI ν' A p ψ) = moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u')
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u' * t) (hJTime : J ≤ u' * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u' / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  have : Countable ι := mo_countable_of_summable_exp hSum
  obtain ⟨hn, hrow, hcol⟩ :=
    mo_meas_transition_doubly_stochastic ν' A hA u hSymb p ψ hp hp1 hψ
  exact mo_countable_radiation_eventual_time_bound ε E lam G _ D hD hνD hSum hβ hΔ hT' hlamMin
    hlam hn hrow hcol hGne hGround hGap hTop (fun y x hne => by
      by_contra hlt
      exact hne (mo_meas_transition_eq_zero ν' A p ψ y x (hCap y x (not_le.1 hlt))))
    hFinal hα hJw hκ hdg hE₀ hLow hUp ht hv hu hVol hWorkTime hJTime hc hlogZ hV₀ hV₀V hu₀
    hGrow ht₀

end CountableWeight

end Coelestis.Thermodynamics
