import Coelestis.Thermodynamics.CoolingRealLineWeight
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
/-!
# TH-35 · Real-line weight with a matrix-valued displacement measure

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4,
assumption (iii), eq. (6) and Supplementary §III.1, eqs. (68), (72), (73):
`U = ∫ dx A_x ⊗ e^{ixΠ}`, `u_k = ∫ dx A_x e^{ikx}`, reduced map `∫ dk p(k) u_k ρ u_k†`.

**Setting.** The weight is `L²(ℝ)` (round 14's `MoWeightL2`), `T_t` the translation by `t`
(`moShiftL2`). The protocol is `U = ∫ A_t ⊗ T_t dν(t)` for a measure `ν` on `ℝ` (s-finite) and a
matrix function `A` whose entries are `ν`-integrable (`hA`). On simple tensors,
`U (v ⊗ ψ) = ∫ (A_t v) ⊗ T_t ψ dν(t)` (`mo_meas_op_simple`), a Bochner integral in `L²(ℝ)`
(`moMeasOp`, entrywise `moMeasApply`). `ν = volume` is a displacement density `A_x dx`;
`ν = Σ_{d ∈ D} δ_d` is round 14; `ν = δ_0 + volume` mixes an atom and a density.

Explicit hypotheses of the floor (`mo_meas_floor`):
* `hA`: every entry `t ↦ A_t y x` is `ν`-integrable;
* `hUnit`: `u_ξ = ∫ e^{−2πitξ} A_t dν(t)` (`moMeasBlock`) is unitary for every real `ξ`. Under the
  Fourier transform of the weight, `U` acts as multiplication by `u_ξ` (Suppl. eqs. (72)–(74) with
  `k = −2πξ`), so `U` is unitary iff `u_ξ` is unitary for almost every `ξ`; `ξ ↦ u_ξ` is
  continuous (`mo_meas_symbol_continuous`), so almost every `ξ` and every `ξ` agree. That
  equivalence is the reason for this form and is not formalised here;
* `hCap` (work cap as a support condition): if `E_SB(y) − E_SB(x) > w` then `A_t y x = 0` for
  `ν`-almost every `t`. It follows from exact conservation `A_t y x ≠ 0 → E_SB(y) − E_SB(x) = −t`
  and the displacement cap `−t ≤ w` on the support (`mo_meas_cap_of_cons`);
* the weight is in a pure state `ψ`, `‖ψ‖ = 1`.

**Results.**
* `mo_meas_inner` (kernel, Plancherel and two Fubini swaps): for Schwartz `φ`,
  `⟨∫ b(s) T_s φ dν, ∫ a(t) T_t φ dν⟩ = ∫ |φ̂(ξ)|² conj(b̂(ξ)) â(ξ) dξ`.
* `mo_meas_mixture`: entrywise, `Tr_W(U (M ⊗ |φ⟩⟨φ|) U†) = ∫ |φ̂(ξ)|² u_ξ M u_ξ† dξ` for Schwartz `φ`.
* `mo_meas_floor`: the counting floor for every unit `ψ ∈ L²(ℝ)` (the integral route of round 14,
  then density of Schwartz functions); `mo_meas_final_temperature_lower_bound`;
  `mo_meas_floor_conserving` (exact conservation and displacement cap instead of `hCap`).

**Two obstructions (why the measure form).**
* `mo_meas_density_not_unitary` (Riemann–Lebesgue): for `ν = volume` (a pure `L¹` density) and
  `Y` nonempty, `u_ξ → 0` as `|ξ| → ∞`, so `hUnit` fails. A unitary `U` needs atoms.
* `mo_meas_cons_not_unitary`: if `ν` gives no mass to points (`NullSingletonClass`), exact energy conservation forces `u_ξ = 0`
  (each entry `A_t y x` can be nonzero only at `t = E_SB(x) − E_SB(y)`), so `hUnit` fails.
  With exact conservation only the atoms of `ν` at energy differences contribute, which is
  round 14's finite case.

Not covered: the equivalence `U` unitary ⇔ `hUnit`; the mixture identity for non-Schwartz `ψ`
(the floor itself holds for every unit `ψ`); mixed weight states beyond pure ones. The measure
model, the obstructions and the proofs are our own.

Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform SchwartzMap ENNReal
namespace Coelestis.Thermodynamics

section MeasureWeight

/-- Translation is continuous in the displacement. -/
theorem mo_shift_continuous (ψ : MoWeightL2) : Continuous fun t : ℝ => moShiftL2 t ψ := by
  have hg : Continuous fun t : ℝ => (⟨fun x : ℝ => x - t, by fun_prop⟩ : C(ℝ, ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      simp only [Function.uncurry_def, ContinuousMap.coe_mk]
      fun_prop)
  exact Continuous.compMeasurePreservingLp (f := fun _ : ℝ => ψ) continuous_const hg
    (fun t => measurePreserving_sub_right volume t) ENNReal.ofNat_ne_top

/-- `∫ a(t) T_t ψ dν(t)` in `L²(ℝ)`. -/
noncomputable def moMeasApply (ν : Measure ℝ) (a : ℝ → ℂ) (ψ : MoWeightL2) : MoWeightL2 :=
  ∫ t, a t • moShiftL2 t ψ ∂ν

/-- Fourier symbol `â(ξ) = ∫ e^{−2πitξ} a(t) dν(t)`. -/
noncomputable def moMeasSymbol (ν : Measure ℝ) (a : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ t, moChi (-(t * ξ)) * a t ∂ν

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `U = ∫ A_t ⊗ T_t dν(t)` on `ℂ^Y ⊗ L²(ℝ) ≅ (Y → L²(ℝ))`. -/
noncomputable def moMeasOp (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ) (Φ : Y → MoWeightL2) :
    Y → MoWeightL2 :=
  fun y => ∑ x, moMeasApply ν (fun t => A t y x) (Φ x)

/-- Reduced output `Tr_W(U (M ⊗ |ψ⟩⟨ψ|) U†)`, with `M = Σ M_{xx'} |x⟩⟨x'|`. -/
noncomputable def moMeasOutput (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2)
    (M : Matrix Y Y ℂ) : Matrix Y Y ℂ :=
  ∑ x, ∑ x', M x x' •
    moWeightTraceRankOne (moMeasOp ν A (Pi.single x ψ)) (moMeasOp ν A (Pi.single x' ψ))

/-- `u_ξ = ∫ e^{−2πitξ} A_t dν(t)` (Suppl. eq. (72) with `k = −2πξ`). -/
noncomputable def moMeasBlock (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ) (ξ : ℝ) : Matrix Y Y ℂ :=
  Matrix.of fun y x => moMeasSymbol ν (fun t => A t y x) ξ

theorem mo_meas_smul_integrable (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν)
    (ψ : MoWeightL2) : Integrable (fun t => a t • moShiftL2 t ψ) ν :=
  Integrable.mono' (ha.norm.mul_const ‖ψ‖)
    (ha.aestronglyMeasurable.smul (mo_shift_continuous ψ).aestronglyMeasurable)
    (Eventually.of_forall fun t => le_of_eq (by rw [norm_smul, LinearIsometry.norm_map]))

theorem mo_meas_apply_zero (ν : Measure ℝ) (a : ℝ → ℂ) : moMeasApply ν a 0 = 0 := by
  simp [moMeasApply]

theorem mo_meas_op_single (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2) (x y : Y) :
    moMeasOp ν A (Pi.single x ψ) y = moMeasApply ν (fun t => A t y x) ψ := by
  unfold moMeasOp
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mo_meas_apply_zero]
  · intro h
    exact absurd (mem_univ x) h

omit [DecidableEq Y] in
/-- **`U` on a simple tensor**: `U (v ⊗ ψ) = ∫ (A_t v) ⊗ T_t ψ dν(t)`. -/
theorem mo_meas_op_simple (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (v : Y → ℂ) (ψ : MoWeightL2) (y : Y) :
    moMeasOp ν A (fun x => v x • ψ) y = ∫ t, (A t *ᵥ v) y • moShiftL2 t ψ ∂ν := by
  unfold moMeasOp moMeasApply
  have hint : ∀ x ∈ (univ : Finset Y),
      Integrable (fun t => (A t y x * v x) • moShiftL2 t ψ) ν := fun x _ =>
    mo_meas_smul_integrable ν _ ((hA y x).mul_const _) ψ
  simp_rw [map_smul, smul_smul]
  rw [← integral_finsetSum _ hint]
  congr 1
  funext t
  rw [Matrix.mulVec, dotProduct, Finset.sum_smul]

theorem mo_meas_symbol_continuous (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν) :
    Continuous (moMeasSymbol ν a) :=
  continuous_of_dominated (bound := fun t => ‖a t‖)
    (fun ξ => ((by unfold moChi; fun_prop : Continuous fun t : ℝ => moChi (-(t * ξ)))
      ).aestronglyMeasurable.mul ha.aestronglyMeasurable)
    (fun ξ => Eventually.of_forall fun t => le_of_eq (by rw [norm_mul, mo_chi_norm, one_mul]))
    ha.norm (Eventually.of_forall fun t => by unfold moChi; fun_prop)

theorem mo_meas_symbol_norm_le (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν) (ξ : ℝ) :
    ‖moMeasSymbol ν a ξ‖ ≤ ∫ t, ‖a t‖ ∂ν :=
  norm_integral_le_of_norm_le ha.norm
    (Eventually.of_forall fun t => le_of_eq (by rw [norm_mul, mo_chi_norm, one_mul]))

theorem mo_meas_symbol_star (ν : Measure ℝ) (b : ℝ → ℂ) (ξ : ℝ) :
    star (moMeasSymbol ν b ξ) = ∫ s, moChi (s * ξ) * star (b s) ∂ν := by
  rw [moMeasSymbol, ← starRingEnd_apply, ← integral_conj]
  congr 1
  funext s
  rw [map_mul, starRingEnd_apply, starRingEnd_apply, mo_chi_star, neg_neg]

/-- Fubini on `ν × volume` for a continuous kernel dominated by an integrable `g(ξ)`. -/
theorem mo_meas_swap (ν : Measure ℝ) [SFinite ν] (a : ℝ → ℂ) (ha : Integrable a ν)
    (f : ℝ → ℝ → ℂ) (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (g : ℝ → ℝ)
    (hg : Integrable g) (hfg : ∀ t ξ, ‖f t ξ‖ ≤ g ξ) :
    ∫ t, a t * (∫ ξ, f t ξ) ∂ν = ∫ ξ, ∫ t, a t * f t ξ ∂ν := by
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans
    (integral_integral_swap (f := fun t ξ => a t * f t ξ) ?_)
  · exact (integral_const_mul (a t) _).symm
  refine Integrable.mono' (ha.norm.mul_prod hg)
    (ha.aestronglyMeasurable.comp_fst.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun p => ?_)
  show ‖a p.1 * f p.1 p.2‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hfg _ _) (norm_nonneg _)

theorem mo_inner_integral_left (ν : Measure ℝ) {f : ℝ → MoWeightL2} (hf : Integrable f ν)
    (c : MoWeightL2) : inner ℂ (∫ t, f t ∂ν) c = ∫ t, inner ℂ (f t) c ∂ν := by
  rw [← inner_conj_symm (∫ t, f t ∂ν) c, ← integral_inner hf c, ← integral_conj]
  simp_rw [inner_conj_symm]

theorem mo_real_density_continuous (φ : 𝓢(ℝ, ℂ)) : Continuous (moRealDensity φ) := by
  unfold moRealDensity
  exact (𝓕 φ).continuous.norm.pow 2

theorem mo_real_density_nonneg (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 0 ≤ moRealDensity φ ξ := by
  unfold moRealDensity
  positivity

theorem mo_meas_pair_integrable (ν : Measure ℝ) (φ : 𝓢(ℝ, ℂ)) (a b : ℝ → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    Integrable fun ξ => (moRealDensity φ ξ : ℂ) *
      (star (moMeasSymbol ν b ξ) * moMeasSymbol ν a ξ) :=
  (mo_real_density_integrable φ).ofReal.mul_bdd
    ((mo_meas_symbol_continuous ν b hb).star.mul
      (mo_meas_symbol_continuous ν a ha)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => by
      rw [norm_mul, norm_star]
      exact mul_le_mul (mo_meas_symbol_norm_le ν b hb ξ) (mo_meas_symbol_norm_le ν a ha ξ)
        (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))

/-- **Kernel of the measure protocol** (Plancherel and two Fubini swaps): for Schwartz `φ`,
`⟨∫ b(s) T_s φ dν, ∫ a(t) T_t φ dν⟩ = ∫ |φ̂(ξ)|² conj(b̂(ξ)) â(ξ) dξ`. -/
theorem mo_meas_inner (ν : Measure ℝ) [SFinite ν] (φ : 𝓢(ℝ, ℂ)) (a b : ℝ → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    inner ℂ (moMeasApply ν b (φ.toLp 2)) (moMeasApply ν a (φ.toLp 2)) =
      ∫ ξ, (moRealDensity φ ξ : ℂ) * (star (moMeasSymbol ν b ξ) * moMeasSymbol ν a ξ) := by
  set ψ : MoWeightL2 := φ.toLp 2 with hψ
  have hdens : ∀ ξ, ‖(moRealDensity φ ξ : ℂ)‖ = moRealDensity φ ξ := fun ξ => by
    rw [Complex.norm_real, Real.norm_of_nonneg (mo_real_density_nonneg φ ξ)]
  have hbstar : Integrable (fun s => star (b s)) ν :=
    Integrable.mono' hb.norm (continuous_star.comp_aestronglyMeasurable hb.aestronglyMeasurable)
      (Eventually.of_forall fun s => le_of_eq (norm_star _))
  have hinner : ∀ t, inner ℂ (moMeasApply ν b ψ) (moShiftL2 t ψ) =
      ∫ ξ, ((moRealDensity φ ξ : ℂ) * star (moMeasSymbol ν b ξ)) * moChi (-(t * ξ)) := by
    intro t
    rw [moMeasApply, mo_inner_integral_left ν (mo_meas_smul_integrable ν b hb ψ)]
    have h1 : ∀ s, inner ℂ (b s • moShiftL2 s ψ) (moShiftL2 t ψ) =
        star (b s) * ∫ ξ, (moRealDensity φ ξ : ℂ) * moChi ((s - t) * ξ) := fun s => by
      rw [inner_smul_left, starRingEnd_apply, ← mo_real_coeff_fourier φ t s]
      rfl
    simp_rw [h1]
    rw [mo_meas_swap ν _ hbstar (fun s ξ => (moRealDensity φ ξ : ℂ) * moChi ((s - t) * ξ))
      (by
        refine (Complex.continuous_ofReal.comp
          ((mo_real_density_continuous φ).comp continuous_snd)).mul ?_
        unfold moChi
        fun_prop)
      (moRealDensity φ) (mo_real_density_integrable φ)
      (fun s ξ => le_of_eq (by rw [norm_mul, mo_chi_norm, mul_one, hdens]))]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have h2 : ∀ s, star (b s) * ((moRealDensity φ ξ : ℂ) * moChi ((s - t) * ξ)) =
        ((moRealDensity φ ξ : ℂ) * moChi (-(t * ξ))) * (moChi (s * ξ) * star (b s)) :=
      fun s => by
        rw [show (s - t) * ξ = s * ξ + -(t * ξ) by ring, mo_chi_add]
        ring
    simp only [h2]
    rw [integral_const_mul, ← mo_meas_symbol_star]
    ring
  have hA : moMeasApply ν a ψ = ∫ t, a t • moShiftL2 t ψ ∂ν := rfl
  rw [hA, ← integral_inner (mo_meas_smul_integrable ν a ha ψ) (moMeasApply ν b ψ)]
  simp_rw [inner_smul_right, hinner]
  rw [mo_meas_swap ν a ha
    (fun t ξ => ((moRealDensity φ ξ : ℂ) * star (moMeasSymbol ν b ξ)) * moChi (-(t * ξ)))
    (by
      refine ((Complex.continuous_ofReal.comp
        ((mo_real_density_continuous φ).comp continuous_snd)).mul
        ((mo_meas_symbol_continuous ν b hb).star.comp continuous_snd)).mul ?_
      unfold moChi
      fun_prop)
    (fun ξ => moRealDensity φ ξ * ∫ s, ‖b s‖ ∂ν)
    ((mo_real_density_integrable φ).mul_const _)
    (fun t ξ => by
      rw [norm_mul, norm_mul, mo_chi_norm, mul_one, norm_star, hdens]
      exact mul_le_mul_of_nonneg_left (mo_meas_symbol_norm_le ν b hb ξ)
        (mo_real_density_nonneg φ ξ))]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h3 : ∀ t, a t * (((moRealDensity φ ξ : ℂ) * star (moMeasSymbol ν b ξ)) *
      moChi (-(t * ξ))) =
      ((moRealDensity φ ξ : ℂ) * star (moMeasSymbol ν b ξ)) * (moChi (-(t * ξ)) * a t) :=
    fun t => by ring
  simp only [h3]
  rw [integral_const_mul]
  change _ * moMeasSymbol ν a ξ = _
  ring

omit [DecidableEq Y] in
theorem mo_meas_entry_expand (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ) (φ : 𝓢(ℝ, ℂ))
    (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    (moRealDensity φ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' =
      ∑ x, ∑ x', M x x' * ((moRealDensity φ ξ : ℂ) *
        (star (moMeasSymbol ν (fun t => A t y' x') ξ) * moMeasSymbol ν (fun t => A t y x) ξ)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, moMeasBlock, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

omit [DecidableEq Y] in
theorem mo_meas_entry_integrable (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (φ : 𝓢(ℝ, ℂ)) (M : Matrix Y Y ℂ) (y y' : Y) :
    Integrable fun ξ =>
      (moRealDensity φ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  simp_rw [mo_meas_entry_expand]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ =>
    (mo_meas_pair_integrable ν φ _ _ (hA y x) (hA y' x')).const_mul _

/-- **Lebesgue-integral mixture of unitaries for a displacement measure** (Suppl. Result 1,
eq. (73)): entrywise, `Tr_W(U (M ⊗ |φ⟩⟨φ|) U†) = ∫ |φ̂(ξ)|² u_ξ M u_ξ† dξ` for Schwartz `φ`. -/
theorem mo_meas_mixture (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (φ : 𝓢(ℝ, ℂ)) (M : Matrix Y Y ℂ) (y y' : Y) :
    moMeasOutput ν A (φ.toLp 2) M y y' =
      ∫ ξ, (moRealDensity φ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  have hint : ∀ x ∈ (univ : Finset Y), Integrable (fun ξ => ∑ x', M x x' *
      ((moRealDensity φ ξ : ℂ) * (star (moMeasSymbol ν (fun t => A t y' x') ξ) *
        moMeasSymbol ν (fun t => A t y x) ξ))) := fun x _ =>
    integrable_finsetSum _ fun x' _ =>
      (mo_meas_pair_integrable ν φ _ _ (hA y x) (hA y' x')).const_mul _
  simp_rw [mo_meas_entry_expand]
  rw [integral_finsetSum _ hint]
  simp only [moMeasOutput, Matrix.sum_apply, Matrix.smul_apply, moWeightTraceRankOne,
    Matrix.of_apply, smul_eq_mul, mo_meas_op_single]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hint' : ∀ x' ∈ (univ : Finset Y), Integrable (fun ξ => M x x' *
      ((moRealDensity φ ξ : ℂ) * (star (moMeasSymbol ν (fun t => A t y' x') ξ) *
        moMeasSymbol ν (fun t => A t y x) ξ))) := fun x' _ =>
    (mo_meas_pair_integrable ν φ _ _ (hA y x) (hA y' x')).const_mul _
  rw [integral_finsetSum _ hint']
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [integral_const_mul, mo_meas_inner ν φ _ _ (hA y x) (hA y' x')]

theorem mo_meas_apply_norm_le (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν)
    (ψ : MoWeightL2) : ‖moMeasApply ν a ψ‖ ≤ (∫ t, ‖a t‖ ∂ν) * ‖ψ‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (ha.norm.mul_const _)
    (Eventually.of_forall fun t => le_of_eq (by rw [norm_smul, LinearIsometry.norm_map]))

theorem mo_meas_apply_continuous (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν) :
    Continuous (moMeasApply ν a) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (∫ t, ‖a t‖ ∂ν))
    fun ψ ψ' => ?_).continuous
  have hsub : moMeasApply ν a ψ - moMeasApply ν a ψ' = moMeasApply ν a (ψ - ψ') := by
    rw [moMeasApply, moMeasApply, moMeasApply, ← integral_sub (mo_meas_smul_integrable ν a ha ψ)
      (mo_meas_smul_integrable ν a ha ψ')]
    congr 1
    funext t
    rw [map_sub, smul_sub]
  rw [dist_eq_norm, dist_eq_norm, hsub,
    Real.coe_toNNReal _ (integral_nonneg fun _ => norm_nonneg _)]
  exact mo_meas_apply_norm_le ν a ha _

/-- Exact conservation and a displacement cap on the support give the support form of the work
cap. -/
theorem mo_meas_cap_of_cons {σ ι : Type*} (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (ε : σ → ℝ) (E : ι → ℝ) {w : ℝ}
    (hCons : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -t)
    (hSupp : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 → -t ≤ w) (y x : σ × ι)
    (hyx : w < moJointEnergy ε E y - moJointEnergy ε E x) : ∀ᵐ t ∂ν, A t y x = 0 := by
  filter_upwards [hCons, hSupp] with t h1 h2
  by_contra hne
  linarith [h1 y x hne, h2 y x hne]

/-- **Obstruction 1**: if `ν` gives no mass to points, exact conservation forces `u_ξ = 0`. -/
theorem mo_meas_cons_block_zero {σ ι : Type*} [Fintype σ] [Fintype ι] (ν : Measure ℝ)
    [NullSingletonClass ν] (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (ε : σ → ℝ) (E : ι → ℝ)
    (hCons : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -t) (ξ : ℝ) :
    moMeasBlock ν A ξ = 0 := by
  ext y x
  rw [moMeasBlock, Matrix.of_apply, moMeasSymbol, Matrix.zero_apply]
  refine integral_eq_zero_of_ae ?_
  have hne : ∀ᵐ t ∂ν, t ≠ moJointEnergy ε E x - moJointEnergy ε E y :=
    ae_iff.2 (by
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      exact measure_singleton _)
  filter_upwards [hCons, hne] with t h1 h2
  by_cases h : A t y x = 0
  · simp [h]
  · exact absurd (show t = _ by linarith [h1 y x h]) h2

theorem mo_meas_cons_not_unitary {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] [Nonempty σ] [Nonempty ι] (ν : Measure ℝ) [NullSingletonClass ν]
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (ε : σ → ℝ) (E : ι → ℝ)
    (hCons : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -t) (ξ : ℝ) :
    moMeasBlock ν A ξ ∉ Matrix.unitaryGroup (σ × ι) ℂ := by
  rw [mo_meas_cons_block_zero ν A ε E hCons ξ]
  intro h
  have h1 := Matrix.mem_unitaryGroup_iff'.1 h
  rw [mul_zero] at h1
  obtain ⟨s⟩ := ‹Nonempty σ›
  obtain ⟨b⟩ := ‹Nonempty ι›
  have h2 := congrFun (congrFun h1 (s, b)) (s, b)
  simp at h2

/-- **Obstruction 2 (Riemann–Lebesgue)**: a pure displacement density (`ν = volume`) never
gives unitary `u_ξ` for every `ξ`. -/
theorem mo_meas_density_not_unitary [Nonempty Y] (A : ℝ → Matrix Y Y ℂ) :
    ¬ ∀ ξ, moMeasBlock volume A ξ ∈ Matrix.unitaryGroup Y ℂ := by
  intro hU
  obtain ⟨x⟩ := ‹Nonempty Y›
  have hcol : ∀ ξ, ∑ y, ‖moMeasBlock volume A ξ y x‖ ^ 2 = 1 := fun ξ => by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1 (hU ξ)) x) x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
    have h2 : ((∑ y, ‖moMeasBlock volume A ξ y x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h]
      push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    exact_mod_cast h2
  have hlim : ∀ y, Tendsto (fun ξ => moMeasBlock volume A ξ y x) (cocompact ℝ) (𝓝 0) :=
    fun y => by
      refine (Real.zero_at_infty_fourier (fun t => A t y x)).congr fun ξ => ?_
      rw [Real.fourier_real_eq_integral_exp_smul, moMeasBlock, Matrix.of_apply, moMeasSymbol]
      congr 1
      funext t
      rw [smul_eq_mul, moChi]
      congr 3
      push_cast
      ring
  have hsum : Tendsto (fun ξ => ∑ y, ‖moMeasBlock volume A ξ y x‖ ^ 2) (cocompact ℝ) (𝓝 0) := by
    simpa using tendsto_finsetSum (univ : Finset Y) fun y _ => ((hlim y).norm.pow 2)
  simp_rw [hcol] at hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum)

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

theorem mo_meas_excited_eq_integral (ν : Measure ℝ) [SFinite ν] (G : Finset σ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (φ : 𝓢(ℝ, ℂ)) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G (moMeasOutput ν A (φ.toLp 2) M) =
      ∫ ξ, moRealDensity φ ξ *
        moQuantumExcited G (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) := by
  simp_rw [mo_quantum_excited_eq_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun y _ =>
    ((mo_meas_entry_integrable ν A hA φ M y y).re).congr (Eventually.of_forall fun ξ => by
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mo_meas_mixture ν A hA, ← RCLike.re_to_complex,
    ← integral_re (mo_meas_entry_integrable ν A hA φ M y y)]
  congr 1
  funext ξ
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]

theorem mo_meas_excited_integrable (ν : Measure ℝ) (G : Finset σ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (φ : 𝓢(ℝ, ℂ)) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    Integrable fun ξ => moRealDensity φ ξ *
      moQuantumExcited G (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) := by
  simp_rw [mo_quantum_excited_eq_sum, Finset.mul_sum]
  refine integrable_finsetSum _ fun y _ => ?_
  refine ((mo_meas_entry_integrable ν A hA φ M y y).re).congr (Eventually.of_forall fun ξ => ?_)
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]

/-- Round 8's unitary floor for each `u_ξ`, under the support form of the work cap. -/
theorem mo_meas_block_floor [Nonempty ι] (ν : Measure ℝ) (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hCap : ∀ y x, w < moJointEnergy ε E y - moJointEnergy ε E x → ∀ᵐ t ∂ν, A t y x = 0)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) (ξ : ℝ) :
    moExcitedFloor β E G lamMin J w X ≤ moQuantumExcited G
      (moMeasBlock ν A ξ * (ρS ⊗ₖ moBathGibbs β E) * (moMeasBlock ν A ξ)ᴴ) :=
  mo_unitary_excited_population_floor ε E G ρS _ hβ hlamMin hLoewner (hUnit ξ) hGround hTop
    fun y x h => by
      by_contra hlt
      refine h ?_
      rw [moMeasBlock, Matrix.of_apply, moMeasSymbol]
      exact integral_eq_zero_of_ae ((hCap y x (not_le.1 hlt)).mono fun t ht => by simp [ht])

theorem mo_meas_floor_schwartz [Nonempty ι] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ)
    (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (φ : 𝓢(ℝ, ℂ)) {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hCap : ∀ y x, w < moJointEnergy ε E y - moJointEnergy ε E x → ∀ᵐ t ∂ν, A t y x = 0)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    ‖φ.toLp 2‖ ^ 2 * moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moMeasOutput ν A (φ.toLp 2) (ρS ⊗ₖ moBathGibbs β E)) := by
  rw [mo_meas_excited_eq_integral ν G A hA, ← mo_real_density_integral, ← integral_mul_const]
  refine integral_mono ((mo_real_density_integrable φ).mul_const _)
    (mo_meas_excited_integrable ν G A hA φ _) fun ξ => ?_
  exact mul_le_mul_of_nonneg_left (mo_meas_block_floor ν ε E G ρS A hβ hlamMin hLoewner hUnit
    hCap hGround hTop ξ) (sq_nonneg _)

theorem mo_meas_output_excited_continuous (ν : Measure ℝ) (G : Finset σ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (M : Matrix (σ × ι) (σ × ι) ℂ) :
    Continuous fun ψ : MoWeightL2 => moQuantumExcited G (moMeasOutput ν A ψ M) := by
  refine (mo_quantum_excited_continuous G).comp (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun x' _ => (continuous_matrix fun y y' => ?_).const_smul (M x x'))
  simp only [moWeightTraceRankOne, Matrix.of_apply, mo_meas_op_single]
  exact (mo_meas_apply_continuous ν _ (hA y' x')).inner (mo_meas_apply_continuous ν _ (hA y x))

/-- **Counting floor for a displacement measure** (arXiv v4 assumption (iii), Suppl. eq. (68)
with `A_x dx` a matrix-valued measure): every unit weight state `ψ ∈ L²(ℝ)`. -/
theorem mo_meas_floor [Nonempty ι] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (ψ : MoWeightL2)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hCap : ∀ y x, w < moJointEnergy ε E y - moJointEnergy ε E x → ∀ᵐ t ∂ν, A t y x = 0)
    (hψ : ‖ψ‖ = 1) (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moMeasOutput ν A ψ (ρS ⊗ₖ moBathGibbs β E)) := by
  have h : ‖ψ‖ ^ 2 * moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moMeasOutput ν A ψ (ρS ⊗ₖ moBathGibbs β E)) := by
    refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top).induction_on ψ ?_ fun φ => ?_
    · exact isClosed_le ((continuous_norm.pow 2).mul continuous_const)
        (mo_meas_output_excited_continuous ν G A hA _)
    · simpa using mo_meas_floor_schwartz ν ε E G ρS A φ (X := X) hβ hlamMin hLoewner hA hUnit
        hCap hGround hTop
  rwa [hψ, one_pow, one_mul] at h

/-- The floor under exact conservation and a displacement cap on the support of `ν`. -/
theorem mo_meas_floor_conserving [Nonempty ι] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ)
    (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (ψ : MoWeightL2) {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hCons : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -t)
    (hSupp : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 → -t ≤ w)
    (hψ : ‖ψ‖ = 1) (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moMeasOutput ν A ψ (ρS ⊗ₖ moBathGibbs β E)) :=
  mo_meas_floor ν ε E G ρS A ψ hβ hlamMin hLoewner hA hUnit
    (fun y x hyx => mo_meas_cap_of_cons ν A ε E hCons hSupp y x hyx) hψ hGround hTop

/-- Final-temperature bound for a displacement measure and a pure weight state. -/
theorem mo_meas_final_temperature_lower_bound [Nonempty ι] (ν : Measure ℝ) [SFinite ν]
    (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ) (ρS : Matrix σ σ ℂ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (ψ : MoWeightL2)
    {β Δ J w X lamMin T' : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hCap : ∀ y x, w < moJointEnergy ε E y - moJointEnergy ε E x → ∀ᵐ t ∂ν, A t y x = 0)
    (hψ : ‖ψ‖ = 1) (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0)
    (hGap : ∀ s ∉ G, Δ ≤ ε s) (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G (moMeasOutput ν A ψ (ρS ⊗ₖ moBathGibbs β E)) =
      moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_meas_floor ν ε E G ρS A ψ hβ hlamMin hLoewner hA hUnit hCap hψ hGround
      hTop).trans hFinal.le)).2

end MeasureWeight

end Coelestis.Thermodynamics
