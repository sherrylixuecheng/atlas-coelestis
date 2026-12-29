import CoelestisStatements.Thermodynamics.CoolingRealLineWeight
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
  sorry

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
    (ψ : MoWeightL2) : Integrable (fun t => a t • moShiftL2 t ψ) ν := by
  sorry

theorem mo_meas_apply_zero (ν : Measure ℝ) (a : ℝ → ℂ) : moMeasApply ν a 0 = 0 := by
  sorry

theorem mo_meas_op_single (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2) (x y : Y) :
    moMeasOp ν A (Pi.single x ψ) y = moMeasApply ν (fun t => A t y x) ψ := by
  sorry

omit [DecidableEq Y] in
/-- **`U` on a simple tensor**: `U (v ⊗ ψ) = ∫ (A_t v) ⊗ T_t ψ dν(t)`. -/
theorem mo_meas_op_simple (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (v : Y → ℂ) (ψ : MoWeightL2) (y : Y) :
    moMeasOp ν A (fun x => v x • ψ) y = ∫ t, (A t *ᵥ v) y • moShiftL2 t ψ ∂ν := by
  sorry

theorem mo_meas_symbol_continuous (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν) :
    Continuous (moMeasSymbol ν a) := by
  sorry

theorem mo_meas_symbol_norm_le (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν) (ξ : ℝ) :
    ‖moMeasSymbol ν a ξ‖ ≤ ∫ t, ‖a t‖ ∂ν := by
  sorry

theorem mo_meas_symbol_star (ν : Measure ℝ) (b : ℝ → ℂ) (ξ : ℝ) :
    star (moMeasSymbol ν b ξ) = ∫ s, moChi (s * ξ) * star (b s) ∂ν := by
  sorry

/-- Fubini on `ν × volume` for a continuous kernel dominated by an integrable `g(ξ)`. -/
theorem mo_meas_swap (ν : Measure ℝ) [SFinite ν] (a : ℝ → ℂ) (ha : Integrable a ν)
    (f : ℝ → ℝ → ℂ) (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (g : ℝ → ℝ)
    (hg : Integrable g) (hfg : ∀ t ξ, ‖f t ξ‖ ≤ g ξ) :
    ∫ t, a t * (∫ ξ, f t ξ) ∂ν = ∫ ξ, ∫ t, a t * f t ξ ∂ν := by
  sorry

theorem mo_inner_integral_left (ν : Measure ℝ) {f : ℝ → MoWeightL2} (hf : Integrable f ν)
    (c : MoWeightL2) : inner ℂ (∫ t, f t ∂ν) c = ∫ t, inner ℂ (f t) c ∂ν := by
  sorry

theorem mo_real_density_continuous (φ : 𝓢(ℝ, ℂ)) : Continuous (moRealDensity φ) := by
  sorry

theorem mo_real_density_nonneg (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 0 ≤ moRealDensity φ ξ := by
  sorry

theorem mo_meas_pair_integrable (ν : Measure ℝ) (φ : 𝓢(ℝ, ℂ)) (a b : ℝ → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    Integrable fun ξ => (moRealDensity φ ξ : ℂ) *
      (star (moMeasSymbol ν b ξ) * moMeasSymbol ν a ξ) := by
  sorry

/-- **Kernel of the measure protocol** (Plancherel and two Fubini swaps): for Schwartz `φ`,
`⟨∫ b(s) T_s φ dν, ∫ a(t) T_t φ dν⟩ = ∫ |φ̂(ξ)|² conj(b̂(ξ)) â(ξ) dξ`. -/
theorem mo_meas_inner (ν : Measure ℝ) [SFinite ν] (φ : 𝓢(ℝ, ℂ)) (a b : ℝ → ℂ)
    (ha : Integrable a ν) (hb : Integrable b ν) :
    inner ℂ (moMeasApply ν b (φ.toLp 2)) (moMeasApply ν a (φ.toLp 2)) =
      ∫ ξ, (moRealDensity φ ξ : ℂ) * (star (moMeasSymbol ν b ξ) * moMeasSymbol ν a ξ) := by
  sorry

omit [DecidableEq Y] in
theorem mo_meas_entry_expand (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ) (φ : 𝓢(ℝ, ℂ))
    (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    (moRealDensity φ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' =
      ∑ x, ∑ x', M x x' * ((moRealDensity φ ξ : ℂ) *
        (star (moMeasSymbol ν (fun t => A t y' x') ξ) * moMeasSymbol ν (fun t => A t y x) ξ)) := by
  sorry

omit [DecidableEq Y] in
theorem mo_meas_entry_integrable (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (φ : 𝓢(ℝ, ℂ)) (M : Matrix Y Y ℂ) (y y' : Y) :
    Integrable fun ξ =>
      (moRealDensity φ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  sorry

/-- **Lebesgue-integral mixture of unitaries for a displacement measure** (Suppl. Result 1,
eq. (73)): entrywise, `Tr_W(U (M ⊗ |φ⟩⟨φ|) U†) = ∫ |φ̂(ξ)|² u_ξ M u_ξ† dξ` for Schwartz `φ`. -/
theorem mo_meas_mixture (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (φ : 𝓢(ℝ, ℂ)) (M : Matrix Y Y ℂ) (y y' : Y) :
    moMeasOutput ν A (φ.toLp 2) M y y' =
      ∫ ξ, (moRealDensity φ ξ : ℂ) * (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) y y' := by
  sorry

theorem mo_meas_apply_norm_le (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν)
    (ψ : MoWeightL2) : ‖moMeasApply ν a ψ‖ ≤ (∫ t, ‖a t‖ ∂ν) * ‖ψ‖ := by
  sorry

theorem mo_meas_apply_continuous (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν) :
    Continuous (moMeasApply ν a) := by
  sorry

/-- Exact conservation and a displacement cap on the support give the support form of the work
cap. -/
theorem mo_meas_cap_of_cons {σ ι : Type*} (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (ε : σ → ℝ) (E : ι → ℝ) {w : ℝ}
    (hCons : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -t)
    (hSupp : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 → -t ≤ w) (y x : σ × ι)
    (hyx : w < moJointEnergy ε E y - moJointEnergy ε E x) : ∀ᵐ t ∂ν, A t y x = 0 := by
  sorry

/-- **Obstruction 1**: if `ν` gives no mass to points, exact conservation forces `u_ξ = 0`. -/
theorem mo_meas_cons_block_zero {σ ι : Type*} [Fintype σ] [Fintype ι] (ν : Measure ℝ)
    [NullSingletonClass ν] (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (ε : σ → ℝ) (E : ι → ℝ)
    (hCons : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -t) (ξ : ℝ) :
    moMeasBlock ν A ξ = 0 := by
  sorry

theorem mo_meas_cons_not_unitary {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] [Nonempty σ] [Nonempty ι] (ν : Measure ℝ) [NullSingletonClass ν]
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (ε : σ → ℝ) (E : ι → ℝ)
    (hCons : ∀ᵐ t ∂ν, ∀ y x, A t y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -t) (ξ : ℝ) :
    moMeasBlock ν A ξ ∉ Matrix.unitaryGroup (σ × ι) ℂ := by
  sorry

/-- **Obstruction 2 (Riemann–Lebesgue)**: a pure displacement density (`ν = volume`) never
gives unitary `u_ξ` for every `ξ`. -/
theorem mo_meas_density_not_unitary [Nonempty Y] (A : ℝ → Matrix Y Y ℂ) :
    ¬ ∀ ξ, moMeasBlock volume A ξ ∈ Matrix.unitaryGroup Y ℂ := by
  sorry

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

theorem mo_meas_excited_eq_integral (ν : Measure ℝ) [SFinite ν] (G : Finset σ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (φ : 𝓢(ℝ, ℂ)) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G (moMeasOutput ν A (φ.toLp 2) M) =
      ∫ ξ, moRealDensity φ ξ *
        moQuantumExcited G (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) := by
  sorry

theorem mo_meas_excited_integrable (ν : Measure ℝ) (G : Finset σ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (φ : 𝓢(ℝ, ℂ)) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    Integrable fun ξ => moRealDensity φ ξ *
      moQuantumExcited G (moMeasBlock ν A ξ * M * (moMeasBlock ν A ξ)ᴴ) := by
  sorry

/-- Round 8's unitary floor for each `u_ξ`, under the support form of the work cap. -/
theorem mo_meas_block_floor [Nonempty ι] (ν : Measure ℝ) (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup (σ × ι) ℂ)
    (hCap : ∀ y x, w < moJointEnergy ε E y - moJointEnergy ε E x → ∀ᵐ t ∂ν, A t y x = 0)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) (ξ : ℝ) :
    moExcitedFloor β E G lamMin J w X ≤ moQuantumExcited G
      (moMeasBlock ν A ξ * (ρS ⊗ₖ moBathGibbs β E) * (moMeasBlock ν A ξ)ᴴ) := by
  sorry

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
  sorry

theorem mo_meas_output_excited_continuous (ν : Measure ℝ) (G : Finset σ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (M : Matrix (σ × ι) (σ × ι) ℂ) :
    Continuous fun ψ : MoWeightL2 => moQuantumExcited G (moMeasOutput ν A ψ M) := by
  sorry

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
  sorry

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
      moQuantumExcited G (moMeasOutput ν A ψ (ρS ⊗ₖ moBathGibbs β E)) := by
  sorry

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
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' := by
  sorry

end MeasureWeight

end Coelestis.Thermodynamics
