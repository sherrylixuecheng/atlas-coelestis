import Coelestis.Thermodynamics.CoolingLadderInfiniteWeight
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
/-!
# TH-35 · Real-line weight with finitely many displacements; `hDiag` from positivity

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4,
assumption (iii) (the weight has Hamiltonian `H_W = ∫ x |x⟩⟨x| dx` on `L²(ℝ)`), eq. (6)
(`[U, Π] = 0`, `e^{ixΠ}` the translation by `x`) and Supplementary Result 1 (Suppl. eqs. (68)–(73):
`U = ∫ dx A_x ⊗ e^{ixΠ}`, `u_k = ∫ dx A_x e^{ikx}`, `p(k) = ⟨k|σ|k⟩`, reduced map
`∫ dk p(k) u_k ρ u_k†`).

**Part 1 (`hDiag` from positivity).** For a weight state `ρ` on `ℤ` whose finite principal
submatrices are positive semidefinite, `|ρ_{ab}| ≤ (ρ_aa + ρ_bb)/2` (the `2 × 2` principal minor,
`mo_ladder_psd_entry_le`), so with `Σ ρ_kk = 1` every diagonal `k ↦ ρ_{k,k+e}` is absolutely
summable (`mo_ladder_diag_summable`). `mo_ladder_floor_infinite_psd` is round 13's floor without
the hypothesis `hDiag`.

**Part 2 (real-line weight).** The weight is `L²(ℝ)` (`MoWeightL2`) with energy equal to position.
The protocol is `U = Σ_{d ∈ D} V_d ⊗ T_d` for a finite set `D ⊂ ℝ` of real displacements, `T_d` the
translation `(T_d ψ)(x) = ψ(x − d)` (`moShiftL2`, a linear isometry of `L²(ℝ)`); this is Suppl.
eq. (68) with `A_x = Σ_d δ(x − d) V_d`. Explicit hypotheses:
* `hUnit`: `Σ_{d,d' ∈ D, d' − d = e} V_d† V_{d'} = δ_{e0} 1` for every real `e` (the block form of
  `U†U = 1`, as in round 11);
* `hCons`: `V_d y x ≠ 0 → E_SB(y) − E_SB(x) = −d` (exact conservation `[U, H_SB + x̂] = 0`: since
  `[x̂, T_d] = d T_d`, it reads `[H_SB, V_d] = −d V_d` for distinct `d`, as in round 11);
* `hDw`: `−d ≤ w` for `d ∈ D` (work cap, arXiv v4 eq. (5));
* the weight is in a pure state `ψ ∈ L²(ℝ)`, `‖ψ‖ = 1` (finite mixtures in
  `mo_real_floor_mixture`).

The reduced output (`moRealOutput`) is `Tr_W(U (M ⊗ |ψ⟩⟨ψ|) U†)`, computed from the rank-one
rule `Tr_W |Φ⟩⟨Θ| = [⟨Θ_{y'}, Φ_y⟩]_{y y'}` (`moWeightTraceRankOne`) and linearity in `M`.

Results.
* `mo_real_output_kernel`: the output is `Σ_{d,d'} c_{dd'} V_d M V_{d'}†`,
  `c_{dd'} = ⟨T_{d'} ψ, T_d ψ⟩`.
* `mo_real_coeff_fourier` (Plancherel, Mathlib's Fourier transform `𝓕 φ(ξ) = ∫ e^{−2πixξ} φ(x) dx`):
  for a Schwartz `ψ = φ`, `c_{dd'} = ∫ |φ̂(ξ)|² e^{2πi(d'−d)ξ} dξ`.
* `mo_real_mixture`: entrywise, the output is the Lebesgue integral
  `∫ |φ̂(ξ)|² (u_ξ M u_ξ†) dξ` with `u_ξ = Σ_d e^{−2πidξ} V_d` (`moRealBlock`), unitary for every `ξ`
  (`mo_real_block_unitary`). This is Suppl. eq. (73) with `k = −2πξ`, `p = |φ̂|²`.
* `mo_real_floor_schwartz`: `‖φ‖² · floor ≤ final excited population` (each `u_ξ` obeys round 8's
  unitary floor; integrate against `|φ̂|²`, total mass `‖φ‖²` by Plancherel).
* `mo_real_floor`: the floor for every `ψ ∈ L²(ℝ)` with `‖ψ‖ = 1`, by density of Schwartz functions
  in `L²` (both sides are continuous in `ψ`). `mo_real_final_temperature_lower_bound`: the
  temperature bound. `mo_real_floor_mixture`: finite mixtures of pure weight states.

Route. The integral route was chosen: the floor needs only the scalar
`moQuantumExcited`, so the integral reduction is a scalar `integral_mono` against the density,
with no Bochner integral of matrices; approximating the integral by finite quadratures would need
uniform error bounds for incommensurate displacements. The mixture identity is proved for
Schwartz `ψ`; for general `ψ ∈ L²` only the floor (by density) is proved.

Not covered: `U` with a continuous displacement density `A_x`; a derivation of `hCons` from the
operator commutator on `L²(ℝ)`; the mixture identity for non-Schwartz `ψ`; mixed weight states
beyond finite mixtures. The `L²` model and proofs are our own.

Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform SchwartzMap ENNReal
namespace Coelestis.Thermodynamics

section LadderDiag

/-- `2 × 2` principal minor bound: `|ρ_{ab}| ≤ (ρ_aa + ρ_bb)/2` for a positive weight state. -/
theorem mo_ladder_psd_entry_le (ρ : ℤ → ℤ → ℂ)
    (hPSD : ∀ s : Finset ℤ, (moLadderTrunc ρ s).PosSemidef) (a b : ℤ) :
    ‖ρ a b‖ ≤ ((ρ a a).re + (ρ b b).re) / 2 := by
  have hdiag : ∀ k, 0 ≤ (ρ k k).re ∧ (ρ k k).im = 0 := fun k => by
    have h := (hPSD {k}).diag_nonneg (i := ⟨k, Finset.mem_singleton_self k⟩)
    simp only [moLadderTrunc, Matrix.of_apply] at h
    exact ⟨(Complex.le_def.1 h).1, ((Complex.le_def.1 h).2).symm⟩
  by_cases hab : a = b
  · subst hab
    have hz : ρ a a = (((ρ a a).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [(hdiag a).2])
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (hdiag a).1, Complex.ofReal_re]
    linarith
  set z := ρ a b with hzdef
  have hmem : ∀ i : Fin 2, ![a, b] i ∈ ({a, b} : Finset ℤ) := fun i => by
    fin_cases i <;> simp
  have hB := (hPSD {a, b}).submatrix fun i : Fin 2 => (⟨![a, b] i, hmem i⟩ : ({a, b} : Finset ℤ))
  have hherm := (hPSD {a, b}).1.apply ⟨b, hmem 1⟩ ⟨a, hmem 0⟩
  simp only [moLadderTrunc, Matrix.of_apply] at hherm
  have h := hB.re_dotProduct_nonneg ![(‖z‖ : ℂ), -(star z)]
  have hzz : star z * z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hval : star ![(‖z‖ : ℂ), -(star z)] ⬝ᵥ ((moLadderTrunc ρ {a, b}).submatrix
      (fun i : Fin 2 => (⟨![a, b] i, hmem i⟩ : ({a, b} : Finset ℤ)))
      (fun i : Fin 2 => (⟨![a, b] i, hmem i⟩ : ({a, b} : Finset ℤ))) *ᵥ
        ![(‖z‖ : ℂ), -(star z)]) =
      ((‖z‖ ^ 2 * ((ρ a a).re + (ρ b b).re) - 2 * ‖z‖ ^ 3 : ℝ) : ℂ) := by
    have ha : ρ a a = (((ρ a a).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [(hdiag a).2])
    have hb : ρ b b = (((ρ b b).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [(hdiag b).2])
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.submatrix_apply, moLadderTrunc,
      Matrix.of_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.star_def, Complex.conj_ofReal]
    rw [← hherm, ← hzdef]
    simp only [← Complex.star_def, star_neg, star_star]
    rw [ha, hb]
    push_cast
    linear_combination ((((ρ b b).re : ℝ) : ℂ) - 2 * (‖z‖ : ℂ)) * hzz
  rw [hval] at h
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h
  have hn := norm_nonneg z
  rcases hn.lt_or_eq with hpos | hzero
  · have h2 : 0 < ‖z‖ ^ 2 := by positivity
    nlinarith [h, h2]
  · rw [← hzero]
    linarith [(hdiag a).1, (hdiag b).1]

/-- Positivity and trace one give summable diagonals `k ↦ ρ_{k,k+e}` (round 13's `hDiag`). -/
theorem mo_ladder_diag_summable (ρ : ℤ → ℤ → ℂ)
    (hPSD : ∀ s : Finset ℤ, (moLadderTrunc ρ s).PosSemidef)
    (hTr : HasSum (fun k => ρ k k) 1) (e : ℤ) : Summable fun k => ρ k (k + e) := by
  have hre : Summable fun k => (ρ k k).re := Complex.reCLM.summable hTr.summable
  have hre' : Summable fun k => (ρ (k + e) (k + e)).re :=
    (Equiv.summable_iff (Equiv.addRight e)).2 hre
  exact Summable.of_norm_bounded ((hre.add hre').div_const 2)
    fun k => mo_ladder_psd_entry_le ρ hPSD k (k + e)

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- **Round 13's floor without `hDiag`**: infinitely supported weight states on the integer
ladder, assuming only positivity of finite principal submatrices and `Σ ρ_kk = 1`. -/
theorem mo_ladder_floor_infinite_psd [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℤ) (V : ℤ → Matrix (σ × ι) (σ × ι) ℂ)
    (εW : ℝ) (ρ : ℤ → ℤ → ℂ)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 →
      moJointEnergy ε E y - moJointEnergy ε E x = -(d * εW))
    (hDw : ∀ d ∈ D, -(d * εW) ≤ w)
    (hPSD : ∀ s : Finset ℤ, (moLadderTrunc ρ s).PosSemidef)
    (hTr : HasSum (fun k => ρ k k) 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moLadderOutputInf D V ρ (ρS ⊗ₖ moBathGibbs β E)) :=
  mo_ladder_floor_infinite ε E G ρS D V εW ρ hβ hlamMin hLoewner hUnit hCons hDw hPSD hTr
    (fun _ _ _ _ => mo_ladder_diag_summable ρ hPSD hTr _) hGround hTop

end LadderDiag

section RealWeight

/-- The weight Hilbert space `L²(ℝ)`. -/
abbrev MoWeightL2 : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- Translation `(T_d ψ)(x) = ψ(x − d)` of `L²(ℝ)`, `e^{idΠ}` of arXiv v4 eq. (6). -/
noncomputable def moShiftL2 (d : ℝ) : MoWeightL2 →ₗᵢ[ℂ] MoWeightL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - d) (measurePreserving_sub_right volume d)

/-- Phase `e^{2πia}`. -/
noncomputable def moChi (a : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * a) * Complex.I)

/-- Weight density `|φ̂(ξ)|²` of a Schwartz weight state. -/
noncomputable def moRealDensity (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) : ℝ := ‖𝓕 φ ξ‖ ^ 2

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `U = Σ_{d ∈ D} V_d ⊗ T_d` on `ℂ^Y ⊗ L²(ℝ) ≅ (Y → L²(ℝ))`. -/
noncomputable def moRealOp (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (Φ : Y → MoWeightL2) :
    Y → MoWeightL2 :=
  fun y => ∑ d ∈ D, ∑ x, V d y x • moShiftL2 d (Φ x)

/-- Partial trace over the weight of the rank-one operator `|Φ⟩⟨Θ|`. -/
noncomputable def moWeightTraceRankOne (Φ Θ : Y → MoWeightL2) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => inner ℂ (Θ y') (Φ y)

/-- Reduced output `Tr_W(U (M ⊗ |ψ⟩⟨ψ|) U†)`, with `M = Σ M_{xx'} |x⟩⟨x'|`. -/
noncomputable def moRealOutput (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2)
    (M : Matrix Y Y ℂ) : Matrix Y Y ℂ :=
  ∑ x, ∑ x', M x x' •
    moWeightTraceRankOne (moRealOp D V (Pi.single x ψ)) (moRealOp D V (Pi.single x' ψ))

/-- Kernel coefficient `c_{dd'} = ⟨T_{d'} ψ, T_d ψ⟩`. -/
noncomputable def moRealCoeff (ψ : MoWeightL2) (d d' : ℝ) : ℂ :=
  inner ℂ (moShiftL2 d' ψ) (moShiftL2 d ψ)

/-- `u_ξ = Σ_{d ∈ D} e^{−2πidξ} V_d`. -/
noncomputable def moRealBlock (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (ξ : ℝ) : Matrix Y Y ℂ :=
  ∑ d ∈ D, moChi (-(d * ξ)) • V d

theorem mo_chi_add (a b : ℝ) : moChi (a + b) = moChi a * moChi b := by
  simp only [moChi, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem mo_chi_star (a : ℝ) : star (moChi a) = moChi (-a) := by
  simp only [moChi]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem mo_chi_zero : moChi 0 = 1 := by simp [moChi]

theorem mo_chi_norm (a : ℝ) : ‖moChi a‖ = 1 := by
  rw [moChi, Complex.norm_exp_ofReal_mul_I]

theorem mo_chi_continuous (c : ℝ) : Continuous fun ξ : ℝ => moChi (c * ξ) := by
  unfold moChi
  fun_prop

theorem mo_real_op_single (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2) (x y : Y) :
    moRealOp D V (Pi.single x ψ) y = ∑ d ∈ D, V d y x • moShiftL2 d ψ := by
  unfold moRealOp
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, map_zero, smul_zero]
  · intro h
    exact absurd (mem_univ x) h

theorem mo_sum_rev4 {α β γ δ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (E : Finset δ) (f : α → β → γ → δ → ℂ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ e ∈ E, f a b c e =
      ∑ e ∈ E, ∑ c ∈ C, ∑ b ∈ B, ∑ a ∈ A, f a b c e := by
  have h1 : ∀ a, ∑ b ∈ B, ∑ c ∈ C, ∑ e ∈ E, f a b c e =
      ∑ e ∈ E, ∑ c ∈ C, ∑ b ∈ B, f a b c e := fun a => by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **Reduced map of the real-line weight**: `Σ_{d,d'} ⟨T_{d'}ψ, T_dψ⟩ V_d M V_{d'}†`. -/
theorem mo_real_output_kernel (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (ψ : MoWeightL2)
    (M : Matrix Y Y ℂ) :
    moRealOutput D V ψ M = ∑ d ∈ D, ∑ d' ∈ D, moRealCoeff ψ d d' • (V d * M * (V d')ᴴ) := by
  ext y y'
  simp only [moRealOutput, moWeightTraceRankOne, mo_real_op_single, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Matrix.mul_apply, Matrix.conjTranspose_apply, moRealCoeff, Finset.mul_sum,
    Finset.sum_mul]
  rw [mo_sum_rev4, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ =>
    Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  rw [starRingEnd_apply]
  ring

/-- Translation of a Schwartz function in `L²`. -/
theorem mo_shift_toLp (φ : 𝓢(ℝ, ℂ)) (d : ℝ) :
    moShiftL2 d (φ.toLp 2) = (SchwartzMap.compSubConstCLM ℂ d φ).toLp 2 := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (φ.toLp 2) (measurePreserving_sub_right volume d)
  have h2 := (measurePreserving_sub_right volume d).quasiMeasurePreserving.ae_eq_comp
    (φ.coeFn_toLp two_ne_zero)
  have h3 := (SchwartzMap.compSubConstCLM ℂ d φ).coeFn_toLp two_ne_zero
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx3, SchwartzMap.compSubConstCLM_apply]
  exact hx1.trans hx2

/-- Fourier transform of a translate: `𝓕(T_d φ)(ξ) = e^{−2πidξ} 𝓕φ(ξ)`. -/
theorem mo_fourier_shift (φ : 𝓢(ℝ, ℂ)) (d ξ : ℝ) :
    𝓕 (SchwartzMap.compSubConstCLM ℂ d φ) ξ = moChi (-(d * ξ)) * 𝓕 φ ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  have h := integral_add_right_eq_self (μ := volume)
    (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
      (SchwartzMap.compSubConstCLM ℂ d φ) v) d
  beta_reduce at h
  rw [← h]
  congr 1
  funext v
  simp only [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, smul_eq_mul, moChi]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Plancherel form of the kernel**: `c_{dd'} = ∫ |φ̂(ξ)|² e^{2πi(d'−d)ξ} dξ`. -/
theorem mo_real_coeff_fourier (φ : 𝓢(ℝ, ℂ)) (d d' : ℝ) :
    moRealCoeff (φ.toLp 2) d d' = ∫ ξ, (moRealDensity φ ξ : ℂ) * moChi ((d' - d) * ξ) := by
  rw [moRealCoeff, mo_shift_toLp, mo_shift_toLp, ← SchwartzMap.inner_fourier_toL2_eq,
    SchwartzMap.inner_toL2_toL2_eq _ _ volume]
  congr 1
  funext ξ
  rw [mo_fourier_shift, mo_fourier_shift, moRealDensity, RCLike.inner_apply', starRingEnd_apply,
    star_mul', mo_chi_star]
  have hzz : star (𝓕 φ ξ) * 𝓕 φ ξ = ((‖𝓕 φ ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  calc moChi (-(-(d' * ξ))) * star (𝓕 φ ξ) * (moChi (-(d * ξ)) * 𝓕 φ ξ)
      = (star (𝓕 φ ξ) * 𝓕 φ ξ) * (moChi (-(-(d' * ξ))) * moChi (-(d * ξ))) := by ring
    _ = _ := by
      rw [hzz, ← mo_chi_add]
      congr 2
      ring

theorem mo_real_density_integrable (φ : 𝓢(ℝ, ℂ)) : Integrable (moRealDensity φ) := by
  unfold moRealDensity
  exact ((𝓕 φ).memLp ((2 : ℕ) : ℝ≥0∞) (by norm_num) volume).integrable_norm_pow (by norm_num)

theorem mo_real_weighted_integrable (φ : 𝓢(ℝ, ℂ)) (c : ℝ) :
    Integrable (fun ξ => (moRealDensity φ ξ : ℂ) * moChi (c * ξ)) :=
  (mo_real_density_integrable φ).ofReal.mul_bdd (mo_chi_continuous c).aestronglyMeasurable
    (Eventually.of_forall fun _ => (mo_chi_norm _).le)

/-- Total mass of the weight density: `∫ |φ̂|² = ‖φ‖²`. -/
theorem mo_real_density_integral (φ : 𝓢(ℝ, ℂ)) :
    ∫ ξ, moRealDensity φ ξ = ‖φ.toLp 2‖ ^ 2 := by
  have h := mo_real_coeff_fourier φ 0 0
  simp only [sub_self, zero_mul, mo_chi_zero, mul_one, integral_complex_ofReal] at h
  have h2 : moRealCoeff (φ.toLp 2) 0 0 = ((‖φ.toLp 2‖ ^ 2 : ℝ) : ℂ) := by
    rw [moRealCoeff, inner_self_eq_norm_sq_to_K, LinearIsometry.norm_map]
    push_cast
    rfl
  exact_mod_cast h.symm.trans h2

/-- Each `u_ξ` is unitary, under the block form of `U†U = 1`. -/
theorem mo_real_block_unitary (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ)
    (hUnit : ∀ e : ℝ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0) (ξ : ℝ) :
    moRealBlock D V ξ ∈ Matrix.unitaryGroup Y ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, moRealBlock,
    Matrix.conjTranspose_sum, Finset.sum_mul]
  set Es : Finset ℝ := insert 0 ((D ×ˢ D).image fun p : ℝ × ℝ => p.2 - p.1) with hEs
  have h1 : (1 : Matrix Y Y ℂ) = ∑ e ∈ Es, moChi (-(e * ξ)) •
      (∑ d ∈ D, ∑ d' ∈ D, if d' - d = e then (V d)ᴴ * V d' else 0) := by
    simp only [hUnit, smul_ite, smul_zero, Finset.sum_ite_eq', hEs, Finset.mem_insert_self,
      ite_true, zero_mul, neg_zero, mo_chi_zero, one_smul]
  rw [h1]
  simp only [Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm, Matrix.conjTranspose_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' hd' => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(d, d'), Finset.mem_product.2 ⟨hd, hd'⟩, rfl⟩)), Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mo_chi_star, ← mo_chi_add]
  congr 2
  ring

omit [Fintype Y] [DecidableEq Y] in
theorem mo_real_block_support (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (ξ : ℝ) {y x : Y}
    (h : moRealBlock D V ξ y x ≠ 0) : ∃ d ∈ D, V d y x ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [moRealBlock, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun d hd => by simp [hc d hd]

omit [DecidableEq Y] in
theorem mo_real_block_conj (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (ξ : ℝ) (M : Matrix Y Y ℂ) :
    moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ =
      ∑ d ∈ D, ∑ d' ∈ D, moChi ((d' - d) * ξ) • (V d * M * (V d')ᴴ) := by
  rw [moRealBlock, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mo_chi_star, ← mo_chi_add]
  congr 2
  ring

omit [DecidableEq Y] in
theorem mo_real_entry_expand (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (φ : 𝓢(ℝ, ℂ))
    (M : Matrix Y Y ℂ) (y y' : Y) (ξ : ℝ) :
    (moRealDensity φ ξ : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' =
      ∑ d ∈ D, ∑ d' ∈ D,
        (moRealDensity φ ξ : ℂ) * moChi ((d' - d) * ξ) * (V d * M * (V d')ᴴ) y y' := by
  rw [mo_real_block_conj, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq Y] in
theorem mo_real_entry_integrable (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (φ : 𝓢(ℝ, ℂ))
    (M : Matrix Y Y ℂ) (y y' : Y) :
    Integrable fun ξ =>
      (moRealDensity φ ξ : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  simp_rw [mo_real_entry_expand]
  exact integrable_finsetSum _ fun d _ => integrable_finsetSum _ fun d' _ =>
    (mo_real_weighted_integrable φ _).mul_const _

/-- **Lebesgue-integral mixture of unitaries** (Suppl. Result 1 for finitely many real
displacements and a Schwartz weight state): entrywise,
`Tr_W(U (M ⊗ |φ⟩⟨φ|) U†) = ∫ |φ̂(ξ)|² u_ξ M u_ξ† dξ`. -/
theorem mo_real_mixture (D : Finset ℝ) (V : ℝ → Matrix Y Y ℂ) (φ : 𝓢(ℝ, ℂ))
    (M : Matrix Y Y ℂ) (y y' : Y) :
    moRealOutput D V (φ.toLp 2) M y y' =
      ∫ ξ, (moRealDensity φ ξ : ℂ) * (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) y y' := by
  simp_rw [mo_real_entry_expand]
  rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun d' _ =>
    (mo_real_weighted_integrable φ _).mul_const _, mo_real_output_kernel, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_finsetSum _ fun d' _ => (mo_real_weighted_integrable φ _).mul_const _,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun d' _ => ?_
  rw [integral_mul_const, ← mo_real_coeff_fourier, Matrix.smul_apply, smul_eq_mul]

/-- An integer-ladder protocol (round 11 block unitarity) is a real-line protocol with integer
displacements `D ⊂ ℤ ⊂ ℝ` and `V_d := V_{⌊d⌋}`. -/
theorem mo_real_unit_of_ladder (D : Finset ℤ) (V : ℤ → Matrix Y Y ℂ)
    (hUnit : ∀ e : ℤ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0) (e : ℝ) :
    ∑ d ∈ D.image (Int.cast : ℤ → ℝ), ∑ d' ∈ D.image (Int.cast : ℤ → ℝ),
      (if d' - d = e then (V ⌊d⌋)ᴴ * V ⌊d'⌋ else 0) = if e = 0 then 1 else 0 := by
  have hinj : ∀ a ∈ D, ∀ b ∈ D, (a : ℝ) = b → a = b := fun a _ b _ h => Int.cast_injective h
  rw [Finset.sum_image hinj]
  simp_rw [Finset.sum_image hinj, Int.floor_intCast]
  by_cases he : ∃ m : ℤ, (m : ℝ) = e
  · obtain ⟨m, rfl⟩ := he
    simp_rw [← Int.cast_sub, Int.cast_inj, Int.cast_eq_zero]
    exact hUnit m
  · push Not at he
    rw [ite_eq_right fun h => he 0 (by simp [h])]
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun d' _ => ite_eq_right fun h => ?_
    exact absurd (by push_cast; exact h) (he (d' - d))

variable {σ ι : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

theorem mo_real_excited_integrable (G : Finset σ) (D : Finset ℝ)
    (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (φ : 𝓢(ℝ, ℂ)) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    Integrable fun ξ => moRealDensity φ ξ *
      moQuantumExcited G (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) := by
  simp_rw [mo_quantum_excited_eq_sum, Finset.mul_sum]
  refine integrable_finsetSum _ fun y _ => ?_
  refine ((mo_real_entry_integrable D V φ M y y).re).congr (Eventually.of_forall fun ξ => ?_)
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]

/-- The final excited population is the `|φ̂|²`-average of the excited populations of
`u_ξ M u_ξ†`. -/
theorem mo_real_excited_eq_integral (G : Finset σ) (D : Finset ℝ)
    (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (φ : 𝓢(ℝ, ℂ)) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G (moRealOutput D V (φ.toLp 2) M) =
      ∫ ξ, moRealDensity φ ξ *
        moQuantumExcited G (moRealBlock D V ξ * M * (moRealBlock D V ξ)ᴴ) := by
  simp_rw [mo_quantum_excited_eq_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun y _ =>
    ((mo_real_entry_integrable D V φ M y y).re).congr (Eventually.of_forall fun ξ => by
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mo_real_mixture, ← RCLike.re_to_complex, ← integral_re (mo_real_entry_integrable D V φ M y y)]
  congr 1
  funext ξ
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]

/-- Round 8's unitary floor for each `u_ξ`. -/
theorem mo_real_block_floor [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (D : Finset ℝ) (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℝ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x = -d)
    (hDw : ∀ d ∈ D, -d ≤ w) (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) (ξ : ℝ) :
    moExcitedFloor β E G lamMin J w X ≤ moQuantumExcited G
      (moRealBlock D V ξ * (ρS ⊗ₖ moBathGibbs β E) * (moRealBlock D V ξ)ᴴ) :=
  mo_unitary_excited_population_floor ε E G ρS _ hβ hlamMin hLoewner
    (mo_real_block_unitary D V hUnit ξ) hGround hTop fun y x h => by
      obtain ⟨d, hd, hV⟩ := mo_real_block_support D V ξ h
      rw [hCons d hd y x hV]
      exact hDw d hd

/-- **Floor for a Schwartz weight state on the real line** (unnormalised):
`‖φ‖² · floor ≤ final excited population`. -/
theorem mo_real_floor_schwartz [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (D : Finset ℝ) (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (φ : 𝓢(ℝ, ℂ))
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℝ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x = -d)
    (hDw : ∀ d ∈ D, -d ≤ w) (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    ‖φ.toLp 2‖ ^ 2 * moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moRealOutput D V (φ.toLp 2) (ρS ⊗ₖ moBathGibbs β E)) := by
  rw [mo_real_excited_eq_integral, ← mo_real_density_integral, ← integral_mul_const]
  refine integral_mono ((mo_real_density_integrable φ).mul_const _)
    (mo_real_excited_integrable G D V φ _) fun ξ => ?_
  exact mul_le_mul_of_nonneg_left (mo_real_block_floor ε E G ρS D V hβ hlamMin hLoewner hUnit
    hCons hDw hGround hTop ξ) (sq_nonneg _)

theorem mo_real_output_excited_continuous (G : Finset σ) (D : Finset ℝ)
    (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (M : Matrix (σ × ι) (σ × ι) ℂ) :
    Continuous fun ψ : MoWeightL2 => moQuantumExcited G (moRealOutput D V ψ M) := by
  simp_rw [mo_real_output_kernel]
  refine (mo_quantum_excited_continuous G).comp (continuous_finsetSum _ fun d _ =>
    continuous_finsetSum _ fun d' _ => ?_)
  have hc : Continuous fun ψ : MoWeightL2 => moRealCoeff ψ d d' :=
    (moShiftL2 d').continuous.inner (moShiftL2 d).continuous
  exact hc.smul continuous_const

/-- **Counting floor for the real-line weight** (arXiv v4 assumption (iii)) with finitely many
real displacements, exact energy conservation, and the weight in any pure state `ψ ∈ L²(ℝ)`. -/
theorem mo_real_floor [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (D : Finset ℝ) (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (ψ : MoWeightL2)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℝ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x = -d)
    (hDw : ∀ d ∈ D, -d ≤ w) (hψ : ‖ψ‖ = 1) (hGround : ∀ s ∈ G, ε s = 0)
    (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moRealOutput D V ψ (ρS ⊗ₖ moBathGibbs β E)) := by
  have h : ‖ψ‖ ^ 2 * moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moRealOutput D V ψ (ρS ⊗ₖ moBathGibbs β E)) := by
    refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top).induction_on ψ ?_ fun φ => ?_
    · exact isClosed_le ((continuous_norm.pow 2).mul continuous_const)
        (mo_real_output_excited_continuous G D V _)
    · simpa using mo_real_floor_schwartz ε E G ρS D V φ (X := X) hβ hlamMin hLoewner hUnit
        hCons hDw hGround hTop
  rwa [hψ, one_pow, one_mul] at h

/-- Final-temperature bound for the real-line weight in a pure state. -/
theorem mo_real_final_temperature_lower_bound [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℝ) (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (ψ : MoWeightL2)
    {β Δ J w X lamMin T' : ℝ} (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℝ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x = -d)
    (hDw : ∀ d ∈ D, -d ≤ w) (hψ : ‖ψ‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moQuantumExcited G (moRealOutput D V ψ (ρS ⊗ₖ moBathGibbs β E)) =
      moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' :=
  (mo_temperature_of_excited_floor ε G hΔ hT' hGne hGround hGap hL
    ((mo_real_floor ε E G ρS D V ψ hβ hlamMin hLoewner hUnit hCons hDw hψ hGround
      hTop).trans hFinal.le)).2

/-- Floor for a finite mixture `Σ_j p_j |ψ_j⟩⟨ψ_j|` of pure weight states on the real line
(output extended linearly). -/
theorem mo_real_floor_mixture [Nonempty ι] {K : Type*} [Fintype K] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (D : Finset ℝ) (V : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (p : K → ℝ) (ψ : K → MoWeightL2)
    {β J w X lamMin : ℝ} (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hUnit : ∀ e : ℝ, ∑ d ∈ D, ∑ d' ∈ D, (if d' - d = e then (V d)ᴴ * V d' else 0) =
      if e = 0 then 1 else 0)
    (hCons : ∀ d ∈ D, ∀ y x, V d y x ≠ 0 → moJointEnergy ε E y - moJointEnergy ε E x = -d)
    (hDw : ∀ d ∈ D, -d ≤ w) (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloor β E G lamMin J w X ≤ moQuantumExcited G
      (∑ j, (p j : ℂ) • moRealOutput D V (ψ j) (ρS ⊗ₖ moBathGibbs β E)) := by
  rw [mo_quantum_excited_sum]
  calc moExcitedFloor β E G lamMin J w X = ∑ j, p j * moExcitedFloor β E G lamMin J w X := by
        rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (mo_real_floor ε E G ρS D V (ψ j) hβ hlamMin hLoewner hUnit hCons hDw (hψ j) hGround
          hTop) (hp j)

end RealWeight

end Coelestis.Thermodynamics
