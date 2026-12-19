import Coelestis.QuantumDynamics.HeisenbergExpectation

/-!
# QD-30 · Mandelstam–Tamm speed bound for finite-dimensional Schrödinger evolution

Theory: the Mandelstam–Tamm quantum speed limit (catalogue parent QD-03), in the form
`|d⟨A⟩/dt| ≤ 2 ΔH ΔA / ℏ`.

Setting and assumptions: a finite-dimensional complex inner-product space `V`, a fixed
Hermitian (symmetric) Hamiltonian `H`, a fixed Hermitian observable `A`, a constant `ℏ > 0`
and a trajectory `ψ : ℝ → V` that satisfies the Schrödinger equation `ψ' = -(i/ℏ) H ψ` at the
time `t` considered. The standard deviation is `ΔA = ‖Aψ - ⟨A⟩ψ‖` with `⟨A⟩ = re ⟪ψ, Aψ⟫`
(`quantumStdDev`); for a unit vector it equals `√(⟨A²⟩ - ⟨A⟩²)` (`quantumStdDev_sq`). The
speed bound itself needs no normalization hypothesis; it is the physical statement when
`‖ψ t‖ = 1`.

Proof sketch: write `u = (H - ⟨H⟩)ψ`, `v = (A - ⟨A⟩)ψ`. Hermiticity gives
`⟪ψ, [H, A]ψ⟫ = ⟪u, v⟫ - ⟪v, u⟫`, so Cauchy–Schwarz yields
`|⟪ψ, i[H, A]ψ⟫| ≤ 2‖u‖‖v‖` (`commutator_expectation_norm_le`, a direct proof of the
Robertson bound in this setting). Applying the Atlas extension QD-28
(`heisenberg_expectation_hasDerivAt`) to the rescaled Hamiltonian `ℏ⁻¹ H` gives
`d⟨A⟩/dt = ℏ⁻¹ ⟪ψ, i[H, A]ψ⟫`, and the bound follows.

Not covered: the Mandelstam–Tamm orthogonalization time `t ≥ πℏ/(2ΔE)` (it needs energy and
variance conservation along the whole trajectory and the fidelity-angle comparison
argument); infinite-dimensional or unbounded Hamiltonians; time-dependent Hamiltonians or
observables; mixed states.
-/

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace

/-- Standard deviation `ΔA = ‖Aψ - ⟨A⟩ψ‖` of an observable `A` in the state `ψ`, with
`⟨A⟩ = re ⟪ψ, Aψ⟫`. For a unit vector and a Hermitian `A` this is the square root of the
variance `⟨A²⟩ - ⟨A⟩²` (see `quantumStdDev_sq`). -/
noncomputable def quantumStdDev {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V →L[ℂ] V) (ψ : V) : ℝ :=
  ‖A ψ - (((⟪ψ, A ψ⟫_ℂ).re : ℝ) : ℂ) • ψ‖

/-- For a unit vector and a Hermitian observable, the square of `quantumStdDev` is the
variance `⟨A²⟩ - ⟨A⟩²`. -/
theorem quantumStdDev_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V →L[ℂ] V) (hA : A.toLinearMap.IsSymmetric) {ψ : V} (hNorm : ‖ψ‖ = 1) :
    quantumStdDev A ψ ^ 2 = (⟪ψ, A (A ψ)⟫_ℂ).re - (⟪ψ, A ψ⟫_ℂ).re ^ 2 := by
  have hAA : ⟪A ψ, A ψ⟫_ℂ = ⟪ψ, A (A ψ)⟫_ℂ := hA ψ (A ψ)
  have hAψ : ⟪A ψ, ψ⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := hA ψ ψ
  have hNormA : ‖A ψ‖ ^ 2 = (⟪ψ, A (A ψ)⟫_ℂ).re := by
    rw [← hAA, ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex]
  unfold quantumStdDev
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right, Complex.re_ofReal_mul, hAψ,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, hNorm, mul_one, sq_abs, hNormA]
  ring

/-- Static Robertson-type bound: for Hermitian `H`, `A`, any vector `ψ` and any real shifts
`cH`, `cA`, `|⟪ψ, i[H, A]ψ⟫| ≤ 2 ‖(H - cH)ψ‖ ‖(A - cA)ψ‖`. -/
theorem commutator_expectation_norm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (H A : V →L[ℂ] V)
    (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric) (ψ : V) (cH cA : ℝ) :
    ‖⟪ψ, Complex.I • (H (A ψ) - A (H ψ))⟫_ℂ‖ ≤
      2 * (‖H ψ - (cH : ℂ) • ψ‖ * ‖A ψ - (cA : ℂ) • ψ‖) := by
  have hHA : ⟪H ψ, A ψ⟫_ℂ = ⟪ψ, H (A ψ)⟫_ℂ := hH ψ (A ψ)
  have hAH : ⟪A ψ, H ψ⟫_ℂ = ⟪ψ, A (H ψ)⟫_ℂ := hA ψ (H ψ)
  have hHψ : ⟪H ψ, ψ⟫_ℂ = ⟪ψ, H ψ⟫_ℂ := hH ψ ψ
  have hAψ : ⟪A ψ, ψ⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := hA ψ ψ
  have hkey : ⟪ψ, H (A ψ) - A (H ψ)⟫_ℂ =
      ⟪H ψ - (cH : ℂ) • ψ, A ψ - (cA : ℂ) • ψ⟫_ℂ -
        ⟪A ψ - (cA : ℂ) • ψ, H ψ - (cH : ℂ) • ψ⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hHA, hAH, hHψ, hAψ]
    ring
  have hsym : ∀ u v : V, ‖⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ‖ ≤ 2 * (‖u‖ * ‖v‖) := by
    intro u v
    calc ‖⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ‖ ≤ ‖⟪u, v⟫_ℂ‖ + ‖⟪v, u⟫_ℂ‖ := norm_sub_le _ _
      _ = 2 * ‖⟪u, v⟫_ℂ‖ := by rw [norm_inner_symm (𝕜 := ℂ) v u]; ring
      _ ≤ 2 * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) u v) (by norm_num)
  rw [inner_smul_right, norm_mul, Complex.norm_I, one_mul, hkey]
  exact hsym _ _

/-- Mandelstam–Tamm speed bound: along a Schrödinger trajectory `iℏ ψ' = Hψ` of a
finite-dimensional system with Hermitian Hamiltonian `H`, the expectation of a Hermitian
observable `A` is differentiable and `|d⟨A⟩/dt| ≤ 2 ΔH ΔA / ℏ`. -/
theorem mandelstam_tamm_speed_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (H A : V →L[ℂ] V)
    (hH : H.toLinearMap.IsSymmetric) (hA : A.toLinearMap.IsSymmetric)
    {ℏ : ℝ} (hℏ : 0 < ℏ) {ψ : ℝ → V} {t : ℝ}
    (hψ : HasDerivAt ψ (-((Complex.I / (ℏ : ℂ)) • H (ψ t))) t) :
    HasDerivAt (fun s => ⟪ψ s, A (ψ s)⟫_ℂ) (deriv (fun s => ⟪ψ s, A (ψ s)⟫_ℂ) t) t ∧
      ‖deriv (fun s => ⟪ψ s, A (ψ s)⟫_ℂ) t‖ ≤
        2 * quantumStdDev H (ψ t) * quantumStdDev A (ψ t) / ℏ := by
  have hKsymm : ((((ℏ⁻¹ : ℝ) : ℂ) • H : V →L[ℂ] V)).toLinearMap.IsSymmetric := by
    intro x y
    have hHxy : ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ := hH x y
    change ⟪(((ℏ⁻¹ : ℝ) : ℂ) • H) x, y⟫_ℂ = ⟪x, (((ℏ⁻¹ : ℝ) : ℂ) • H) y⟫_ℂ
    rw [_root_.smul_apply, _root_.smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hHxy]
  have hψK : HasDerivAt ψ (-(Complex.I • ((((ℏ⁻¹ : ℝ) : ℂ) • H) (ψ t)))) t := by
    have hvec : -(Complex.I • ((((ℏ⁻¹ : ℝ) : ℂ) • H) (ψ t))) =
        -((Complex.I / (ℏ : ℂ)) • H (ψ t)) := by
      rw [_root_.smul_apply, smul_smul, Complex.ofReal_inv, div_eq_mul_inv]
    rw [hvec]
    exact hψ
  -- QD-28 applied to the rescaled Hamiltonian ℏ⁻¹ H.
  have hd := heisenberg_expectation_hasDerivAt (((ℏ⁻¹ : ℝ) : ℂ) • H) A hKsymm hψK
  have hval : ⟪ψ t, Complex.I • ((((ℏ⁻¹ : ℝ) : ℂ) • H) (A (ψ t)) -
        A ((((ℏ⁻¹ : ℝ) : ℂ) • H) (ψ t)))⟫_ℂ =
      ((ℏ⁻¹ : ℝ) : ℂ) * ⟪ψ t, Complex.I • (H (A (ψ t)) - A (H (ψ t)))⟫_ℂ := by
    simp only [_root_.smul_apply, map_smul, inner_smul_right, inner_sub_right]
    ring
  rw [hval] at hd
  rw [hd.deriv]
  refine ⟨hd, ?_⟩
  have hX : ‖⟪ψ t, Complex.I • (H (A (ψ t)) - A (H (ψ t)))⟫_ℂ‖ ≤
      2 * (quantumStdDev H (ψ t) * quantumStdDev A (ψ t)) :=
    commutator_expectation_norm_le H A hH hA (ψ t)
      (⟪ψ t, H (ψ t)⟫_ℂ).re (⟪ψ t, A (ψ t)⟫_ℂ).re
  have hinv : 0 < ℏ⁻¹ := inv_pos.mpr hℏ
  calc ‖((ℏ⁻¹ : ℝ) : ℂ) * ⟪ψ t, Complex.I • (H (A (ψ t)) - A (H (ψ t)))⟫_ℂ‖
      = ℏ⁻¹ * ‖⟪ψ t, Complex.I • (H (A (ψ t)) - A (H (ψ t)))⟫_ℂ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hinv]
    _ ≤ ℏ⁻¹ * (2 * (quantumStdDev H (ψ t) * quantumStdDev A (ψ t))) :=
        mul_le_mul_of_nonneg_left hX hinv.le
    _ = 2 * quantumStdDev H (ψ t) * quantumStdDev A (ψ t) / ℏ := by ring

end Coelestis.QuantumDynamics
