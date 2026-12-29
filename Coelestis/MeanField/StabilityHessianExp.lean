import Coelestis.MeanField.StabilityHessian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NoncommRing

/-!
# MF-20 · Hartree–Fock stability matrices along the exact rotation `exp(tK)` (proof)

**Theory.** `StabilityHessian` (MF-20.4) expands the Hartree–Fock energy of the reference determinant
rotated by the second-order truncation `U(t) = 1 + tK + (t²/2)K²` of the orbital rotation. The
physical rotation is the exact exponential `exp(tK)` (an orthogonal matrix, since `Kᵀ = −K`). This
file shows that the exponential and the truncation agree to `O(t³)` entrywise, and hence that the
energy along the exact rotation has the same expansion:
`E(exp(tK) D₀ exp(tK)ᵀ) = E₀ + t² · secondOrderEnergy A B κ κ + O(t³)`, with MF-07/MF-20's stability
blocks `A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩` and `B_{ia,jb} = ⟨ab‖ij⟩`. So the first-order
term vanishes and the Hessian of the energy along every real rotation ray is `A + B`.

**Setting.** As in `StabilityHessian`: finite real spin-orbital basis `o ⊕ v`, reference density
`D₀ = refDensity`, rotation parameters `κ : o × v → ℝ`, generator `K = rotationGenerator κ`, and the
Hartree–Fock functional `hfEnergy h g`. The exponential is Mathlib's `NormedSpace.exp` on matrices.
`O(t³)` is `Asymptotics.IsBigO` at `t → 0`.

**Assumptions** (explicit hypotheses, the same as MF-20.4): `IsRealAntisymERI g` (antisymmetrized
real integrals) and `hCanon` (canonical reference, `F_pq = ε_p δ_pq`). The entrywise agreement of
`exp(tK)` with `U(t)` needs no hypothesis.

**Proof sketch.**
1. `exp` has the power series `expSeries` at `0` with infinite radius; Mathlib's Taylor bound
   `HasFPowerSeriesAt.isBigO_sub_partialSum_pow` with three terms gives
   `exp(y) − (1 + y + y²/2) = O(‖y‖³)` (any matrix norm; the `L∞` operator norm is used). Along
   `y = tK` this is `O(t³)`, and every entry is bounded by the operator norm.
2. `exp(tK) D₀ exp(tK)ᵀ − U D₀ Uᵀ = Δ D₀ exp(tK)ᵀ + U D₀ Δᵀ` with `Δ = exp(tK) − U`; entries of `U` and
   `exp(tK)` are bounded near `t = 0`, so the densities differ by `O(t³)` entrywise.
3. `E` is quadratic in `D`, so the energies differ by `O(t³)`; combine with MF-20.4, whose remainder
   `t³ r(t)` (with `r` continuous) is also `O(t³)`.

**Not covered.** Complex rotations, and with them the full matrix `[[A, B], [B*, A*]]` and `A − B`;
restricted and spin-adapted blocks; non-canonical orbitals; the Slater–Condon identification of
`E(D)` with `⟨Φ|H|Φ⟩`; local-minimum statements on the determinant manifold.

Catalogue id: MF-20 (proposed MF-20.5, MF-20.6). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

open Matrix Asymptotics Filter Topology

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Density matrix `exp(tK) D₀ exp(tK)ᵀ` of the orbitals rotated by the exact exponential of
`K = rotationGenerator κ`. -/
noncomputable def expRotatedDensity (κ : o × v → ℝ) (t : ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  NormedSpace.exp (t • rotationGenerator κ) * refDensity *
    (NormedSpace.exp (t • rotationGenerator κ))ᵀ

set_option backward.isDefEq.respectTransparency false in
/-- **The truncated rotation agrees with `exp(tK)` to third order.** Every entry of
`exp(tK) − (1 + tK + (t²/2)K²)` is `O(t³)` as `t → 0`. -/
theorem expRotation_sub_truncation_isBigO (κ : o × v → ℝ) (p q : o ⊕ v) :
    (fun t : ℝ => (NormedSpace.exp (t • rotationGenerator κ) - rotationTruncation κ t) p q)
      =O[𝓝 0] fun t => t ^ 3 := by
  open scoped Matrix.Norms.Operator in
  have hmat : (fun t : ℝ => NormedSpace.exp (t • rotationGenerator κ) - rotationTruncation κ t)
      =O[𝓝 0] fun t => t ^ 3 := by
    -- the partial sum of the exponential series with three terms is the truncation `U(t)`
    have hpartial : ∀ t : ℝ, (NormedSpace.expSeries ℝ (Matrix (o ⊕ v) (o ⊕ v) ℝ)).partialSum 3
        (t • rotationGenerator κ) = rotationTruncation κ t := by
      intro t
      simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
        NormedSpace.expSeries_apply_eq, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, pow_zero, pow_one, zero_add, smul_pow,
        rotationTruncation, ← pow_two]
      module
    -- Taylor bound for `exp` at `0`, along the ray `t ↦ tK`
    have hk : Tendsto (fun t : ℝ => t • rotationGenerator κ) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ => t • rotationGenerator κ := by fun_prop
      simpa using hc.tendsto 0
    have hTaylor := ((NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ)
      (𝔸 := Matrix (o ⊕ v) (o ⊕ v) ℝ)).isBigO_sub_partialSum_pow 3).comp_tendsto hk
    have hnorm : (fun t : ℝ => ‖t • rotationGenerator κ‖ ^ 3) =O[𝓝 0] fun t : ℝ => t ^ 3 := by
      refine IsBigO.of_bound (‖rotationGenerator κ‖ ^ 3) (Eventually.of_forall fun t => ?_)
      simp only [norm_pow, norm_smul, mul_pow]
      rw [Real.norm_of_nonneg (by positivity), mul_comm]
    refine IsBigO.trans ?_ hnorm
    refine (hTaylor.congr_left fun t => ?_).congr_right fun t => rfl
    simp only [Function.comp_apply, zero_add, hpartial]
  open scoped Matrix.Norms.Operator in
  have hentry : (fun t : ℝ =>
      (NormedSpace.exp (t • rotationGenerator κ) - rotationTruncation κ t) p q) =O[𝓝 0]
      (fun t : ℝ => NormedSpace.exp (t • rotationGenerator κ) - rotationTruncation κ t) :=
    isBigO_of_le (𝓝 0) fun t => Matrix.norm_apply_le_linfty_opNorm _ p q
  exact hentry.trans hmat

/-! ### Entrywise `O`-bounds (proof-only helpers) -/

/-- Entries of `A t * B * C t` are `O(f g)` when the entries of `A` are `O(f)`, those of `C` are
`O(g)`, and `B` is constant. -/
private lemma entry_mul3_isBigO {n : Type*} [Fintype n] {A C : ℝ → Matrix n n ℝ}
    (B : Matrix n n ℝ) {f g : ℝ → ℝ} (hA : ∀ p r, (fun t => A t p r) =O[𝓝 0] f)
    (hC : ∀ s q, (fun t => C t s q) =O[𝓝 0] g) (p q : n) :
    (fun t => (A t * B * C t) p q) =O[𝓝 0] fun t => f t * g t := by
  simp only [Matrix.mul_apply]
  refine IsBigO.fun_sum fun s _ => ?_
  refine IsBigO.mul (IsBigO.fun_sum fun r _ => ?_) (hC s q)
  exact ((hA p r).const_mul_left (B r s)).congr_left fun t => mul_comm _ _

/-- Entries of the truncated rotation are bounded near `t = 0`. -/
private lemma rotationTruncation_isBigO_one (κ : o × v → ℝ) (p q : o ⊕ v) :
    (fun t : ℝ => rotationTruncation κ t p q) =O[𝓝 0] fun _ => (1 : ℝ) := by
  have hc : Continuous fun t : ℝ => rotationTruncation κ t p q := by
    simp only [rotationTruncation, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  exact (hc.tendsto 0).isBigO_one ℝ

/-- `t³ = O(1)` near `t = 0`. -/
private lemma pow_three_isBigO_one : (fun t : ℝ => t ^ 3) =O[𝓝 0] fun _ => (1 : ℝ) :=
  ((continuous_pow 3).tendsto (0 : ℝ)).isBigO_one ℝ

/-- Entries of `exp(tK)` are bounded near `t = 0`. -/
private lemma expRotation_isBigO_one (κ : o × v → ℝ) (p q : o ⊕ v) :
    (fun t : ℝ => NormedSpace.exp (t • rotationGenerator κ) p q) =O[𝓝 0] fun _ => (1 : ℝ) := by
  refine ((rotationTruncation_isBigO_one κ p q).add
    ((expRotation_sub_truncation_isBigO κ p q).trans pow_three_isBigO_one)).congr_left fun t => ?_
  rw [Matrix.sub_apply]
  ring

/-- The exact and truncated rotated densities differ by `O(t³)` entrywise. -/
private lemma expRotatedDensity_sub_isBigO (κ : o × v → ℝ) (p q : o ⊕ v) :
    (fun t : ℝ => expRotatedDensity κ t p q - rotatedDensity κ t p q) =O[𝓝 0] fun t => t ^ 3 := by
  have hsplit : ∀ t : ℝ, expRotatedDensity κ t p q - rotatedDensity κ t p q =
      ((NormedSpace.exp (t • rotationGenerator κ) - rotationTruncation κ t) * refDensity *
          (NormedSpace.exp (t • rotationGenerator κ))ᵀ : Matrix (o ⊕ v) (o ⊕ v) ℝ) p q +
        (rotationTruncation κ t * refDensity *
          (NormedSpace.exp (t • rotationGenerator κ) - rotationTruncation κ t)ᵀ :
            Matrix (o ⊕ v) (o ⊕ v) ℝ) p q := by
    intro t
    rw [← Matrix.sub_apply, ← Matrix.add_apply]
    refine congrArg (fun M : Matrix (o ⊕ v) (o ⊕ v) ℝ => M p q) ?_
    simp only [expRotatedDensity, rotatedDensity, Matrix.transpose_sub]
    noncomm_ring
  refine IsBigO.congr_left ?_ fun t => (hsplit t).symm
  refine IsBigO.add ?_ ?_
  · refine (entry_mul3_isBigO (C := fun t => (NormedSpace.exp (t • rotationGenerator κ))ᵀ)
      refDensity (expRotation_sub_truncation_isBigO κ) ?_ p q).congr_right
      fun t => mul_one _
    intro s q'
    simpa only [Matrix.transpose_apply] using expRotation_isBigO_one κ q' s
  · refine (entry_mul3_isBigO
      (C := fun t => (NormedSpace.exp (t • rotationGenerator κ) - rotationTruncation κ t)ᵀ)
      refDensity (rotationTruncation_isBigO_one κ) ?_ p q).congr_right
      fun t => one_mul _
    intro s q'
    simpa only [Matrix.transpose_apply] using expRotation_sub_truncation_isBigO κ q' s

/-- Entries of the truncated rotated density are bounded near `t = 0`. -/
private lemma rotatedDensity_isBigO_one (κ : o × v → ℝ) (p q : o ⊕ v) :
    (fun t : ℝ => rotatedDensity κ t p q) =O[𝓝 0] fun _ => (1 : ℝ) := by
  refine ((entry_mul3_isBigO (C := fun t => (rotationTruncation κ t)ᵀ) refDensity
    (rotationTruncation_isBigO_one κ) ?_ p q).congr_right
    fun t => mul_one (1 : ℝ)).congr_left fun t => rfl
  intro s q'
  simpa only [Matrix.transpose_apply] using rotationTruncation_isBigO_one κ q' s

/-- Entries of the exact rotated density are bounded near `t = 0`. -/
private lemma expRotatedDensity_isBigO_one (κ : o × v → ℝ) (p q : o ⊕ v) :
    (fun t : ℝ => expRotatedDensity κ t p q) =O[𝓝 0] fun _ => (1 : ℝ) := by
  refine ((rotatedDensity_isBigO_one κ p q).add
    ((expRotatedDensity_sub_isBigO κ p q).trans pow_three_isBigO_one)).congr_left fun t => ?_
  ring

/-- The Hartree–Fock energies of the exact and truncated rotations differ by `O(t³)`. -/
private lemma hfEnergy_exp_sub_truncation_isBigO (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (κ : o × v → ℝ) :
    (fun t : ℝ => hfEnergy h g (expRotatedDensity κ t) - hfEnergy h g (rotatedDensity κ t))
      =O[𝓝 0] fun t => t ^ 3 := by
  have hX := expRotatedDensity_sub_isBigO κ
  have hD2 := rotatedDensity_isBigO_one κ
  have hDe := expRotatedDensity_isBigO_one κ
  have hsplit : ∀ t : ℝ,
      hfEnergy h g (expRotatedDensity κ t) - hfEnergy h g (rotatedDensity κ t) =
        (∑ p, ∑ q, (h p q * expRotatedDensity κ t p q - h p q * rotatedDensity κ t p q)) +
        (1 / 2) * ∑ p, ∑ q, ∑ r, ∑ s,
          (g p q r s * expRotatedDensity κ t p r * expRotatedDensity κ t q s -
            g p q r s * rotatedDensity κ t p r * rotatedDensity κ t q s) := by
    intro t
    simp only [hfEnergy, Finset.sum_sub_distrib]
    ring
  refine IsBigO.congr_left ?_ fun t => (hsplit t).symm
  refine IsBigO.add ?_ (IsBigO.const_mul_left ?_ _)
  · refine IsBigO.fun_sum fun p _ => IsBigO.fun_sum fun q _ => ?_
    exact ((hX p q).const_mul_left (h p q)).congr_left fun t => by ring
  · refine IsBigO.fun_sum fun p _ => IsBigO.fun_sum fun q _ =>
      IsBigO.fun_sum fun r _ => IsBigO.fun_sum fun s _ => ?_
    have h1 := ((hX p r).mul (hDe q s)).congr_right fun t => mul_one (t ^ 3)
    have h2 := ((hD2 p r).mul (hX q s)).congr_right fun t => one_mul (t ^ 3)
    exact ((h1.add h2).const_mul_left (g p q r s)).congr_left fun t => by ring

/-- **Hartree–Fock stability matrices along the exact rotation.** For a canonical reference
determinant and real antisymmetrized integrals, the energy of the determinant rotated by the exact
orbital rotation `exp(tK)` is `E₀ + t² · secondOrderEnergy A B κ κ + O(t³)`, with
`A_{ia,jb} = (ε_a − ε_i) δ_ij δ_ab + ⟨aj‖ib⟩` and `B_{ia,jb} = ⟨ab‖ij⟩`. -/
theorem hfEnergy_expRotation_expansion (h : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ) (hERI : IsRealAntisymERI g)
    (hCanon : ∀ p q, fockMatrix h g p q = if p = q then ε p else 0) (κ : o × v → ℝ) :
    (fun t : ℝ => hfEnergy h g (expRotatedDensity κ t) - hfEnergy h g refDensity -
        t ^ 2 * secondOrderEnergy (hessianA ε g) (hessianB g) κ κ)
      =O[𝓝 0] fun t => t ^ 3 := by
  obtain ⟨r, hr, hexp⟩ := hfEnergy_rotation_expansion h g ε hERI hCanon κ
  have hR : (fun t : ℝ => t ^ 3 * r t) =O[𝓝 0] fun t => t ^ 3 :=
    ((isBigO_refl (fun t : ℝ => t ^ 3) _).mul ((hr.tendsto 0).isBigO_one ℝ)).congr_right
      fun t => mul_one _
  refine ((hfEnergy_exp_sub_truncation_isBigO h g κ).add hR).congr_left fun t => ?_
  rw [hexp t]
  ring

end Coelestis.MeanField
