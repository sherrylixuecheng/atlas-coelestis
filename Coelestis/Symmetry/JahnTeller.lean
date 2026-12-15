import Mathlib.Analysis.Matrix.Spectrum

/-!
# SY-10 · The finite-block Jahn–Teller instability

An orbitally degenerate level has unperturbed energy (E_0) on a finite electronic block of
dimension at least two. Along an active distortion, the restricted electronic Hamiltonian
has a nonzero Hermitian linear coupling (V). The finite unitary symmetry average of (V)
vanishes, as for a coupling in a displacement mode with no totally symmetric component.
A scalar elastic energy (k t^2) with (k ge 0) is included in the total energy.

Cyclicity of trace makes (V) traceless. Its real eigenvalues sum to zero and are not all
zero, so there are slopes of both signs. Their eigenvectors give exact branches in the
linear electronic and quadratic elastic model. For sufficiently small positive
displacements, these branches straddle (E_0), ruling out a local minimum of the lowest
energy in the block at the symmetric geometry.

The active mode and its symmetry average are hypotheses. The result concerns the
restricted block and does not classify molecular point groups, derive the active mode
from the nuclear geometry, or control coupling to other electronic levels.

Catalogue: SY-10.1–SY-10.2.
-/
namespace Coelestis.Symmetry

open Matrix WithLp

set_option autoImplicit false

/-- **SY-10.1.** A nonzero traceless Hermitian coupling has both a negative and a positive
eigenvalue. -/
theorem jahn_teller_opposite_slopes {n : Type*} [Fintype n] [DecidableEq n]
    (V : Matrix n n ℂ) (hHerm : V.IsHermitian) (hActive : V ≠ 0) (hTrace : V.trace = 0) :
    (∃ μ : ℝ, μ < 0 ∧ ∃ v : n → ℂ, v ≠ 0 ∧ V *ᵥ v = (μ : ℂ) • v) ∧
    (∃ ν : ℝ, 0 < ν ∧ ∃ v : n → ℂ, v ≠ 0 ∧ V *ᵥ v = (ν : ℂ) • v) := by
  have hSum : ∑ i, hHerm.eigenvalues i = 0 := by
    apply RCLike.ofReal_injective (K := ℂ)
    simpa only [RCLike.ofReal_sum, RCLike.ofReal_zero] using
      hHerm.trace_eq_sum_eigenvalues.symm.trans hTrace
  have hNotAllZero : hHerm.eigenvalues ≠ 0 :=
    fun h => hActive (hHerm.eigenvalues_eq_zero_iff.mp h)
  have hNeg : ∃ i, hHerm.eigenvalues i < 0 := by
    by_contra! h
    apply hNotAllZero
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hSum i (Finset.mem_univ i)
  have hPos : ∃ i, 0 < hHerm.eigenvalues i := by
    by_contra! h
    apply hNotAllZero
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => h j)).mp hSum i (Finset.mem_univ i)
  obtain ⟨i, hi⟩ := hNeg
  obtain ⟨j, hj⟩ := hPos
  have hVec (a : n) : (⇑(hHerm.eigenvectorBasis a) : n → ℂ) ≠ 0 :=
    (ofLp_eq_zero 2).ne.mpr (hHerm.eigenvectorBasis.orthonormal.ne_zero a)
  refine ⟨⟨_, hi, _, hVec i, ?_⟩, ⟨_, hj, _, hVec j, ?_⟩⟩
  · funext a
    simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hHerm.mulVec_eigenvectorBasis i) a
  · funext a
    simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hHerm.mulVec_eigenvectorBasis j) a

/-- **SY-10.2.** An active distortion with vanishing symmetry average splits the degenerate block into
branches on either side of the original energy, for all sufficiently small positive displacements. -/
theorem jahn_teller_block_instability {n G : Type*} [Fintype n] [DecidableEq n]
    [Fintype G] [Nonempty G] (_hDegenerate : 2 ≤ Fintype.card n)
    (V : Matrix n n ℂ) (hHerm : V.IsHermitian) (hActive : V ≠ 0)
    (U : G → Matrix.unitaryGroup n ℂ)
    (hSymm : ∑ g, (U g : Matrix n n ℂ) * V * star (U g : Matrix n n ℂ) = 0)
    (E₀ k : ℝ) (hElastic : 0 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ Elo Ehi : ℝ, Elo < E₀ ∧ E₀ < Ehi ∧
        ∃ vlo vhi : n → ℂ, vlo ≠ 0 ∧ vhi ≠ 0 ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • V) *ᵥ vlo =
            (Elo : ℂ) • vlo) ∧
          ((((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • V) *ᵥ vhi =
            (Ehi : ℂ) • vhi) := by
  have hConjTrace (g : G) :
      ((U g : Matrix n n ℂ) * V * star (U g : Matrix n n ℂ)).trace = V.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hTraceSum := congrArg Matrix.trace hSymm
  rw [trace_sum, trace_zero] at hTraceSum
  simp only [hConjTrace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hTraceSum
  have hCard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hTrace : V.trace = 0 := (mul_eq_zero.mp hTraceSum).resolve_left hCard
  obtain ⟨⟨μ, hμ, vlo, hvlo, hEigLo⟩, ⟨ν, hν, vhi, hvhi, hEigHi⟩⟩ :=
    jahn_teller_opposite_slopes V hHerm hActive hTrace
  refine ⟨-μ / (k + 1), div_pos (neg_pos.mpr hμ) (by linarith), ?_⟩
  intro t ht hSmall
  have hBound := (lt_div_iff₀ (show 0 < k + 1 by linarith)).mp hSmall
  have hLower : E₀ + k * t ^ 2 + t * μ < E₀ := by
    have h : t * (k * t + μ) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
    nlinarith
  have hUpper : E₀ < E₀ + k * t ^ 2 + t * ν := by
    linarith [mul_nonneg hElastic (sq_nonneg t), mul_pos ht hν]
  have hBranch (v : n → ℂ) (slope : ℝ) (hEig : V *ᵥ v = (slope : ℂ) • v) :
      (((E₀ + k * t ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (t : ℂ) • V) *ᵥ v =
        ((E₀ + k * t ^ 2 + t * slope : ℝ) : ℂ) • v := by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hEig, smul_smul, ← add_smul]
    push_cast
    rfl
  exact ⟨_, _, hLower, hUpper, vlo, vhi, hvlo, hvhi, hBranch vlo μ hEigLo, hBranch vhi ν hEigHi⟩

end Coelestis.Symmetry
