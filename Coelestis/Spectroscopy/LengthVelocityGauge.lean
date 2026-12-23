import Coelestis.Spectroscopy.TRKSumRule

/-!
# SP-06 extension · Length–velocity gauge equivalence of oscillator strengths

**Theory.** For a particle of mass `m` the Heisenberg equation of motion gives the velocity
operator `ẋ = (i/ħ)[H, x]`, so the kinetic momentum is `p = m ẋ = (i m/ħ)[H, x]`. Between
eigenstates of `H` this gives `⟨n|p|g⟩ = i m ω_ng ⟨n|x|g⟩` with `ω_ng = (E_n − E_g)/ħ`. Hence the
oscillator strength computed in the velocity (dipole-velocity) form,
`f^v_n = 2|⟨n|p|g⟩|² / (m (E_n − E_g))`, equals the length (dipole-length) form
`f^L_n = (2m/ħ²)(E_n − E_g)|⟨n|x|g⟩|²` of SP-06 for every transition with `E_n ≠ E_g`.

**Setting.** As in SP-06 (`Coelestis.Spectroscopy.TRKSumRule`, whose `oscillatorStrength` is
reused as the length form): finite-dimensional, in the orthonormal eigenbasis of `H`, so
`H = diagonal e` with real energies `e : ι → ℝ`; `x : Matrix ι ι ℂ` with `x n g = ⟨n|x|g⟩`;
commutators are Mathlib's ring bracket `⁅a, b⁆ = a * b − b * a`. The momentum matrix is
*defined* from `x` through `H` (`velocityMomentum`), `p = (i m/ħ) ⁅H, x⁆`; `m`, `ħ` are real
parameters. Assumptions, each an explicit hypothesis: `m ≠ 0`, `ħ ≠ 0`, and a non-degenerate
transition `E_n ≠ E_g` (for the sums, every `n ≠ g`); Hermiticity of `x` only where used.

**Version.** Exact eigenstates of a finite-dimensional `H`, one Cartesian component, one particle.
Because `p` is defined from `x` and `H`, the equivalence does not use the canonical commutator:
in finite dimension `[x, p] = iħ` is impossible (SP-06.3), so this is not derived from it.

**Statements.**
* `lie_diagonal_apply`: `⁅diagonal e, x⁆ i j = (e_i − e_j) x_ij` (promoted from the inline step
  of `doubleCommutator_apply_self`).
* `velocityMomentum_apply`: `p_ng = i m ((E_n − E_g)/ħ) x_ng = i m ω_ng x_ng`.
* `velocityMomentum_isHermitian`: `p` is Hermitian when `x` is.
* `velocityOscillatorStrength_eq`: `f^v_n = f^L_n` when `m ≠ 0`, `ħ ≠ 0`, `E_n ≠ E_g`.
* `sum_velocityOscillatorStrength_eq`: `Σ_{n≠g} f^v_n = Σ_{n≠g} f^L_n` for a non-degenerate `g`.
* `trk_sum_rule_velocity`: under the TRK hypothesis of SP-06.6, `Σ_{n≠g} f^v_n = 1`.

**Proof sketch.** `(diagonal e * x − x * diagonal e) i j = e_i x_ij − x_ij e_j`. Then
`|p_ng|² = m² (ΔE/ħ)² |x_ng|²`, and dividing by `m ΔE` gives `(2m/ħ²) ΔE |x_ng|²`. The sums follow
term by term; the velocity TRK rule then follows from SP-06.6.

**Not covered.** An independently given momentum operator, or approximate (non-eigen) states,
for which the two forms differ; the acceleration form `⟨n|∇V|g⟩`; continuum or many-electron
operators; gauge transformations of the vector potential (minimal coupling) themselves; and the
`E_n = E_g` case, where `f^v` is `0/0` physically (Lean returns `0`, and `p_ng = 0` there).
Sources to be checked: standard texts on the dipole-length and dipole-velocity forms.

Catalogue id: SP-25 (extension of SP-06). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Commutator with a diagonal Hamiltonian.** `⁅diagonal e, x⁆ i j = (e_i − e_j) x_ij`. -/
theorem lie_diagonal_apply (e : ι → ℝ) (x : Matrix ι ι ℂ) (i j : ι) :
    ⁅diagonal (fun k => (e k : ℂ)), x⁆ i j = ((e i : ℂ) - e j) * x i j := by
  rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

/-- The momentum matrix defined from the length operator through the Hamiltonian,
`p = m ẋ = (i m/ħ) [H, x]` with `H = diagonal e` (Heisenberg equation of motion). -/
noncomputable def velocityMomentum (m ħ : ℝ) (e : ι → ℝ) (x : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Complex.I * (m : ℂ) / (ħ : ℂ)) • ⁅diagonal (fun k => (e k : ℂ)), x⁆

omit [Fintype ι] [DecidableEq ι] in
/-- The velocity-form oscillator strength of the transition `g → n` for a momentum matrix `p`:
`f^v_n = 2 |⟨n|p|g⟩|² / (m (E_n − E_g))`. -/
noncomputable def velocityOscillatorStrength (m : ℝ) (e : ι → ℝ) (p : Matrix ι ι ℂ) (g n : ι) :
    ℝ :=
  2 * Complex.normSq (p n g) / (m * (e n - e g))

/-- **Momentum matrix elements.** `⟨n|p|g⟩ = i m ω_ng ⟨n|x|g⟩` with `ω_ng = (E_n − E_g)/ħ`. -/
theorem velocityMomentum_apply (m ħ : ℝ) (e : ι → ℝ) (x : Matrix ι ι ℂ) (n g : ι) :
    velocityMomentum m ħ e x n g =
      Complex.I * (m : ℂ) * (((e n - e g) / ħ : ℝ) : ℂ) * x n g := by
  rw [velocityMomentum, Matrix.smul_apply, lie_diagonal_apply, smul_eq_mul]
  push_cast
  ring

/-- **The momentum is Hermitian.** If `x` is Hermitian, so is `p = (i m/ħ)[H, x]`. -/
theorem velocityMomentum_isHermitian (m ħ : ℝ) (e : ι → ℝ) (x : Matrix ι ι ℂ)
    (hx : x.IsHermitian) : (velocityMomentum m ħ e x).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  rw [velocityMomentum_apply, velocityMomentum_apply, ← hx.apply i j]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- **Length–velocity equivalence.** For `m ≠ 0`, `ħ ≠ 0` and a non-degenerate transition
`E_n ≠ E_g`, the velocity-form strength of `p = (i m/ħ)[H, x]` equals the length form of SP-06:
`2|p_ng|²/(m (E_n − E_g)) = (2m/ħ²)(E_n − E_g)|x_ng|²`. -/
theorem velocityOscillatorStrength_eq (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ι → ℝ)
    (x : Matrix ι ι ℂ) (g n : ι) (hGap : e n ≠ e g) :
    velocityOscillatorStrength m e (velocityMomentum m ħ e x) g n =
      oscillatorStrength m ħ e x g n := by
  have hΔ : e n - e g ≠ 0 := sub_ne_zero.mpr hGap
  rw [velocityOscillatorStrength, oscillatorStrength, velocityMomentum_apply, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal,
    Complex.normSq_ofReal]
  field_simp

/-- **Sums agree.** For `m ≠ 0`, `ħ ≠ 0` and a reference level `g` degenerate with no other level,
`Σ_{n≠g} f^v_n = Σ_{n≠g} f^L_n`. -/
theorem sum_velocityOscillatorStrength_eq (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ι → ℝ)
    (x : Matrix ι ι ℂ) (g : ι) (hNondeg : ∀ n, n ≠ g → e n ≠ e g) :
    ∑ n ∈ Finset.univ.erase g, velocityOscillatorStrength m e (velocityMomentum m ħ e x) g n =
      ∑ n ∈ Finset.univ.erase g, oscillatorStrength m ħ e x g n :=
  Finset.sum_congr rfl fun n hn =>
    velocityOscillatorStrength_eq m ħ hm hħ e x g n (hNondeg n (Finset.ne_of_mem_erase hn))

/-- **TRK sum rule in velocity form.** Under the hypotheses of SP-06.6 (`trk_sum_rule`) and a
non-degenerate reference level, `Σ_{n≠g} 2|p_ng|²/(m (E_n − E_g)) = 1`. -/
theorem trk_sum_rule_velocity (m ħ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (e : ι → ℝ)
    (x : Matrix ι ι ℂ) (hx : x.IsHermitian) (g : ι) (hNondeg : ∀ n, n ≠ g → e n ≠ e g)
    (hTRK : ⁅x, ⁅diagonal (fun n => (e n : ℂ)), x⁆⁆ g g = ((ħ ^ 2 / m : ℝ) : ℂ)) :
    ∑ n ∈ Finset.univ.erase g,
      velocityOscillatorStrength m e (velocityMomentum m ħ e x) g n = 1 := by
  rw [sum_velocityOscillatorStrength_eq m ħ hm hħ e x g hNondeg]
  exact trk_sum_rule m ħ hm hħ e x hx g hTRK

end Coelestis.Spectroscopy
