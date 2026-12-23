import Mathlib

/-!
# SS-39 · Debye–Waller factor for Gaussian thermal displacements

**Theory.** If an atom is displaced from its lattice site by a random vector u, the coherent
(Bragg) scattering amplitude at scattering vector q is multiplied by ⟨exp(i q·u)⟩. For a
centred Gaussian projection q·u this average equals exp(−⟨(q·u)²⟩/2) = exp(−W), so the Bragg
intensity is reduced by the Debye–Waller factor exp(−2W) with 2W = ⟨(q·u)²⟩. For isotropic
displacements in three dimensions, ⟨(q·u)²⟩ = |q|² ⟨|u|²⟩/3.

**Setting and assumptions.** Displacements `u : Ω → (Fin d → ℝ)` on a probability space, the
scattering vector `q : Fin d → ℝ`, dot product `⬝ᵥ`. Explicit hypotheses: `hGauss` (the
projection q·u has a Gaussian law, as for a harmonic crystal in thermal equilibrium) and
`hCenter` (⟨q·u⟩ = 0, displacements measured from the mean position). For the isotropic
formula: integrable products `u_i u_j` (`hInt`) and second moments ⟨u_i u_j⟩ = δ_ij s/d
(`hIso`).

**Version.** Single atom, fixed q, Gaussian displacement statistics taken as a hypothesis.

**Results.**
* `debyeWaller_meanPhase`: ⟨exp(i q·u)⟩ = exp(−⟨(q·u)²⟩/2).
* `debyeWaller_intensity`: |⟨exp(i q·u)⟩|² = exp(−⟨(q·u)²⟩), i.e. the factor exp(−2W).
* `isotropic_meanSq_proj`, `isotropic_meanSq_norm`: ⟨(q·u)²⟩ = (q·q) s/d and ⟨u·u⟩ = s.
* `debyeWaller_isotropic3`: in three dimensions, |⟨exp(i q·u)⟩|² = exp(−|q|² ⟨|u|²⟩/3).

**Proof sketch.** The complex moment-generating function of N(0, v) at z = i is exp(−v/2), and
the variance of a centred variable is its second moment; the isotropic formula expands the dot
product into the double sum Σ q_i q_j ⟨u_i u_j⟩.

**Not covered.** Derivation of Gaussian statistics from the harmonic lattice Hamiltonian, the
phonon-mode expression for W and its temperature dependence (Debye model), anharmonic
corrections, thermal diffuse scattering, and multi-atom bases.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open MeasureTheory ProbabilityTheory Complex
open scoped ProbabilityTheory

/-- Mean phase factor for Gaussian displacements: `⟨exp(i q·u)⟩ = exp(−⟨(q·u)²⟩/2)`. -/
theorem debyeWaller_meanPhase {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (u : Ω → Fin d → ℝ) (q : Fin d → ℝ)
    (hGauss : HasGaussianLaw (fun ω => q ⬝ᵥ u ω) P)
    (hCenter : ∫ ω, q ⬝ᵥ u ω ∂P = 0) :
    ∫ ω, cexp (I * (q ⬝ᵥ u ω : ℝ)) ∂P = (Real.exp (-(∫ ω, (q ⬝ᵥ u ω) ^ 2 ∂P) / 2) : ℂ) := by
  set Y : Ω → ℝ := fun ω => q ⬝ᵥ u ω with hY
  have hVar : Var[Y; P] = ∫ ω, (Y ω) ^ 2 ∂P := by
    rw [variance_eq_integral hGauss.aemeasurable, hCenter]
    simp only [sub_zero]
  have hLaw : HasLaw Y (gaussianReal (∫ ω, Y ω ∂P) (Var[Y; P]).toNNReal) P :=
    ⟨hGauss.aemeasurable, hGauss.map_eq_gaussianReal⟩
  change complexMGF Y P I = _
  rw [complexMGF_gaussianReal hLaw, hCenter, Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.I_sq,
    Real.coe_toNNReal', max_eq_left (variance_nonneg Y P)]
  rw [hVar]
  push_cast
  ring

/-- Debye–Waller intensity factor: `|⟨exp(i q·u)⟩|² = exp(−2W)` with `2W = ⟨(q·u)²⟩`. -/
theorem debyeWaller_intensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (u : Ω → Fin d → ℝ) (q : Fin d → ℝ)
    (hGauss : HasGaussianLaw (fun ω => q ⬝ᵥ u ω) P)
    (hCenter : ∫ ω, q ⬝ᵥ u ω ∂P = 0) :
    ‖∫ ω, cexp (I * (q ⬝ᵥ u ω : ℝ)) ∂P‖ ^ 2 = Real.exp (-(∫ ω, (q ⬝ᵥ u ω) ^ 2 ∂P)) := by
  rw [debyeWaller_meanPhase P u q hGauss hCenter, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- Isotropic second moments `⟨u_i u_j⟩ = δ_ij s/d` give `⟨(q·u)²⟩ = (q·q) s/d`. -/
theorem isotropic_meanSq_proj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (u : Ω → Fin d → ℝ) (q : Fin d → ℝ) (s : ℝ)
    (hInt : ∀ i j, Integrable (fun ω => u ω i * u ω j) P)
    (hIso : ∀ i j, ∫ ω, u ω i * u ω j ∂P = if i = j then s / d else 0) :
    ∫ ω, (q ⬝ᵥ u ω) ^ 2 ∂P = (q ⬝ᵥ q) * s / d := by
  have hExpand (ω : Ω) : (q ⬝ᵥ u ω) ^ 2 = ∑ i, ∑ j, q i * q j * (u ω i * u ω j) := by
    simp only [dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hExpand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hInt i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ => (hInt _ j).const_mul _, integral_const_mul, hIso]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, dotProduct,
    Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Under the same isotropy hypotheses the mean-square displacement is `⟨u·u⟩ = s`. -/
theorem isotropic_meanSq_norm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (hd : d ≠ 0) (u : Ω → Fin d → ℝ) (s : ℝ)
    (hInt : ∀ i j, Integrable (fun ω => u ω i * u ω j) P)
    (hIso : ∀ i j, ∫ ω, u ω i * u ω j ∂P = if i = j then s / d else 0) :
    ∫ ω, u ω ⬝ᵥ u ω ∂P = s := by
  simp only [dotProduct]
  rw [integral_finsetSum _ fun i _ => hInt i i]
  simp only [hIso, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Three-dimensional isotropic Debye–Waller factor:
`|⟨exp(i q·u)⟩|² = exp(−|q|² ⟨|u|²⟩/3)`. -/
theorem debyeWaller_isotropic3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (u : Ω → Fin 3 → ℝ) (q : Fin 3 → ℝ)
    (hGauss : HasGaussianLaw (fun ω => q ⬝ᵥ u ω) P)
    (hCenter : ∫ ω, q ⬝ᵥ u ω ∂P = 0)
    (hInt : ∀ i j, Integrable (fun ω => u ω i * u ω j) P)
    (hIso : ∀ i j, ∫ ω, u ω i * u ω j ∂P =
      if i = j then (∫ ω, u ω ⬝ᵥ u ω ∂P) / 3 else 0) :
    ‖∫ ω, cexp (I * (q ⬝ᵥ u ω : ℝ)) ∂P‖ ^ 2 =
      Real.exp (-((q ⬝ᵥ q) * (∫ ω, u ω ⬝ᵥ u ω ∂P) / 3)) := by
  rw [debyeWaller_intensity P u q hGauss hCenter,
    isotropic_meanSq_proj P u q _ hInt (by simpa using hIso)]
  norm_num

end Coelestis.SolidState
