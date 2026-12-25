import Coelestis.Intermolecular.LongRangePerturbation
import QM.ManyBody.Symmetrizer
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# IM-06 · Symmetry-adapted perturbation theory (symmetrized Rayleigh–Schrödinger)

**Theory.** In symmetry-adapted perturbation theory (SAPT) the dimer Hamiltonian is split as
`H = H₀ + V` with `H₀ = H_A + H_B`. The unperturbed state `Φ₀ = Φ_A Φ_B` is a product of monomer
states and is not antisymmetric with respect to exchanges of electrons between the monomers. The
full Hamiltonian commutes with the antisymmetrizer `𝒜`, but `H₀` and `V` separately do not. The
symmetrized Rayleigh–Schrödinger (SRS) method of Jeziorski, Moszynski and Szalewicz keeps the
Rayleigh–Schrödinger *polarization* wave function `Φ_pol(λ) = Φ₀ + λ Φ₁ + …` of `H₀ + λ V` and
computes the energy from the symmetrized formula

  `E_SRS(λ) = λ ⟨Φ₀|V 𝒜 Φ_pol(λ)⟩ / ⟨Φ₀|𝒜 Φ_pol(λ)⟩`.

This file proves, in a finite basis:

* **IM-06.1** In the product eigenbasis of IM-02, the first-order Rayleigh–Schrödinger
  (polarization) energy is `E_pol⁽¹⁾ = ⟨Φ₀|V Φ₀⟩` with `Φ₀` the product ground basis vector.
* **IM-06.2** The exact symmetrized energy formula: if `Ψ` is an eigenvector of `H₀ + V` with
  eigenvalue `E`, `H₀` is Hermitian with `H₀ Φ₀ = E₀ Φ₀`, `𝒜` commutes with `H₀ + V` and
  `⟨Φ₀|𝒜 Ψ⟩ ≠ 0`, then `E − E₀ = ⟨Φ₀|V 𝒜 Ψ⟩ / ⟨Φ₀|𝒜 Ψ⟩`.
* **Exchange split** `E⁽¹⁾ = ⟨Φ₀|V𝒜Φ₀⟩/⟨Φ₀|𝒜Φ₀⟩` splits as `E_pol⁽¹⁾ + E_exch⁽¹⁾` with
  `E_exch⁽¹⁾ = (⟨Φ₀|V𝒜Φ₀⟩ − E_pol⁽¹⁾⟨Φ₀|𝒜Φ₀⟩)/⟨Φ₀|𝒜Φ₀⟩`.
* **IM-06.4** `E⁽¹⁾` is the derivative of `E_SRS` at `λ = 0` for any polarization function
  continuous at `0` with `Φ_pol(0) = Φ₀`.
* **IM-06.5** If `Φ_pol` has derivative `Φ₁` at `0`, then
  `E_SRS(λ) = λ E⁽¹⁾ + λ² E⁽²⁾ + o(λ²)` with the SRS second-order energy
  `E⁽²⁾ = (⟨Φ₀|V𝒜Φ₁⟩ − E⁽¹⁾⟨Φ₀|𝒜Φ₁⟩)/⟨Φ₀|𝒜Φ₀⟩`.
* **IM-06.6** If `𝒜 Φ₀ = c Φ₀` with real `c ≠ 0` and `Φ₀` normalized, the first-order exchange
  energy vanishes and `E⁽¹⁾ = E_pol⁽¹⁾`. If moreover `𝒜` is Hermitian, commutes with `V` and
  `⟨Φ₀|Φ₁⟩ = 0`, then `E⁽²⁾ = ⟨Φ₀|V Φ₁⟩`, the Rayleigh–Schrödinger second-order energy.
* **IM-06.7** The antisymmetrizer of QM-13 (lean_dft `QM.ManyBody.anti`), written as a matrix
  on `N`-electron configurations, is idempotent and Hermitian.

**Version.** Finite basis, a single coupling parameter `λ` (real), an arbitrary operator `𝒜`
commuting with `H₀ + V` for IM-06.2 (the antisymmetrizer is the intended case), and a polarization
function given as a hypothesis (its existence is IM-02 / QM-06).

**Not covered.** Convergence or asymptotic character of the SAPT series; the many-electron
Coulomb Hamiltonian and its permutation symmetry (commutation is a hypothesis); Hartree–Fock-based
SAPT(0) formulas, single-exchange (S²) approximations, intramonomer correlation, and higher orders;
the identification of the second-order pieces as exchange-induction and exchange-dispersion.

Catalogue id IM-06 (propositions IM-06.1 to IM-06.7).
-/

namespace Coelestis.Intermolecular

open Matrix Filter Asymptotics Topology

variable {ι : Type*} [Fintype ι]

/-- First-order polarization (Rayleigh–Schrödinger) energy `⟨Φ₀|V Φ₀⟩`. -/
def polarizationEnergy1 (V : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) : ℂ :=
  star Φ₀ ⬝ᵥ (V *ᵥ Φ₀)

/-- The exchange overlap `⟨Φ₀|𝒜 Φ₀⟩`. -/
def exchangeOverlap (𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) : ℂ :=
  star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φ₀)

/-- First-order SRS energy `⟨Φ₀|V 𝒜 Φ₀⟩ / ⟨Φ₀|𝒜 Φ₀⟩`. -/
noncomputable def srsEnergy1 (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) : ℂ :=
  star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φ₀)) / exchangeOverlap 𝒜 Φ₀

/-- First-order exchange energy
`(⟨Φ₀|V 𝒜 Φ₀⟩ − E_pol⁽¹⁾ ⟨Φ₀|𝒜 Φ₀⟩) / ⟨Φ₀|𝒜 Φ₀⟩`. -/
noncomputable def exchangeEnergy1 (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) : ℂ :=
  (star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φ₀)) - polarizationEnergy1 V Φ₀ * exchangeOverlap 𝒜 Φ₀) /
    exchangeOverlap 𝒜 Φ₀

/-- Second-order SRS energy `(⟨Φ₀|V 𝒜 Φ₁⟩ − E⁽¹⁾ ⟨Φ₀|𝒜 Φ₁⟩) / ⟨Φ₀|𝒜 Φ₀⟩`. -/
noncomputable def srsEnergy2 (V 𝒜 : Matrix ι ι ℂ) (Φ₀ Φ₁ : ι → ℂ) : ℂ :=
  (star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φ₁)) - srsEnergy1 V 𝒜 Φ₀ * (star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φ₁))) /
    exchangeOverlap 𝒜 Φ₀

/-- The SRS energy at coupling `λ` built from a polarization function `Φ_pol`:
`λ ⟨Φ₀|V 𝒜 Φ_pol(λ)⟩ / ⟨Φ₀|𝒜 Φ_pol(λ)⟩`. -/
noncomputable def srsEnergy (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) (Φpol : ℝ → ι → ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * (star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φpol t))) / (star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φpol t))

/-- The antisymmetrizer of QM-13 as a matrix on configurations `Fin N → X`. -/
noncomputable def antisymmetrizerMatrix (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) :
    Matrix (Fin N → X) (Fin N → X) ℂ :=
  LinearMap.toMatrix' (QM.ManyBody.anti : ((Fin N → X) → ℂ) →ₗ[ℂ] ((Fin N → X) → ℂ))

/-! ### Auxiliary facts -/

private theorem dot_mulVec_eq (u : ι → ℂ) (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    u ⬝ᵥ (M *ᵥ v) = ∑ i, (u ᵥ* M) i * v i := by
  rw [dotProduct_mulVec]; rfl

/-- A fixed linear functional of a vector function inherits continuity. -/
private theorem continuousAt_functional (u : ι → ℂ) (M : Matrix ι ι ℂ) {f : ℝ → ι → ℂ}
    (hf : ContinuousAt f 0) : ContinuousAt (fun t ↦ u ⬝ᵥ (M *ᵥ f t)) 0 := by
  exact (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousAt.comp
    (f := f) hf

/-- A fixed linear functional of a vector function inherits a derivative. -/
private theorem hasDerivAt_functional (u : ι → ℂ) (M : Matrix ι ι ℂ) {f : ℝ → ι → ℂ}
    {f' : ι → ℂ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t ↦ u ⬝ᵥ (M *ᵥ f t)) (u ⬝ᵥ (M *ᵥ f')) 0 := by
  simp_rw [dot_mulVec_eq]
  exact HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).const_mul _

/-! ### IM-06.1 · polarization energy from IM-02 -/

/-- **IM-06.1.** In the product eigenbasis of IM-02, every solution of the Rayleigh–Schrödinger
coefficient equations has first-order energy equal to the polarization energy `⟨Φ₀|V Φ₀⟩` of the
product ground basis vector `Φ₀`. -/
theorem polarizationEnergy1_eq_rs {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (eA : α → ℝ) (eB : β → ℝ) (V : Matrix (α × β) (α × β) ℂ) (gA : α) (gB : β)
    (hGroundA : ∀ a, a ≠ gA → eA gA < eA a) (hGroundB : ∀ b, b ≠ gB → eB gB < eB b)
    (hHerm : V.IsHermitian) (a b : α × β → ℂ) (E₁ E₂ : ℂ)
    (hCoeff : FQChem.StatePrep.PerturbationTheory.CoefficientEquations
      (productEnergy eA eB) V (gA, gB) a b E₁ E₂) :
    E₁ = polarizationEnergy1 V (Pi.single (gA, gB) 1) := by
  rw [((longRangePerturbation_coefficients eA eB V gA gB hGroundA hGroundB hHerm).2
    a b E₁ E₂ hCoeff).1, polarizationEnergy1, mulVec_single_one]
  simp [dotProduct, Pi.single_apply]

/-! ### IM-06.2 · exact symmetrized energy formula -/

/-- **IM-06.2.** Exact symmetrized energy formula. If `Ψ` is an eigenvector of `H₀ + V` with
eigenvalue `E`, `H₀` is Hermitian with eigenvector `Φ₀` and real eigenvalue `E₀`, `𝒜` commutes
with `H₀ + V`, and `⟨Φ₀|𝒜 Ψ⟩ ≠ 0`, then `E − E₀ = ⟨Φ₀|V 𝒜 Ψ⟩ / ⟨Φ₀|𝒜 Ψ⟩`. -/
theorem symmetrized_energy_exact (H₀ V 𝒜 : Matrix ι ι ℂ) (Φ₀ Ψ : ι → ℂ) (E₀ : ℝ) (E : ℂ)
    (hHerm : H₀.IsHermitian) (hΦ₀ : H₀ *ᵥ Φ₀ = (E₀ : ℂ) • Φ₀)
    (hComm : 𝒜 * (H₀ + V) = (H₀ + V) * 𝒜) (hΨ : (H₀ + V) *ᵥ Ψ = E • Ψ)
    (hOverlap : star Φ₀ ⬝ᵥ (𝒜 *ᵥ Ψ) ≠ 0) :
    E - E₀ = star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Ψ)) / star Φ₀ ⬝ᵥ (𝒜 *ᵥ Ψ) := by
  rw [eq_div_iff hOverlap]
  have hFull : star Φ₀ ⬝ᵥ ((H₀ + V) *ᵥ (𝒜 *ᵥ Ψ)) = E * star Φ₀ ⬝ᵥ (𝒜 *ᵥ Ψ) := by
    rw [mulVec_mulVec, ← hComm, ← mulVec_mulVec, hΨ, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hLeft : star Φ₀ ⬝ᵥ (H₀ *ᵥ (𝒜 *ᵥ Ψ)) = (E₀ : ℂ) * star Φ₀ ⬝ᵥ (𝒜 *ᵥ Ψ) := by
    have hRow : star Φ₀ ᵥ* H₀ = star (H₀ *ᵥ Φ₀) := by rw [star_mulVec, hHerm.eq]
    rw [dotProduct_mulVec, hRow, hΦ₀, star_smul, Complex.star_def,
      Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
  rw [add_mulVec, dotProduct_add, hLeft] at hFull
  linear_combination (-1 : ℂ) * hFull

/-! ### Polarization plus exchange (definitional, not a numbered proposition) -/

/-- The first-order SRS energy is the polarization energy plus the first-order
exchange energy, provided the exchange overlap `⟨Φ₀|𝒜 Φ₀⟩` is nonzero. -/
theorem srsEnergy1_eq_pol_add_exch (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ)
    (hOverlap : exchangeOverlap 𝒜 Φ₀ ≠ 0) :
    srsEnergy1 V 𝒜 Φ₀ = polarizationEnergy1 V Φ₀ + exchangeEnergy1 V 𝒜 Φ₀ := by
  rw [srsEnergy1, exchangeEnergy1]
  field_simp
  ring

/-! ### IM-06.4 · first order as a derivative -/

/-- **IM-06.4.** For a polarization function continuous at `λ = 0` with `Φ_pol(0) = Φ₀` and
nonzero exchange overlap, the SRS energy has derivative `E⁽¹⁾` at `λ = 0`. -/
theorem hasDerivAt_srsEnergy (V 𝒜 : Matrix ι ι ℂ) (Φ₀ : ι → ℂ) (Φpol : ℝ → ι → ℂ)
    (hCont : ContinuousAt Φpol 0) (hZero : Φpol 0 = Φ₀) (hOverlap : exchangeOverlap 𝒜 Φ₀ ≠ 0) :
    HasDerivAt (srsEnergy V 𝒜 Φ₀ Φpol) (srsEnergy1 V 𝒜 Φ₀) 0 := by
  set g : ℝ → ℂ := fun t ↦
    star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φpol t)) / (star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φpol t)) with hg
  have hD0 : star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φpol 0) ≠ 0 := by rwa [hZero]
  have hgCont : ContinuousAt g 0 := by
    have hN : ContinuousAt (fun t ↦ star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φpol t))) 0 := by
      simpa only [mulVec_mulVec] using continuousAt_functional (star Φ₀) (V * 𝒜) hCont
    exact hN.div (continuousAt_functional (star Φ₀) 𝒜 hCont) hD0
  have hg0 : g 0 = srsEnergy1 V 𝒜 Φ₀ := by simp [g, hZero, srsEnergy1, exchangeOverlap]
  have hEq : srsEnergy V 𝒜 Φ₀ Φpol = fun t : ℝ ↦ (t : ℂ) * g t := by
    funext t; simp [srsEnergy, g, mul_div_assoc]
  rw [hasDerivAt_iff_isLittleO, hEq]
  have hSmall : (fun t : ℝ ↦ g t - g 0) =o[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    simpa using (hgCont.tendsto.sub_const (g 0))
  have hBig : (fun t : ℝ ↦ (t : ℂ)) =O[𝓝 0] (fun t : ℝ ↦ t - 0) :=
    isBigO_of_le _ fun t ↦ by simp
  refine (hBig.mul_isLittleO hSmall).congr' ?_ ?_
  · filter_upwards with t
    rw [← hg0]
    simp [Complex.real_smul]
    ring
  · filter_upwards with t
    simp

/-! ### IM-06.5 · second order -/

/-- **IM-06.5.** If the polarization function has derivative `Φ₁` at `λ = 0`, `Φ_pol(0) = Φ₀` and
the exchange overlap is nonzero, then `E_SRS(λ) = λ E⁽¹⁾ + λ² E⁽²⁾ + o(λ²)` with the SRS
second-order energy `E⁽²⁾ = (⟨Φ₀|V𝒜Φ₁⟩ − E⁽¹⁾⟨Φ₀|𝒜Φ₁⟩)/⟨Φ₀|𝒜Φ₀⟩`. -/
theorem srsEnergy_second_order (V 𝒜 : Matrix ι ι ℂ) (Φ₀ Φ₁ : ι → ℂ) (Φpol : ℝ → ι → ℂ)
    (hDeriv : HasDerivAt Φpol Φ₁ 0) (hZero : Φpol 0 = Φ₀)
    (hOverlap : exchangeOverlap 𝒜 Φ₀ ≠ 0) :
    (fun t : ℝ ↦ srsEnergy V 𝒜 Φ₀ Φpol t - (t : ℂ) * srsEnergy1 V 𝒜 Φ₀ -
      (t : ℂ) ^ 2 * srsEnergy2 V 𝒜 Φ₀ Φ₁) =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  set g : ℝ → ℂ := fun t ↦
    star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φpol t)) / (star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φpol t)) with hg
  have hD0 : star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φpol 0) ≠ 0 := by rwa [hZero]
  have hN : HasDerivAt (fun t ↦ star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φpol t)))
      (star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φ₁))) 0 := by
    simpa only [mulVec_mulVec] using hasDerivAt_functional (star Φ₀) (V * 𝒜) hDeriv
  have hD := hasDerivAt_functional (star Φ₀) 𝒜 hDeriv
  have hgDeriv : HasDerivAt g (srsEnergy2 V 𝒜 Φ₀ Φ₁) 0 := by
    convert hN.div hD hD0 using 1
    rw [hZero, srsEnergy2, srsEnergy1]
    have hOv' : star Φ₀ ⬝ᵥ (𝒜 *ᵥ Φ₀) ≠ 0 := hOverlap
    unfold exchangeOverlap
    field_simp
  have hg0 : g 0 = srsEnergy1 V 𝒜 Φ₀ := by simp [g, hZero, srsEnergy1, exchangeOverlap]
  have hEq : srsEnergy V 𝒜 Φ₀ Φpol = fun t : ℝ ↦ (t : ℂ) * g t := by
    funext t; simp [srsEnergy, g, mul_div_assoc]
  have hSmall := hasDerivAt_iff_isLittleO.mp hgDeriv
  have hBig : (fun t : ℝ ↦ (t : ℂ)) =O[𝓝 0] (fun t : ℝ ↦ t) :=
    isBigO_of_le _ fun t ↦ by simp
  refine (hBig.mul_isLittleO hSmall).congr' ?_ ?_
  · filter_upwards with t
    rw [hEq, ← hg0]
    simp [Complex.real_smul]
    ring
  · filter_upwards with t
    simp [sq]

/-! ### IM-06.6 · vanishing exchange -/

/-- **IM-06.6.** If `Φ₀` is normalized and already an eigenvector of `𝒜` with real eigenvalue
`c ≠ 0` (no exchange correction needed), the first-order exchange energy vanishes and the SRS
first-order energy is the polarization energy. If moreover `𝒜` is Hermitian and commutes with `V`
and `Φ₁` is orthogonal to `Φ₀` (intermediate normalization), the SRS second-order energy is the
Rayleigh–Schrödinger expression `⟨Φ₀|V Φ₁⟩`. -/
theorem sapt_reduces_to_rs (V 𝒜 : Matrix ι ι ℂ) (Φ₀ Φ₁ : ι → ℂ) (c : ℝ)
    (hNorm : star Φ₀ ⬝ᵥ Φ₀ = 1) (hEig : 𝒜 *ᵥ Φ₀ = (c : ℂ) • Φ₀) (hc : c ≠ 0) :
    exchangeEnergy1 V 𝒜 Φ₀ = 0 ∧ srsEnergy1 V 𝒜 Φ₀ = polarizationEnergy1 V Φ₀ ∧
      (𝒜.IsHermitian → 𝒜 * V = V * 𝒜 → star Φ₀ ⬝ᵥ Φ₁ = 0 →
        srsEnergy2 V 𝒜 Φ₀ Φ₁ = star Φ₀ ⬝ᵥ (V *ᵥ Φ₁)) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hOv : exchangeOverlap 𝒜 Φ₀ = c := by
    rw [exchangeOverlap, hEig, dotProduct_smul, hNorm, smul_eq_mul, mul_one]
  have hNum : star Φ₀ ⬝ᵥ (V *ᵥ (𝒜 *ᵥ Φ₀)) = c * polarizationEnergy1 V Φ₀ := by
    rw [hEig, mulVec_smul, dotProduct_smul, smul_eq_mul, polarizationEnergy1]
  have h1 : srsEnergy1 V 𝒜 Φ₀ = polarizationEnergy1 V Φ₀ := by
    rw [srsEnergy1, hOv, hNum]; field_simp
  refine ⟨?_, h1, ?_⟩
  · rw [exchangeEnergy1, hOv, hNum]; ring
  · intro hA hComm hOrth
    -- `⟨Φ₀|𝒜 x⟩ = c ⟨Φ₀|x⟩` for Hermitian `𝒜`.
    have hAdj (x : ι → ℂ) : star Φ₀ ⬝ᵥ (𝒜 *ᵥ x) = c * star Φ₀ ⬝ᵥ x := by
      have hRow : star Φ₀ ᵥ* 𝒜 = star (𝒜 *ᵥ Φ₀) := by rw [star_mulVec, hA.eq]
      rw [dotProduct_mulVec, hRow, hEig, star_smul, Complex.star_def,
        Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
    rw [srsEnergy2, hOv, mulVec_mulVec, ← hComm, ← mulVec_mulVec, hAdj, hAdj, hOrth]
    field_simp
    ring

/-! ### IM-06.7 · the QM-13 antisymmetrizer satisfies the hypotheses -/

/-- **IM-06.7.** The antisymmetrizer of QM-13 (lean_dft `QM.ManyBody.anti`), as a matrix on
`N`-electron configurations in the orbitals `X`, is idempotent and Hermitian. -/
theorem antisymmetrizerMatrix_idem_herm (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) :
    antisymmetrizerMatrix X N * antisymmetrizerMatrix X N = antisymmetrizerMatrix X N ∧
      (antisymmetrizerMatrix X N).IsHermitian := by
  refine ⟨?_, ?_⟩
  · rw [antisymmetrizerMatrix, ← LinearMap.toMatrix'_comp, QM.ManyBody.anti_comp_anti]
  · ext x y
    have h := QM.ManyBody.ip_anti_left (𝕜 := ℂ) (Pi.single x 1 : (Fin N → X) → ℂ)
      (Pi.single y 1)
    simp only [QM.ManyBody.ip] at h
    simpa [conjTranspose_apply, antisymmetrizerMatrix, LinearMap.toMatrix'_apply,
      Pi.single_apply] using h

end Coelestis.Intermolecular
