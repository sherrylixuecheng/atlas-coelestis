import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Van Cittert–Zernike theorem for a finite set of incoherent point sources

A quasi-monochromatic source consists of finitely many point emitters `k : ι` at (angular)
transverse positions `θ k`. In the far-field (Fraunhofer, paraxial) regime the field at the
transverse observation coordinate `x` is the superposition
`E(x) = ∑ₖ aₖ e^{−iκ θₖ x}`, with wavenumber `κ` and complex amplitudes `aₖ`. The amplitudes
fluctuate: they are indexed by the realizations `ω : Ω` of a finite, uniformly weighted ensemble
(`Ω` nonempty), and the ensemble average is `⟨f⟩ = |Ω|⁻¹ ∑_ω f(ω)`. The mutual coherence
(equal-time mutual intensity) is `Γ(x₁, x₂) = ⟨E(x₁) E(x₂)*⟩`.

Setting and assumptions, each an explicit hypothesis:
* `hIncoherent`: the sources are mutually incoherent with intensities `I_k`:
  `⟨a_j a_k*⟩ = δ_jk I_j`, written as `∑_ω a_ω j (a_ω k)* = |Ω| · δ_jk I_j`.
* `hIntensityNonneg` (only for the bound): `I_k ≥ 0` (it follows from the case `j = k` of
  `hIncoherent`, but is stated separately for clarity).
The propagation phase is the paraxial far-field factor `e^{−iκθₖx}`; overall phase factors common
to all sources (such as `e^{iκR}` and the quadratic Fresnel term in `x`) cancel in `Γ` and are
omitted.

Results:
* `mutualCoherence_eq_fourier` (the theorem): `Γ(x₁, x₂) = ∑ₖ I_k e^{−iκθₖ(x₁ − x₂)}`. The
  mutual coherence is the (discrete) Fourier transform of the source intensity distribution,
  evaluated at the separation `x₁ − x₂`.
* `mutualCoherence_diag`: `Γ(x, x) = ∑ₖ I_k` (intensities of incoherent sources add).
* `mutualCoherence_shift`: `Γ(x₁ + s, x₂ + s) = Γ(x₁, x₂)` (depends only on the separation).
* `norm_mutualCoherence_le`: `‖Γ(x₁, x₂)‖ ≤ ∑ₖ I_k`, i.e. the degree of coherence
  `|γ₁₂| = |Γ(x₁, x₂)| / √(Γ(x₁,x₁) Γ(x₂,x₂))` is at most 1.

Version: finite set of incoherent point sources, one transverse dimension, far-field paraxial
phase, finite uniformly weighted ensemble. The ensemble is a modelling device; any finite
probability space with uniform weights works, and the statement only uses the second moments.

Proof sketch. Expand `E(x₁) E(x₂)*` as a double sum over sources, exchange it with the ensemble
sum, replace the averaged amplitude products by `δ_jk I_j`, and combine the two phase factors of
the surviving diagonal terms into `e^{−iκθₖ(x₁ − x₂)}`.

Not covered: extended (continuous) sources and the Fourier integral over the source plane,
partially coherent sources, two-dimensional source and observation planes (the same algebra
applies coordinatewise), finite bandwidth (cross-spectral density), the Fresnel regime, and the
derivation of the far-field phase from the wave equation.

Sources (pending verification): van Cittert, *Physica* 1, 201 (1934); Zernike, *Physica* 5, 785
(1938); Born & Wolf, *Principles of Optics*, §10.4; Goodman, *Statistical Optics*, ch. 5.

Catalogue id: EL-80. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Complex ComplexConjugate

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- Far-field paraxial field at the transverse coordinate `x` produced by point sources at
transverse positions `θ k` with complex amplitudes `a k`, wavenumber `κ`:
`E(x) = ∑ₖ aₖ e^{−iκθₖx}`. -/
noncomputable def farField (a : ι → ℂ) (κ : ℝ) (θ : ι → ℝ) (x : ℝ) : ℂ :=
  ∑ k, a k * cexp (-(((κ * θ k * x : ℝ) : ℂ) * I))

/-- Mutual coherence `Γ(x₁, x₂) = ⟨E(x₁) E(x₂)*⟩` over a finite, uniformly weighted ensemble of
amplitude realizations `a ω`. -/
noncomputable def mutualCoherence (a : Ω → ι → ℂ) (κ : ℝ) (θ : ι → ℝ) (x₁ x₂ : ℝ) : ℂ :=
  (Fintype.card Ω : ℂ)⁻¹ * ∑ ω, farField (a ω) κ θ x₁ * conj (farField (a ω) κ θ x₂)

/-- Product of the phase factor of source `j` at `x₁` with the conjugate phase factor of
source `k` at `x₂`. -/
private noncomputable def pairPhase (κ : ℝ) (θ : ι → ℝ) (x₁ x₂ : ℝ) (j k : ι) : ℂ :=
  cexp (-(((κ * θ j * x₁ : ℝ) : ℂ) * I)) * conj (cexp (-(((κ * θ k * x₂ : ℝ) : ℂ) * I)))

private lemma pairPhase_diag (κ : ℝ) (θ : ι → ℝ) (x₁ x₂ : ℝ) (k : ι) :
    pairPhase κ θ x₁ x₂ k k = cexp (-(((κ * θ k * (x₁ - x₂) : ℝ) : ℂ) * I)) := by
  unfold pairPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma farField_mul_conj (b : ι → ℂ) (κ : ℝ) (θ : ι → ℝ) (x₁ x₂ : ℝ) :
    farField b κ θ x₁ * conj (farField b κ θ x₂) =
      ∑ j, ∑ k, b j * conj (b k) * pairPhase κ θ x₁ x₂ j k := by
  unfold farField
  rw [map_sum, Fintype.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, pairPhase]
  ring

/-- **Van Cittert–Zernike theorem (finite incoherent sources).** If the sources are mutually
incoherent with intensities `I_k` (`⟨a_j a_k*⟩ = δ_jk I_j`), the far-field mutual coherence is
the Fourier transform of the intensity distribution at the separation `x₁ − x₂`:
`Γ(x₁, x₂) = ∑ₖ I_k e^{−iκθₖ(x₁ − x₂)}`. -/
theorem mutualCoherence_eq_fourier [Nonempty Ω] (a : Ω → ι → ℂ) (Ik : ι → ℝ) (κ : ℝ)
    (θ : ι → ℝ)
    (hIncoherent : ∀ j k, ∑ ω, a ω j * conj (a ω k) =
      (Fintype.card Ω : ℂ) * (if j = k then (Ik j : ℂ) else 0))
    (x₁ x₂ : ℝ) :
    mutualCoherence a κ θ x₁ x₂ =
      ∑ k, (Ik k : ℂ) * cexp (-(((κ * θ k * (x₁ - x₂) : ℝ) : ℂ) * I)) := by
  have hN : (Fintype.card Ω : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc mutualCoherence a κ θ x₁ x₂
      = (Fintype.card Ω : ℂ)⁻¹ *
          ∑ ω, ∑ j, ∑ k, a ω j * conj (a ω k) * pairPhase κ θ x₁ x₂ j k := by
        unfold mutualCoherence
        rw [Finset.sum_congr rfl fun ω _ => farField_mul_conj (a ω) κ θ x₁ x₂]
    _ = (Fintype.card Ω : ℂ)⁻¹ *
          ∑ j, ∑ k, (∑ ω, a ω j * conj (a ω k)) * pairPhase κ θ x₁ x₂ j k := by
        congr 1
        refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm)).trans ?_
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
    _ = (Fintype.card Ω : ℂ)⁻¹ *
          ∑ j, (Fintype.card Ω : ℂ) * ((Ik j : ℂ) * pairPhase κ θ x₁ x₂ j j) := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hIncoherent, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        ring
    _ = ∑ j, (Ik j : ℂ) * pairPhase κ θ x₁ x₂ j j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => inv_mul_cancel_left₀ hN _
    _ = ∑ k, (Ik k : ℂ) * cexp (-(((κ * θ k * (x₁ - x₂) : ℝ) : ℂ) * I)) :=
        Finset.sum_congr rfl fun k _ => by rw [pairPhase_diag]

/-- **Intensities add.** For incoherent sources the mean intensity at any point is the sum of
the source intensities: `Γ(x, x) = ∑ₖ I_k`. -/
theorem mutualCoherence_diag [Nonempty Ω] (a : Ω → ι → ℂ) (Ik : ι → ℝ) (κ : ℝ) (θ : ι → ℝ)
    (hIncoherent : ∀ j k, ∑ ω, a ω j * conj (a ω k) =
      (Fintype.card Ω : ℂ) * (if j = k then (Ik j : ℂ) else 0))
    (x : ℝ) :
    mutualCoherence a κ θ x x = ((∑ k, Ik k : ℝ) : ℂ) := by
  rw [mutualCoherence_eq_fourier a Ik κ θ hIncoherent x x]
  push_cast
  simp

/-- **Stationarity in space.** The mutual coherence depends only on the separation:
`Γ(x₁ + s, x₂ + s) = Γ(x₁, x₂)`. -/
theorem mutualCoherence_shift [Nonempty Ω] (a : Ω → ι → ℂ) (Ik : ι → ℝ) (κ : ℝ) (θ : ι → ℝ)
    (hIncoherent : ∀ j k, ∑ ω, a ω j * conj (a ω k) =
      (Fintype.card Ω : ℂ) * (if j = k then (Ik j : ℂ) else 0))
    (x₁ x₂ s : ℝ) :
    mutualCoherence a κ θ (x₁ + s) (x₂ + s) = mutualCoherence a κ θ x₁ x₂ := by
  rw [mutualCoherence_eq_fourier a Ik κ θ hIncoherent, mutualCoherence_eq_fourier a Ik κ θ
    hIncoherent, add_sub_add_right_eq_sub]

/-- **Degree of coherence at most one.** With nonnegative intensities,
`‖Γ(x₁, x₂)‖ ≤ ∑ₖ I_k = Γ(x, x)`. -/
theorem norm_mutualCoherence_le [Nonempty Ω] (a : Ω → ι → ℂ) (Ik : ι → ℝ) (κ : ℝ)
    (θ : ι → ℝ)
    (hIncoherent : ∀ j k, ∑ ω, a ω j * conj (a ω k) =
      (Fintype.card Ω : ℂ) * (if j = k then (Ik j : ℂ) else 0))
    (hIntensityNonneg : ∀ k, 0 ≤ Ik k) (x₁ x₂ : ℝ) :
    ‖mutualCoherence a κ θ x₁ x₂‖ ≤ ∑ k, Ik k := by
  rw [mutualCoherence_eq_fourier a Ik κ θ hIncoherent]
  calc ‖∑ k, (Ik k : ℂ) * cexp (-(((κ * θ k * (x₁ - x₂) : ℝ) : ℂ) * I))‖
      ≤ ∑ k, ‖(Ik k : ℂ) * cexp (-(((κ * θ k * (x₁ - x₂) : ℝ) : ℂ) * I))‖ :=
        norm_sum_le _ _
    _ = ∑ k, Ik k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hIntensityNonneg k)]
        simp

end Coelestis.Electromagnetism
