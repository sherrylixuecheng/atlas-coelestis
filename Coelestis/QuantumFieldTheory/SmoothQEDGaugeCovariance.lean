import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Physlib.Electromagnetism.Kinematics.GaugeTransformation
import Physlib.Electromagnetism.Dynamics.KineticTerm
import PhyslibAlpha.Particles.QED.Fields

/-!
# QF-60 · Smooth local U(1) covariance of the matter covariant derivative

Along a real coordinate, let Dψ = ψ′ + iq Aψ. For a differentiable real
gauge parameter χ, transform ψ to exp(−iqχ)ψ and A to A+χ′. The
differentiated phase cancels the added inhomogeneous term, leaving the
same phase multiplying Dψ. This concerns the matter term at a point and
does not assume a formal jet or a spacetime integral.

Spacetime supplement (QF-60.2–QF-60.4, appended 2026-12-25 by Claude Opus 5.5 medium for the QF-18
restore). On Physlib's `SpaceTime 3` with a Dirac spinor `ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)`,
`D_μψ = ∂_μψ + i e A_μ ψ` with `A_μ = η_{μμ} A^μ`, and the Lagrangian density
`−F_{μν}F^{μν}/(4μ₀) + i ψ† γ⁰γ^μ D_μ ψ − m ψ† γ⁰ ψ` (Physlib's Maxwell `kineticTerm`,
PhyslibAlpha's chiral `kineticGamma` and `gammaMatrix`). Under `A ↦ gaugeTransform χ A`
(`A^μ + ∂^μχ`) and `ψ ↦ e^{−ieχ}ψ`, with `A` differentiable, `χ` real and `C²`, `ψ`
differentiable, `D_μψ` picks up the phase (QF-60.1 along each coordinate line), the Maxwell term
is unchanged (EL-07.1, `toFieldStrength_gaugeTransform`), and the density is invariant at every
point. Not covered: the action integral, boundary terms, and quantization.
-/

namespace Coelestis.QuantumFieldTheory

/-- The derivative of the gauge-transformed matter field has the U(1) covariant shift. -/
theorem qed_smooth_matter_covariance (q A : ℝ) (χ : ℝ → ℝ) (ψ : ℝ → ℂ)
    {t χdot : ℝ} {ψdot : ℂ} (hχ : HasDerivAt χ χdot t) (hψ : HasDerivAt ψ ψdot t) :
    deriv (fun x => Complex.exp (-(Complex.I * q) * (χ x : ℂ)) * ψ x) t +
      Complex.I * q * (A + χdot : ℝ) *
        (Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * ψ t) =
      Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * (ψdot + Complex.I * q * A * ψ t) := by
  have hχC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hχ
  have hPhase := (hχC.const_mul (-(Complex.I * q))).cexp
  have hProd := hPhase.fun_mul hψ
  have hExpr :
      deriv (fun x => Complex.exp (-(Complex.I * q) * (χ x : ℂ)) * ψ x) t =
        Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * (-(Complex.I * q) * χdot) * ψ t +
          Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * ψdot := by
    simpa using hProd.deriv
  rw [hExpr]
  push_cast
  ring

/-! ## QF-18 restore (appended 2026-12-25, Claude Opus 5.5 medium): smooth U(1) gauge invariance
of the QED Lagrangian density on spacetime, from QF-60.1 and EL-07.1. -/

section QEDDensity

open Electromagnetism ElectromagneticPotential SpaceTime minkowskiMatrix ComplexConjugate

/-- `D_μ ψ = ∂_μ ψ + i e A_μ ψ` with `A_μ = η_{μμ} A^μ`. -/
noncomputable def qedCovDeriv (e : ℝ) (A : ElectromagneticPotential 3)
    (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)) (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) :
    Fin 2 ⊕ Fin 2 → ℂ :=
  fun β => ∂_ μ ψ x β + Complex.I * e * ((η μ μ * A x μ : ℝ) : ℂ) * ψ x β

/-- `ψ ↦ e^{-i e χ} ψ`. -/
noncomputable def qedGaugePhase (e : ℝ) (χ : SpaceTime 3 → ℝ)
    (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)) : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ) :=
  fun x β => Complex.exp (-(Complex.I * e) * (χ x : ℂ)) * ψ x β

/-- The QED Lagrangian density `−F_{μν}F^{μν}/(4μ₀) + i ψ† γ⁰γ^μ D_μ ψ − m ψ† γ⁰ ψ`, with
Physlib's Maxwell term and the chiral γ matrices of PhyslibAlpha's QED jet Lagrangian. -/
noncomputable def qedLagrangianDensity (𝓕 : FreeSpace) (e m : ℝ)
    (A : ElectromagneticPotential 3)
    (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)) (x : SpaceTime 3) : ℂ :=
  (A.kineticTerm 𝓕 x : ℂ) +
    Complex.I * ∑ μ, ∑ α, ∑ β,
      QED.JetAlgebra.kineticGamma μ α β * (conj (ψ x α) * qedCovDeriv e A ψ μ x β) -
    (m : ℂ) * ∑ α, ∑ β,
      QED.JetAlgebra.gammaMatrix (Sum.inl 0) α β * (conj (ψ x α) * ψ x β)

/-- **QF-60.2 · Smooth U(1) covariance of the Dirac covariant derivative on spacetime.**
Obtained from QF-60.1 along each coordinate line. -/
theorem qedCovDeriv_gaugeTransform (e : ℝ) (A : ElectromagneticPotential 3)
    (χ : SpaceTime 3 → ℝ) (hχ : ContDiff ℝ 2 χ) (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hψ : Differentiable ℝ ψ) (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) (β : Fin 2 ⊕ Fin 2) :
    qedCovDeriv e (gaugeTransform χ A) (qedGaugePhase e χ ψ) μ x β =
      Complex.exp (-(Complex.I * e) * (χ x : ℂ)) * qedCovDeriv e A ψ μ x β := by
  set b : SpaceTime 3 := Lorentz.Vector.basis μ
  have hχd : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hLine : HasDerivAt (fun s : ℝ => x + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x
  have hx : x = x + (0 : ℝ) • b := by simp
  have hχl : HasDerivAt (fun s : ℝ => χ (x + s • b)) (fderiv ℝ χ x b) 0 :=
    (hχd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hx
  have hψl : HasDerivAt (fun s : ℝ => ψ (x + s • b)) (fderiv ℝ ψ x b) 0 :=
    (hψ x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hx
  have hψlβ : HasDerivAt (fun s : ℝ => ψ (x + s • b) β) (fderiv ℝ ψ x b β) 0 :=
    hasDerivAt_pi.1 hψl β
  have hΦd : Differentiable ℝ (qedGaugePhase e χ ψ) := by
    refine differentiable_pi.2 fun γ => ?_
    exact ((Complex.ofRealCLM.differentiable.comp hχd).const_mul _).cexp.mul
      (differentiable_pi.1 hψ γ)
  have hΦl : HasDerivAt (fun s : ℝ => qedGaugePhase e χ ψ (x + s • b))
      (fderiv ℝ (qedGaugePhase e χ ψ) x b) 0 :=
    (hΦd x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine hx
  have hDeriv : deriv (fun s : ℝ => Complex.exp (-(Complex.I * e) * (χ (x + s • b) : ℂ)) *
      ψ (x + s • b) β) 0 = ∂_ μ (qedGaugePhase e χ ψ) x β :=
    (hasDerivAt_pi.1 hΦl β).deriv
  have hQF60 := qed_smooth_matter_covariance e (η μ μ * A x μ) (fun s => χ (x + s • b))
    (fun s => ψ (x + s • b) β) hχl hψlβ
  simp only [zero_smul, add_zero] at hQF60
  rw [hDeriv] at hQF60
  have hLow : η μ μ * gaugeTransform χ A x μ = η μ μ * A x μ + ∂_ μ χ x := by
    rw [gaugeTransform_apply]
    simp only [Lorentz.Vector.apply_add, ofGradient_apply, ← mul_assoc,
      η_apply_mul_η_apply_diag, one_mul, mul_add]
  simp only [qedCovDeriv, hLow]
  rw [show ∂_ μ χ x = fderiv ℝ χ x b from rfl, show ∂_ μ ψ x β = fderiv ℝ ψ x b β from rfl]
  rw [← hQF60]
  simp only [qedGaugePhase]

/-- **QF-60.3.** Physlib's Maxwell term `−F_{μν}F^{μν}/(4μ₀)` is gauge invariant (EL-07.1). -/
theorem kineticTerm_gaugeTransform (𝓕 : FreeSpace) (A : ElectromagneticPotential 3)
    (hA : Differentiable ℝ A) (χ : SpaceTime 3 → ℝ) (hχ : ContDiff ℝ 2 χ) (x : SpaceTime 3) :
    (gaugeTransform χ A).kineticTerm 𝓕 x = A.kineticTerm 𝓕 x := by
  rw [kineticTerm, kineticTerm, toFieldStrength_gaugeTransform A χ hA hχ x]

/-- **QF-60.4 · Smooth U(1) gauge invariance of the QED Lagrangian density.** -/
theorem qed_smooth_lagrangian_gauge_invariant (𝓕 : FreeSpace) (e m : ℝ)
    (A : ElectromagneticPotential 3) (hA : Differentiable ℝ A) (χ : SpaceTime 3 → ℝ)
    (hχ : ContDiff ℝ 2 χ) (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)) (hψ : Differentiable ℝ ψ)
    (x : SpaceTime 3) :
    qedLagrangianDensity 𝓕 e m (gaugeTransform χ A) (qedGaugePhase e χ ψ) x =
      qedLagrangianDensity 𝓕 e m A ψ x := by
  have hPh : conj (Complex.exp (-(Complex.I * e) * (χ x : ℂ))) *
      Complex.exp (-(Complex.I * e) * (χ x : ℂ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [map_mul, Complex.conj_ofReal]
  have hDirac : ∀ μ α β, QED.JetAlgebra.kineticGamma μ α β *
      (conj (qedGaugePhase e χ ψ x α) *
        qedCovDeriv e (gaugeTransform χ A) (qedGaugePhase e χ ψ) μ x β) =
      QED.JetAlgebra.kineticGamma μ α β * (conj (ψ x α) * qedCovDeriv e A ψ μ x β) := by
    intro μ α β
    rw [qedCovDeriv_gaugeTransform e A χ hχ ψ hψ]
    simp only [qedGaugePhase, map_mul]
    linear_combination (QED.JetAlgebra.kineticGamma μ α β * conj (ψ x α) *
      qedCovDeriv e A ψ μ x β) * hPh
  have hMass : ∀ α β, QED.JetAlgebra.gammaMatrix (Sum.inl 0) α β *
      (conj (qedGaugePhase e χ ψ x α) * qedGaugePhase e χ ψ x β) =
      QED.JetAlgebra.gammaMatrix (Sum.inl 0) α β * (conj (ψ x α) * ψ x β) := by
    intro α β
    simp only [qedGaugePhase, map_mul]
    linear_combination (QED.JetAlgebra.gammaMatrix (Sum.inl 0) α β * conj (ψ x α) *
      ψ x β) * hPh
  unfold qedLagrangianDensity
  rw [kineticTerm_gaugeTransform 𝓕 A hA χ hχ x]
  simp only [hDirac, hMass]

end QEDDensity

end Coelestis.QuantumFieldTheory
