import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# ES-04 · Born–Huang expansion in a finite electronic space

A nuclear configuration is a point of a real vector space. The nuclear kinetic operator is
a negatively weighted sum of second derivatives along fixed directions (Cartesian coordinate
vectors in the usual mass-weighted Laplacian). At the configuration of interest, each nuclear
amplitude and each member of the moving orthonormal electronic basis is twice continuously
differentiable along the chosen lines. The electronic operator has those basis vectors as
eigenvectors at the point, with real energies. The basis expansion reconstructs any electronic
fiber of the molecular wavefunction. Projection of the molecular Hamiltonian in this basis
applies the second-order product rule, giving both first- and second-derivative couplings.

Along a differentiable electronic eigenbranch, a Hermitian electronic operator at the point
and a nonzero gap to another eigenstate give the off-diagonal derivative coupling by
differentiating the eigenvalue equation. The differentiability and the eigenpair relation
are assumed locally. These results concern a finite electronic space with continuum nuclear
coordinates. They leave infinite and continuous electronic spectra, the existence of smooth
eigenbases, and gap closure outside their scope.
-/

namespace Coelestis.ExcitedStates

open scoped BigOperators InnerProductSpace
open Filter Topology

variable {X E ι α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι] [Fintype α]

/-- A nuclear coordinate line through `R` in the direction `v`. -/
def bornHuangLine [AddCommGroup X] [Module ℝ X] (R v : X) (t : ℝ) : X := R + t • v

/-- The molecular wavefunction represented by nuclear amplitudes in a moving electronic basis. -/
noncomputable def bornHuangWavefunction (b : X → OrthonormalBasis ι ℂ E)
    (φ : ι → X → ℂ) (R : X) : E :=
  ∑ i, φ i R • b R i

/-- Pointwise completeness of the finite orthonormal electronic basis. -/
theorem bornHuang_expansion (b : X → OrthonormalBasis ι ℂ E) (ψ : X → E) (R : X) :
    bornHuangWavefunction b (fun i x => ⟪b x i, ψ x⟫_ℂ) R = ψ R := by
  exact (b R).sum_repr' (ψ R)

private theorem bornHuang_secondDerivative_smul {φ : ℝ → ℂ} {χ : ℝ → E} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t) (hχ : ContDiffAt ℝ 2 χ t) :
    deriv (deriv (fun s => φ s • χ s)) t =
      φ t • deriv (deriv χ) t + 2 • (deriv φ t • deriv χ t) +
        deriv (deriv φ) t • χ t := by
  have hφ' := (hφ.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hχ' := (hχ.derivWithin (m := 1) (by decide)).differentiableAt (by decide)
  have hFirst : deriv (fun s => φ s • χ s) =ᶠ[𝓝 t]
      (fun s => φ s • deriv χ s + deriv φ s • χ s) := by
    filter_upwards [hφ.eventually (by decide), hχ.eventually (by decide)] with s hφs hχs
    exact deriv_fun_smul (hφs.differentiableAt (by decide)) (hχs.differentiableAt (by decide))
  have hProd := ((hφ.differentiableAt (by decide)).hasDerivAt.fun_smul hχ'.hasDerivAt).fun_add
    (hφ'.hasDerivAt.fun_smul (hχ.differentiableAt (by decide)).hasDerivAt)
  have hProd' :
      deriv (fun s => φ s • deriv χ s + deriv φ s • χ s) t =
        (φ t • deriv (deriv χ) t + deriv φ t • deriv χ t) +
          (deriv φ t • deriv χ t + deriv (deriv φ) t • χ t) := by
    exact hProd.deriv
  rw [hFirst.deriv_eq, hProd']
  simp only [two_nsmul]
  abel

/-- Projection of the molecular Hamiltonian onto an adiabatic electronic channel.
`weight a` is the nuclear kinetic prefactor of the direction `v a`. -/
theorem bornHuang_projectedHamiltonian [AddCommGroup X] [Module ℝ X] (b : X → OrthonormalBasis ι ℂ E)
    (φ : ι → X → ℂ) (R : X) (v : α → X) (weight : α → ℝ)
    (H : E →ₗ[ℂ] E) (energy : ι → ℝ)
    (hEigen : ∀ i, H (b R i) = (energy i : ℂ) • b R i)
    (hφ : ∀ a i, ContDiffAt ℝ 2 (fun t => φ i (bornHuangLine R (v a) t)) 0)
    (hb : ∀ a i, ContDiffAt ℝ 2 (fun t => b (bornHuangLine R (v a) t) i) 0)
    (k : ι) :
    let ψ := bornHuangWavefunction b φ
    let amplitude a i := fun t => φ i (bornHuangLine R (v a) t)
    let state a i := fun t => b (bornHuangLine R (v a) t) i
    ⟪b R k, H (ψ R) - ∑ a, (weight a : ℂ) •
        deriv (deriv (fun t => ψ (bornHuangLine R (v a) t))) 0⟫_ℂ =
      (energy k : ℂ) * φ k R - ∑ a, (weight a : ℂ) *
        (deriv (deriv (amplitude a k)) 0 + ∑ i,
          (2 * ⟪b R k, deriv (state a i) 0⟫_ℂ * deriv (amplitude a i) 0 +
            ⟪b R k, deriv (deriv (state a i)) 0⟫_ℂ * φ i R)) := by
  classical
  dsimp only
  have hDiagonal (c : ι → ℂ) :
      (∑ i, c i * ⟪b R k, b R i⟫_ℂ) = c k := by
    simp [(b R).inner_eq_ite, mul_ite, eq_comm (a := k)]
  have hPotential :
      ⟪b R k, H (bornHuangWavefunction b φ R)⟫_ℂ = (energy k : ℂ) * φ k R := by
    simp only [bornHuangWavefunction, map_sum, map_smul, hEigen, inner_sum,
      inner_smul_right, ← mul_assoc]
    rw [hDiagonal]
    ring
  have hKinetic (a : α) :
      ⟪b R k, deriv (deriv (fun t => bornHuangWavefunction b φ (bornHuangLine R (v a) t))) 0⟫_ℂ =
        deriv (deriv (fun t => φ k (bornHuangLine R (v a) t))) 0 + ∑ i,
          (2 * ⟪b R k, deriv (fun t => b (bornHuangLine R (v a) t) i) 0⟫_ℂ *
              deriv (fun t => φ i (bornHuangLine R (v a) t)) 0 +
            ⟪b R k, deriv (deriv (fun t => b (bornHuangLine R (v a) t) i)) 0⟫_ℂ * φ i R) := by
    let f (i : ι) (t : ℝ) := φ i (bornHuangLine R (v a) t)
    let g (i : ι) (t : ℝ) := b (bornHuangLine R (v a) t) i
    have hC2 (i : ι) : ContDiffAt ℝ 2 (fun t => f i t • g i t) 0 :=
      (hφ a i).smul (hb a i)
    have hFirst : deriv (fun t => ∑ i, f i t • g i t) =ᶠ[𝓝 0]
        (fun t => ∑ i, deriv (fun s => f i s • g i s) t) := by
      filter_upwards [eventually_all.mpr (fun i => (hC2 i).eventually (by decide))] with t ht
      exact (HasDerivAt.fun_sum fun i _ => (ht i).differentiableAt (by decide) |>.hasDerivAt).deriv
    have hSecond : deriv (fun t => ∑ i, deriv (fun s => f i s • g i s) t) 0 =
        ∑ i, deriv (deriv (fun s => f i s • g i s)) 0 :=
      (HasDerivAt.fun_sum fun i _ =>
        ((hC2 i).derivWithin (m := 1) (by decide)).differentiableAt (by decide)
          |>.hasDerivAt).deriv
    have hf0 (i : ι) : f i 0 = φ i R := by simp [f, bornHuangLine]
    have hg0 (i : ι) : g i 0 = b R i := by simp [g, bornHuangLine]
    change ⟪b R k, deriv (deriv (fun t => ∑ i, f i t • g i t)) 0⟫_ℂ = _
    rw [hFirst.deriv_eq, hSecond]
    have hTerms (i : ι) :
        ⟪b R k, deriv (deriv (fun t => f i t • g i t)) 0⟫_ℂ =
          deriv (deriv (f i)) 0 * ⟪b R k, b R i⟫_ℂ +
          (2 * ⟪b R k, deriv (g i) 0⟫_ℂ * deriv (f i) 0 +
            ⟪b R k, deriv (deriv (g i)) 0⟫_ℂ * φ i R) := by
      rw [bornHuang_secondDerivative_smul (φ := f i) (χ := g i) (hφ a i) (hb a i), hf0, hg0]
      simp only [two_nsmul, inner_add_right, inner_smul_right]
      ring
    simp only [inner_sum, hTerms, Finset.sum_add_distrib, hDiagonal]
    rfl
  simp only [inner_sub_right, inner_sum, inner_smul_right, hPotential, hKinetic]

/-- The off-diagonal derivative coupling along a real parameter, divided by the signed
electronic energy gap. The eigenbranch relation is required in a neighborhood of `t`. -/
theorem bornHuang_derivativeCoupling (H : ℝ → E →L[ℂ] E) (χ : ℝ → E)
    (energy : ℝ → ℝ) (u : E) (leftEnergy t : ℝ)
    (hH : DifferentiableAt ℝ (fun s => (H s).restrictScalars ℝ) t)
    (hχ : DifferentiableAt ℝ χ t)
    (hEnergy : DifferentiableAt ℝ (fun s => (energy s : ℂ)) t)
    (hEigen : ∀ᶠ s in 𝓝 t, H s (χ s) = (energy s : ℂ) • χ s)
    (hAdjoint : ∀ x y, ⟪x, H t y⟫_ℂ = ⟪H t x, y⟫_ℂ)
    (hLeft : H t u = (leftEnergy : ℂ) • u) (hOrth : ⟪u, χ t⟫_ℂ = 0)
    (hGap : energy t ≠ leftEnergy) :
    ⟪u, deriv χ t⟫_ℂ =
      ⟪u, (deriv (fun s => (H s).restrictScalars ℝ) t) (χ t)⟫_ℂ /
        ((energy t : ℂ) - (leftEnergy : ℂ)) := by
  have hApply := hH.hasDerivAt.clm_apply hχ.hasDerivAt
  have hScale := hEnergy.hasDerivAt.fun_smul hχ.hasDerivAt
  have hEigen' : (fun s => H s (χ s)) =ᶠ[𝓝 t] (fun s => (energy s : ℂ) • χ s) :=
    hEigen
  have hDiff := (hApply.congr_of_eventuallyEq hEigen'.symm).unique hScale
  have hInner := congrArg (fun z : E => ⟪u, z⟫_ℂ) hDiff
  change ⟪u, (deriv (fun s => (H s).restrictScalars ℝ) t) (χ t) + H t (deriv χ t)⟫_ℂ =
    ⟪u, (energy t : ℂ) • deriv χ t + deriv (fun s => (energy s : ℂ)) t • χ t⟫_ℂ at hInner
  simp only [inner_add_right, hAdjoint u (deriv χ t), hLeft, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hOrth, mul_zero, add_zero] at hInner
  rw [eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hGap))]
  linear_combination -hInner

end Coelestis.ExcitedStates
