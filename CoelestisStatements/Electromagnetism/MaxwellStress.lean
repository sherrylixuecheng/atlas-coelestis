import CoelestisStatements.Electromagnetism.Poynting

/-!
# EL-09 · Maxwell stress tensor and conservation of field momentum (statement)

**Theory.** The electromagnetic field carries momentum. Its momentum density is
`g = ε₀ E × B` (`= S / c²` with the Poynting vector `S = E × B / μ₀` and `c² = 1/(ε₀ μ₀)`), and the
momentum flux is described by the Maxwell stress tensor

  `T_ij = ε₀ (E_i E_j − ½ δ_ij |E|²) + (1/μ₀) (B_i B_j − ½ δ_ij |B|²)`.

All four Maxwell equations (Gauss `∇ · E = ρ/ε₀`, no monopoles `∇ · B = 0`, Faraday
`∇ × E = −∂ₜB`, Ampère–Maxwell `∇ × B = μ₀ J + μ₀ ε₀ ∂ₜE`) imply the local momentum balance

  `∂ₜ g_i = Σ_j ∂_j T_ij − (ρ E + J × B)_i`:

the field momentum in a small volume changes by the stress acting on its surface minus the momentum
handed to the charges by the Lorentz force density `f = ρ E + J × B`. `T` is symmetric and its
trace is minus the field energy density, `tr T = −u` with `u = (ε₀ |E|² + |B|²/μ₀)/2` (EL-11).
The key identity is

  `Σ_j ∂_j T_ij = ε₀ ((∇ · E) E − E × (∇ × E))_i + (1/μ₀) ((∇ · B) B − B × (∇ × B))_i`.

Sign convention: `T` is the stress (force per area on the field inside a surface), as in
Jackson; some texts use the momentum flux `−T`.

**Setting.** As in EL-11 (`Electromagnetism/Poynting`): fields `Time → Space →
EuclideanSpace ℝ (Fin 3)` with physlib's `Time`, `Space`, curl `∇ ⨯`, divergence `∇ ⬝`, partial
derivative `∂[j]` along the `j`-th coordinate and time derivative `∂ₜ` — the conventions of
physlib's `Electromagnetism.ThreeDimension` Maxwell equations; cross product Mathlib
`crossProduct` (`⨯₃`) on coordinates; `T` as a `Matrix (Fin 3) (Fin 3) ℝ` in the fixed
Cartesian basis. SI units, real constants with `ε₀ ≠ 0`, `μ₀ ≠ 0` (Gauss's law is written `∇ · E = ρ/ε₀` as in physlib). The
momentum balance is **pointwise**: at one `(t, x)` it needs only that `E` and `B` are
differentiable there in `x` (at fixed `t`) and in `t` (at fixed `x`), and the four Maxwell equations
at that point; this is weaker than "C¹ fields". The constant `c` does not appear: Ampère–Maxwell is
written with `μ₀ ε₀` (for physlib's `FreeSpace`, `c² = 1/(ε₀ μ₀)` is physlib's `FreeSpace.c_sq`).
`field_momentum_conservation_of_isExtrema` instantiates the balance for every smooth solution of
physlib's Maxwell equations (an electromagnetic potential extremizing the Maxwell action with a
smooth four-current in vacuum), so the hypotheses are met by actual Maxwell fields.

**Not covered here.** The integrated form over a region
(`d/dt ∫_V g = ∮_{∂V} T · n dA − ∫_V f`, which needs the divergence theorem) and the total
momentum of field plus particles; angular momentum; media (`D`, `H`, the Abraham–Minkowski
question); radiation pressure computations; the covariant energy–momentum tensor `T^{μν}` combining
`u`, `S`, `g` and `T`; second derivatives or smoothness of the fields.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electromagnetism/MaxwellStress.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id EL-09 (propositions
EL-09.1 – EL-09.6).
-/

namespace Coelestis.Electromagnetism

open Space Time Matrix
open scoped InnerProductSpace

/-- The Maxwell stress tensor
`T_ij = ε₀ (E_i E_j − ½ δ_ij |E|²) + (B_i B_j − ½ δ_ij |B|²) / μ₀`. -/
noncomputable def maxwellStress (ε₀ μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    ε₀ * (E i * E j - (if i = j then ‖E‖ ^ 2 / 2 else 0)) +
      (B i * B j - (if i = j then ‖B‖ ^ 2 / 2 else 0)) / μ₀

/-- The momentum density of the electromagnetic field, `g = ε₀ E × B`. -/
noncomputable def emMomentumDensity (ε₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ε₀ • WithLp.toLp 2 (E.ofLp ⨯₃ B.ofLp)

/-- The Lorentz force density on charges and currents, `f = ρ E + J × B`. -/
noncomputable def lorentzForceDensity (ρ : ℝ) (E J B : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ρ • E + WithLp.toLp 2 (J.ofLp ⨯₃ B.ofLp)

/-- EL-09.1 · The Maxwell stress tensor is symmetric: `Tᵀ = T`. -/
theorem maxwellStress_transpose (ε₀ μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    (maxwellStress ε₀ μ₀ E B)ᵀ = maxwellStress ε₀ μ₀ E B := by
  sorry

/-- EL-09.2 · The trace of the Maxwell stress tensor is minus the field energy density:
`tr T = −(ε₀ |E|² + |B|²/μ₀)/2`. -/
theorem trace_maxwellStress (ε₀ μ₀ : ℝ) (E B : EuclideanSpace ℝ (Fin 3)) :
    (maxwellStress ε₀ μ₀ E B).trace = -emEnergyDensity ε₀ μ₀ E B := by
  sorry

/-- EL-09.3 · The divergence of the Maxwell stress tensor, at any point where both fields are
differentiable: `Σ_j ∂_j T_ij = ε₀ ((∇·E) E − E × (∇×E))_i + ((∇·B) B − B × (∇×B))_i / μ₀`. -/
theorem sum_deriv_maxwellStress (ε₀ μ₀ : ℝ) (E B : Space → EuclideanSpace ℝ (Fin 3)) {x : Space}
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) (i : Fin 3) :
    ∑ j, ∂[j] (fun y => maxwellStress ε₀ μ₀ (E y) (B y) i j) x =
      ε₀ * ((∇ ⬝ E) x * E x i - ((E x).ofLp ⨯₃ ((∇ ⨯ E) x).ofLp) i) +
        ((∇ ⬝ B) x * B x i - ((B x).ofLp ⨯₃ ((∇ ⨯ B) x).ofLp) i) / μ₀ := by
  sorry

/-- EL-09.4 · The rate of change of the field momentum density:
`∂ₜ g = ε₀ (∂ₜE × B + E × ∂ₜB)` at any instant where both fields are differentiable. -/
theorem deriv_emMomentumDensity (ε₀ : ℝ) {E B : Time → EuclideanSpace ℝ (Fin 3)} {t : Time}
    (hE : DifferentiableAt ℝ E t) (hB : DifferentiableAt ℝ B t) :
    ∂ₜ (fun s => emMomentumDensity ε₀ (E s) (B s)) t =
      ε₀ • WithLp.toLp 2 ((∂ₜ E t).ofLp ⨯₃ (B t).ofLp + (E t).ofLp ⨯₃ (∂ₜ B t).ofLp) := by
  sorry

/-- EL-09.5 · Conservation of field momentum, pointwise: if `E` and `B` satisfy the four
Maxwell equations with charge density `ρ` and current density `J` at `(t, x)`, then
`∂ₜ g_i = Σ_j ∂_j T_ij − (ρ E + J × B)_i` there, for every component `i`. -/
theorem field_momentum_conservation {ε₀ μ₀ : ℝ} (hε₀ : ε₀ ≠ 0) (hμ₀ : μ₀ ≠ 0)
    (E B J : Time → Space → EuclideanSpace ℝ (Fin 3)) (ρ : Time → Space → ℝ) (t : Time) (x : Space)
    (hEx : DifferentiableAt ℝ (E t) x) (hBx : DifferentiableAt ℝ (B t) x)
    (hEt : DifferentiableAt ℝ (fun s => E s x) t) (hBt : DifferentiableAt ℝ (fun s => B s x) t)
    (hGaussE : (∇ ⬝ E t) x = ρ t x / ε₀) (hGaussB : (∇ ⬝ B t) x = 0)
    (hFaraday : (∇ ⨯ E t) x = -∂ₜ (fun s => B s x) t)
    (hAmpere : (∇ ⨯ B t) x = μ₀ • J t x + μ₀ • ε₀ • ∂ₜ (fun s => E s x) t) (i : Fin 3) :
    ∂ₜ (fun s => emMomentumDensity ε₀ (E s x) (B s x)) t i =
      ∑ j, ∂[j] (fun y => maxwellStress ε₀ μ₀ (E t y) (B t y) i j) x -
        lorentzForceDensity (ρ t x) (E t x) (J t x) (B t x) i := by
  sorry

open _root_.Electromagnetism _root_.Electromagnetism.ElectromagneticPotential ContDiff in
/-- EL-09.6 · Conservation of field momentum for Maxwell fields: for a smooth electromagnetic
potential `V` in vacuum `𝓕` that extremizes the Maxwell action with a smooth four-current `J₄`
(physlib's `IsExtrema`), its fields satisfy `∂ₜ g_i = Σ_j ∂_j T_ij − (ρ E + J × B)_i` everywhere,
with `ρ`, `J` the charge and current densities of `J₄`. -/
theorem field_momentum_conservation_of_isExtrema (𝓕 : FreeSpace) (V : ElectromagneticPotential 3)
    (J₄ : LorentzCurrentDensity 3) (hExt : IsExtrema 𝓕 V J₄) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J₄) (t : Time) (x : Space) (i : Fin 3) :
    ∂ₜ (fun s => emMomentumDensity 𝓕.ε₀ (V.electricField 𝓕.c s x)
          (V.magneticField 𝓕.c s x)) t i =
      ∑ j, ∂[j] (fun y => maxwellStress 𝓕.ε₀ 𝓕.μ₀ (V.electricField 𝓕.c t y)
          (V.magneticField 𝓕.c t y) i j) x -
        lorentzForceDensity (J₄.chargeDensity 𝓕.c t x) (V.electricField 𝓕.c t x)
          (J₄.currentDensity 𝓕.c t x) (V.magneticField 𝓕.c t x) i := by
  sorry

end Coelestis.Electromagnetism
