import QM.Finite.HellmannFeynman
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Lie.OfAssociative

/-!
# BS-19 · Nielsen–Martin quantum stress theorem, finite-dimensional version (statement)

**Theory.** Nielsen and Martin (1985): for a crystal under a homogeneous strain `ε`, the
macroscopic stress is the strain derivative of the ground-state energy per volume,
`σ_αβ = (1/Ω) ∂E/∂ε_αβ` at `ε = 0`, and by the Hellmann–Feynman theorem this derivative is the
expectation of the strain derivative of the strain-scaled Hamiltonian,
`σ_αβ = (1/Ω) ⟨ψ| ∂H/∂ε_αβ |ψ⟩`. For a uniform dilation `r ↦ λ r` the kinetic energy scales as
`λ⁻²` and a potential homogeneous of degree `k` as `λᵏ`, so the isotropic stress operator is
`−2T + kV`, the pressure `P = −tr σ / 3` obeys `3PΩ = 2⟨T⟩ − k⟨V⟩` (Coulomb, `k = −1`:
`3PΩ = 2⟨T⟩ + ⟨V⟩`), and at a stationary state satisfying the virial theorem (QM-05) the pressure
vanishes.

**Setting.** A finite-dimensional complex Hilbert space `E` and bounded operators `E →L[ℂ] E`, as in
lean_dft's `QM.Finite.HellmannFeynman` (QM-04). Strains are real `3 × 3` arrays
`NMStrain = Fin 3 → Fin 3 → ℝ` (with the sup norm). The strained Hamiltonian is any family
`H : NMStrain → E →L[ℂ] E` on a fixed space (the scaling transformation that maps the strained cell
back to the reference cell is assumed to have been applied). The energy `Ev ε` is an eigenvalue branch
of `H ε` with unit eigenvector `u` at `ε = 0`. The cell volume `Ω` is a parameter.

**Hypotheses (all explicit, all local in a ball `‖ε‖ < δ` around zero strain).** `H` is `C²` there
and self-adjoint; `Ev` is continuous there; the level `Ev ε` is uniformly isolated there (every
other eigenvalue of `H ε` lies at distance at least `g > 0`). Neither nondegeneracy nor that `Ev`
is the lowest level is needed: the result holds for any isolated level and any unit eigenvector in
it, so in particular for a nondegenerate ground state. Differentiability of `Ev` is a conclusion,
not a hypothesis.

**Definitions.** `nmStress Ω Ev Δ = (1/Ω) d/dt Ev(tΔ)|₀` is the stress contracted with a strain
direction `Δ`; the tensor components use the symmetric unit strains
`nmUnitStrain α β = (e_αβ + e_βα)/2`, so `nmStressTensor Ω Ev α β = σ_αβ`;
`nmPressure Ω Ev = −(∑_α σ_αα)/3`. For the dilation, `nmDilatedHamiltonian T V k s =
e^{−2s} T + e^{ks} V` is the Hamiltonian of the uniformly dilated system written in the logarithmic
(Hencky) strain `s`, scale factor `λ = eˢ`; it agrees to first order with the engineering strain
`λ = 1 + s`, so its derivative at `s = 0` is the same stress operator, and it is smooth for all `s`.

**Results.**
1. `nm_hellmann_feynman_local`: the Hellmann–Feynman derivative `Ev'(0) = Re⟨u, H'(0) u⟩` for a
   one-parameter family under the local hypotheses above (lean_dft's `hellmann_feynman_of_gap`
   needs them on all of `ℝ`; we reparametrize by `s ↦ (δ/2) arctan(2s/δ)`).
2. `nm_strain_hellmann_feynman`, `nm_stress_theorem`: for every strain direction `Δ`,
   `t ↦ Ev(tΔ)` is differentiable at `0` with derivative `Re⟨u, (DH(0)Δ) u⟩`, so
   `σ(Δ) = Re⟨u, (DH(0)Δ) u⟩ / Ω`; `nm_stress_tensor_component` is the `σ_αβ` case.
3. `nmUnitStrain_trace`, `nm_stress_trace`: `∑_α e_αα` is the identity strain and
   `tr σ = Re⟨u, (DH(0) 1) u⟩ / Ω`.
4. `nm_stress_trace_dilation`, `nm_pressure_virial`, `nm_pressure_virial_coulomb`: if the strain
   derivative of `H` along the isotropic direction is `−2T + kV`, then
   `tr σ = (−2⟨T⟩ + k⟨V⟩)/Ω` and `3PΩ = 2⟨T⟩ − k⟨V⟩` (`= 2⟨T⟩ + ⟨V⟩` for Coulomb).
5. `nm_dilatedHamiltonian_*` and `nm_dilation_pressure`: the explicit dilation family is smooth,
   self-adjoint, equal to `T + V` at `s = 0`, has derivative `−2T + kV` there, and its isolated level
   satisfies `dEv/ds(0) = −2⟨T⟩ + k⟨V⟩` (that is `−3PΩ`), with no assumption about the derivative.
6. `nm_dilation_stationary_of_virial`, `nm_pressure_zero_of_virial`: with the commutator hypothesis
   of QM-05 (`⁅T + V, D⁆ = iħ(W − 2T)`, `W = kV`), the virial theorem `2⟨T⟩ = k⟨V⟩` makes the
   dilation derivative and the pressure vanish.

**Not covered here.** The continuum many-electron Hamiltonian on `L²` of a periodic cell, unbounded
operators and domains; the explicit anisotropic stress operator
`−∑ᵢ (p_iα p_iβ/m − r_iβ ∂_α V)` and the derivation of `H(ε)` from the coordinate scaling
`r ↦ (1 + ε) r` (here `H` is an arbitrary `C²` family, and for the trace only its derivative along
the isotropic direction is assumed to be `−2T + kV`); Ewald sums and the long-range Coulomb
treatment in a periodic solid; the thermodynamic limit; differentiability of `Ev` in the Fréchet
sense (only directional derivatives along each strain direction are proved, which is what the
stress components use); Pulay stress from incomplete, strain-dependent basis sets; finite
temperature.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidElectronic/QuantumStress.lean` under the same names; they reuse
lean_dft's `QM.Finite.hellmann_feynman_of_gap` (QM-04) and `Coelestis.QuantumFoundations.virial_homogeneous`
(QM-05). Catalogue id BS-19.
-/

namespace Coelestis.SolidElectronic

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-- Homogeneous strains: real `3 × 3` arrays `ε αβ` (sup norm). -/
abbrev NMStrain := Fin 3 → Fin 3 → ℝ

/-- The symmetric unit strain `(e_αβ + e_βα)/2`; for `α = β` it is the unit strain `e_αα`. -/
noncomputable def nmUnitStrain (α β : Fin 3) : NMStrain := fun i j =>
  ((if i = α ∧ j = β then 1 else 0) + (if i = β ∧ j = α then 1 else 0)) / 2

/-- The identity (isotropic unit) strain `δ_ij`. -/
noncomputable def nmIdentityStrain : NMStrain := fun i j => if i = j then 1 else 0

/-- The stress contracted with a strain direction `Δ`: `(1/Ω) d/dt E(tΔ)` at `t = 0`. -/
noncomputable def nmStress (Ω : ℝ) (Ev : NMStrain → ℝ) (Δ : NMStrain) : ℝ :=
  deriv (fun t : ℝ => Ev (t • Δ)) 0 / Ω

/-- The stress tensor component `σ_αβ = (1/Ω) ∂E/∂ε_αβ` (symmetric strain variation). -/
noncomputable def nmStressTensor (Ω : ℝ) (Ev : NMStrain → ℝ) (α β : Fin 3) : ℝ :=
  nmStress Ω Ev (nmUnitStrain α β)

/-- The pressure `P = −tr σ / 3`. -/
noncomputable def nmPressure (Ω : ℝ) (Ev : NMStrain → ℝ) : ℝ :=
  -(∑ α, nmStressTensor Ω Ev α α) / 3

/-- The uniformly dilated Hamiltonian in the logarithmic strain `s` (scale factor `eˢ`): kinetic
energy `T` scales as `e^{−2s}`, a potential `V` homogeneous of degree `k` as `e^{ks}`. -/
noncomputable def nmDilatedHamiltonian (T V : E →L[ℂ] E) (k s : ℝ) : E →L[ℂ] E :=
  ((Real.exp (-2 * s) : ℝ) : ℂ) • T + ((Real.exp (k * s) : ℝ) : ℂ) • V

/-! ### A local Hellmann–Feynman theorem -/

/-- **Local Hellmann–Feynman theorem.** If a self-adjoint family `H` is `C²` on `(−δ, δ)`, and the
eigenvalue branch `Ev` is continuous and uniformly isolated (gap `g > 0`) there, then for every unit
eigenvector `u` of `H 0` with eigenvalue `Ev 0`, `Ev` is differentiable at `0` with derivative
`Re⟨u, H'(0) u⟩`. -/
theorem nm_hellmann_feynman_local {H : ℝ → E →L[ℂ] E} {Ev : ℝ → ℝ} {δ g : ℝ} {u : E}
    (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Set.Ioo (-δ) δ))
    (hSelfAdj : ∀ s ∈ Set.Ioo (-δ) δ, IsSelfAdjoint (H s))
    (hEvCont : ContinuousOn Ev (Set.Ioo (-δ) δ)) (hg : 0 < g)
    (hGap : ∀ s ∈ Set.Ioo (-δ) δ, ∀ (e : ℝ) (v : E), v ≠ 0 → H s v = (e : ℂ) • v →
      e = Ev s ∨ g ≤ |e - Ev s|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) :
    HasDerivAt Ev (inner ℂ u ((deriv H 0) u)).re 0 := by
  sorry

/-! ### Stress as the strain derivative of the energy -/

/-- **Hellmann–Feynman along a strain direction.** Under the local hypotheses, for every strain
direction `Δ` the energy `t ↦ Ev(tΔ)` is differentiable at `0` with derivative
`Re⟨u, (DH(0)Δ) u⟩`. -/
theorem nm_strain_hellmann_feynman {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g : ℝ}
    {u : E} (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) (Δ : NMStrain) :
    HasDerivAt (fun t : ℝ => Ev (t • Δ)) (inner ℂ u ((fderiv ℝ H 0 Δ) u)).re 0 := by
  sorry

/-- **Nielsen–Martin stress theorem.** The stress along a strain direction `Δ`, defined as
`(1/Ω) dE/dt`, equals `(1/Ω) Re⟨u, (DH(0)Δ) u⟩`. -/
theorem nm_stress_theorem {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g : ℝ} {u : E}
    (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) (Ω : ℝ) (Δ : NMStrain) :
    nmStress Ω Ev Δ = (inner ℂ u ((fderiv ℝ H 0 Δ) u)).re / Ω := by
  sorry

/-- **Stress tensor components.** `σ_αβ = (1/Ω) Re⟨u, (∂H/∂ε_αβ) u⟩`, the strain derivative taken
along the symmetric unit strain `(e_αβ + e_βα)/2`. -/
theorem nm_stress_tensor_component {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g : ℝ}
    {u : E} (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) (Ω : ℝ) (α β : Fin 3) :
    nmStressTensor Ω Ev α β = (inner ℂ u ((fderiv ℝ H 0 (nmUnitStrain α β)) u)).re / Ω := by
  sorry

/-- The diagonal unit strains add up to the identity strain. -/
theorem nmUnitStrain_trace : ∑ α, nmUnitStrain α α = nmIdentityStrain := by
  sorry

/-- **Trace of the stress.** `tr σ = (1/Ω) Re⟨u, (DH(0) 1) u⟩`, the strain derivative along the
isotropic direction. -/
theorem nm_stress_trace {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g : ℝ} {u : E}
    (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) (Ω : ℝ) :
    ∑ α, nmStressTensor Ω Ev α α = (inner ℂ u ((fderiv ℝ H 0 nmIdentityStrain) u)).re / Ω := by
  sorry

/-- **Trace of the stress under dilation.** If the strain derivative of `H` along the isotropic
direction is the dilation stress operator `−2T + kV` (kinetic energy scaling as `λ⁻²`, a potential
homogeneous of degree `k` as `λᵏ`), then `tr σ = (−2⟨T⟩ + k⟨V⟩)/Ω`. -/
theorem nm_stress_trace_dilation {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g : ℝ}
    {u : E} (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) (T V : E →L[ℂ] E) (k : ℝ)
    (hDilation : HasDerivAt (fun t : ℝ => H (t • nmIdentityStrain))
      (((-2 : ℝ) : ℂ) • T + ((k : ℝ) : ℂ) • V) 0) (Ω : ℝ) :
    ∑ α, nmStressTensor Ω Ev α α =
      (-2 * (inner ℂ u (T u)).re + k * (inner ℂ u (V u)).re) / Ω := by
  sorry

/-- **Pressure–virial relation.** Under the dilation hypothesis, `3PΩ = 2⟨T⟩ − k⟨V⟩`. -/
theorem nm_pressure_virial {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g : ℝ} {u : E}
    (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) (T V : E →L[ℂ] E) (k : ℝ)
    (hDilation : HasDerivAt (fun t : ℝ => H (t • nmIdentityStrain))
      (((-2 : ℝ) : ℂ) • T + ((k : ℝ) : ℂ) • V) 0) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    3 * nmPressure Ω Ev * Ω = 2 * (inner ℂ u (T u)).re - k * (inner ℂ u (V u)).re := by
  sorry

/-- **Coulomb case** (`k = −1`): `3PΩ = 2⟨T⟩ + ⟨V⟩`. -/
theorem nm_pressure_virial_coulomb {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g : ℝ}
    {u : E} (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) (T V : E →L[ℂ] E)
    (hDilation : HasDerivAt (fun t : ℝ => H (t • nmIdentityStrain))
      (((-2 : ℝ) : ℂ) • T + ((-1 : ℝ) : ℂ) • V) 0) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    3 * nmPressure Ω Ev * Ω = 2 * (inner ℂ u (T u)).re + (inner ℂ u (V u)).re := by
  sorry

/-! ### The explicit uniform dilation -/

/-- At zero dilation the Hamiltonian is `T + V`. -/
theorem nm_dilatedHamiltonian_zero (T V : E →L[ℂ] E) (k : ℝ) :
    nmDilatedHamiltonian T V k 0 = T + V := by
  sorry

/-- The dilated Hamiltonian is self-adjoint when `T` and `V` are. -/
theorem nm_dilatedHamiltonian_isSelfAdjoint {T V : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (hV : IsSelfAdjoint V) (k s : ℝ) : IsSelfAdjoint (nmDilatedHamiltonian T V k s) := by
  sorry

/-- The dilated Hamiltonian is a smooth family. -/
theorem nm_dilatedHamiltonian_contDiff (T V : E →L[ℂ] E) (k : ℝ) :
    ContDiff ℝ 2 (nmDilatedHamiltonian T V k) := by
  sorry

/-- **The dilation stress operator.** `d/ds H(s)` at `s = 0` is `−2T + kV`. -/
theorem nm_dilatedHamiltonian_hasDerivAt (T V : E →L[ℂ] E) (k : ℝ) :
    HasDerivAt (nmDilatedHamiltonian T V k) (((-2 : ℝ) : ℂ) • T + ((k : ℝ) : ℂ) • V) 0 := by
  sorry

/-- **Pressure from the dilation.** For an isolated level `Ev` of the dilated Hamiltonian (local
hypotheses on `(−δ, δ)`), `dEv/ds(0) = −2⟨T⟩ + k⟨V⟩`; with `dΩ/ds = 3Ω` this is `−3PΩ`. -/
theorem nm_dilation_pressure {T V : E →L[ℂ] E} {k δ g : ℝ} {Ev : ℝ → ℝ} {u : E}
    (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V) (hδ : 0 < δ)
    (hEvCont : ContinuousOn Ev (Set.Ioo (-δ) δ)) (hg : 0 < g)
    (hGap : ∀ s ∈ Set.Ioo (-δ) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      nmDilatedHamiltonian T V k s v = (e : ℂ) • v → e = Ev s ∨ g ≤ |e - Ev s|)
    (hu : ‖u‖ = 1) (hEig : (T + V) u = (Ev 0 : ℂ) • u) :
    HasDerivAt Ev (-2 * (inner ℂ u (T u)).re + k * (inner ℂ u (V u)).re) 0 := by
  sorry

/-- **Coulomb case of the dilation** (`k = −1`): `−dEv/ds(0) = 2⟨T⟩ + ⟨V⟩`, i.e. `3PΩ`. -/
theorem nm_dilation_pressure_coulomb {T V : E →L[ℂ] E} {δ g : ℝ} {Ev : ℝ → ℝ} {u : E}
    (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V) (hδ : 0 < δ)
    (hEvCont : ContinuousOn Ev (Set.Ioo (-δ) δ)) (hg : 0 < g)
    (hGap : ∀ s ∈ Set.Ioo (-δ) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      nmDilatedHamiltonian T V (-1) s v = (e : ℂ) • v → e = Ev s ∨ g ≤ |e - Ev s|)
    (hu : ‖u‖ = 1) (hEig : (T + V) u = (Ev 0 : ℂ) • u) :
    -deriv Ev 0 = 2 * (inner ℂ u (T u)).re + (inner ℂ u (V u)).re := by
  sorry

/-! ### Consistency with the virial theorem (QM-05) -/

/-- **Stationarity under dilation.** If `T + V` satisfies QM-05's commutator hypothesis with a
potential homogeneous of degree `k`, the isolated level of the dilated Hamiltonian has
`dEv/ds(0) = 0`: the virial theorem is the statement that the dilation pressure vanishes. -/
theorem nm_dilation_stationary_of_virial {T V : E →L[ℂ] E} {k δ g : ℝ} {Ev : ℝ → ℝ} {u : E}
    (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V) (hδ : 0 < δ)
    (hEvCont : ContinuousOn Ev (Set.Ioo (-δ) δ)) (hg : 0 < g)
    (hGap : ∀ s ∈ Set.Ioo (-δ) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      nmDilatedHamiltonian T V k s v = (e : ℂ) • v → e = Ev s ∨ g ≤ |e - Ev s|)
    (hu : ‖u‖ = 1) (hEig : (T + V) u = (Ev 0 : ℂ) • u) (D W : E →L[ℂ] E) (hbar : ℝ)
    (hHbar : hbar ≠ 0) (hComm : ⁅T + V, D⁆ = ((hbar : ℂ) * Complex.I) • (W - 2 • T))
    (hW : W = (k : ℂ) • V) :
    HasDerivAt Ev 0 0 := by
  sorry

/-- **Zero pressure at a virial state.** If moreover `H 0 = T + V` satisfies QM-05's commutator
hypothesis, the Nielsen–Martin pressure vanishes. -/
theorem nm_pressure_zero_of_virial {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g : ℝ}
    {u : E} (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) (T V : E →L[ℂ] E) (k : ℝ)
    (hDilation : HasDerivAt (fun t : ℝ => H (t • nmIdentityStrain))
      (((-2 : ℝ) : ℂ) • T + ((k : ℝ) : ℂ) • V) 0)
    (hH0 : H 0 = T + V) (D W : E →L[ℂ] E) (hbar : ℝ) (hHbar : hbar ≠ 0)
    (hComm : ⁅T + V, D⁆ = ((hbar : ℂ) * Complex.I) • (W - 2 • T)) (hW : W = (k : ℂ) • V)
    {Ω : ℝ} (hΩ : Ω ≠ 0) :
    nmPressure Ω Ev = 0 := by
  sorry

end Coelestis.SolidElectronic
