import QM.Finite.HellmannFeynman
import Coelestis.QuantumFoundations.Virial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Algebra.Lie.OfAssociative

/-!
# BS-19 · Nielsen–Martin quantum stress theorem, finite-dimensional version (proof)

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

Proofs of the statements in `CoelestisStatements/SolidElectronic/QuantumStress.lean`, under the same
names. **Proof sketch.** The local Hellmann–Feynman theorem composes `H` and `Ev` with the bounded
diffeomorphism `φ(s) = (δ/2) arctan(2s/δ)`, which maps `ℝ` into `(−δ, δ)` with `φ(0) = 0`,
`φ'(0) = 1`, applies lean_dft's global theorem to `H ∘ φ`, and undoes `φ` near `0` with its inverse
`(δ/2) tan(2y/δ)`. The strain results restrict to the line `t ↦ tΔ` (inside the ball for
`|t| < δ/(‖Δ‖ + 1)`) and use the chain rule `d/dt H(tΔ) = DH(0)Δ`; the trace uses linearity of
`DH(0)` and of the inner product; the dilation derivative is the derivative of the exponentials; the
zero-pressure results take real parts of QM-05's `virial_homogeneous`. Catalogue id BS-19.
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

/-- The bounded reparametrization `φ(s) = (δ/2) arctan(2s/δ)`. -/
private noncomputable def nmReparam (δ s : ℝ) : ℝ := δ / 2 * Real.arctan (s / (δ / 2))

/-- Its inverse near `0`, `(δ/2) tan(2y/δ)`. -/
private noncomputable def nmReparamInv (δ y : ℝ) : ℝ := δ / 2 * Real.tan (y / (δ / 2))

private lemma nmReparam_zero (δ : ℝ) : nmReparam δ 0 = 0 := by
  simp [nmReparam, Real.arctan_zero]

private lemma nmReparamInv_zero (δ : ℝ) : nmReparamInv δ 0 = 0 := by
  simp [nmReparamInv, Real.tan_zero]

private lemma nmReparam_mem {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : nmReparam δ s ∈ Set.Ioo (-δ) δ := by
  have h1 := Real.neg_pi_div_two_lt_arctan (s / (δ / 2))
  have h2 := Real.arctan_lt_pi_div_two (s / (δ / 2))
  have hπ : δ * Real.pi ≤ δ * 4 := mul_le_mul_of_nonneg_left Real.pi_le_four hδ.le
  have hlo := mul_lt_mul_of_pos_left h1 (half_pos hδ)
  have hhi := mul_lt_mul_of_pos_left h2 (half_pos hδ)
  unfold nmReparam
  exact ⟨by nlinarith, by nlinarith⟩

private lemma nmReparam_contDiff (δ : ℝ) : ContDiff ℝ 2 (nmReparam δ) := by
  show ContDiff ℝ 2 (fun s : ℝ => δ / 2 * Real.arctan (s / (δ / 2)))
  first
  | exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const _))
  | fun_prop

private lemma nmScaled_hasDerivAt {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : HasDerivAt f 1 0) : HasDerivAt (fun s => c * f (s / c)) 1 0 := by
  have hf' : HasDerivAt f 1 ((fun s : ℝ => s / c) 0) := by simpa using hf
  have h := (hf'.comp 0 ((hasDerivAt_id' (x := (0 : ℝ))).div_const c)).const_mul c
  refine h.congr_deriv ?_
  rw [one_mul, mul_one_div_cancel hc]

private lemma nmReparam_hasDerivAt {δ : ℝ} (hδ : 0 < δ) : HasDerivAt (nmReparam δ) 1 0 := by
  apply nmScaled_hasDerivAt (f := Real.arctan) (half_pos hδ).ne'
  simpa using Real.hasDerivAt_arctan (0 : ℝ)

private lemma nmReparamInv_hasDerivAt {δ : ℝ} (hδ : 0 < δ) : HasDerivAt (nmReparamInv δ) 1 0 := by
  apply nmScaled_hasDerivAt (f := Real.tan) (half_pos hδ).ne'
  simpa using (Real.hasDerivAt_tan (x := 0) (by simp))

private lemma nmReparam_inv {δ y : ℝ} (hδ : 0 < δ) (h1 : -(Real.pi / 2) < y / (δ / 2))
    (h2 : y / (δ / 2) < Real.pi / 2) : nmReparam δ (nmReparamInv δ y) = y := by
  have hc : δ / 2 ≠ 0 := (half_pos hδ).ne'
  unfold nmReparam nmReparamInv
  rw [mul_div_cancel_left₀ _ hc, Real.arctan_tan h1 h2, mul_div_cancel₀ _ hc]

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
  have hG : ContDiff ℝ 2 (fun s => H (nmReparam δ s)) :=
    hSmooth.comp_contDiff (nmReparam_contDiff δ) (nmReparam_mem hδ)
  have hGsa : ∀ s, IsSelfAdjoint (H (nmReparam δ s)) := fun s => hSelfAdj _ (nmReparam_mem hδ s)
  have hGEv : Continuous (fun s => Ev (nmReparam δ s)) :=
    hEvCont.comp_continuous (nmReparam_contDiff δ).continuous (nmReparam_mem hδ)
  have hGgap : ∀ s (e : ℝ) (v : E), v ≠ 0 → H (nmReparam δ s) v = (e : ℂ) • v →
      e = Ev (nmReparam δ s) ∨ g ≤ |e - Ev (nmReparam δ s)| :=
    fun s => hGap _ (nmReparam_mem hδ s)
  have hGEig : H (nmReparam δ 0) u = (Ev (nmReparam δ 0) : ℂ) • u := by
    rw [nmReparam_zero]; exact hEig
  have hHF := QM.Finite.hellmann_feynman_of_gap (H := fun s => H (nmReparam δ s))
    (Ev := fun s => Ev (nmReparam δ s)) (t := 0) hG hGsa hGEv hg hGgap hu hGEig
  -- the reparametrization does not change the derivative of `H` at `0`
  have hH0 : HasDerivAt H (deriv H 0) 0 :=
    ((hSmooth.differentiableOn (by decide)).differentiableAt
      (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)).hasDerivAt
  have hGd : deriv (fun s => H (nmReparam δ s)) 0 = deriv H 0 := by
    have hH0' : HasDerivAt H (deriv H 0) (nmReparam δ 0) := by
      rw [nmReparam_zero]; exact hH0
    have hcomp := hH0'.scomp 0 (nmReparam_hasDerivAt hδ)
    rw [one_smul] at hcomp
    exact hcomp.deriv
  rw [hGd] at hHF
  -- undo the reparametrization near `0`
  have hHF' : HasDerivAt (fun s => Ev (nmReparam δ s)) (inner ℂ u ((deriv H 0) u)).re
      (nmReparamInv δ 0) := by
    rw [nmReparamInv_zero]; exact hHF
  have hcomp := hHF'.comp 0 (nmReparamInv_hasDerivAt hδ)
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  have hnhds : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝 ((0 : ℝ) / (δ / 2)) := by
    rw [zero_div]
    exact Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hpre := ((continuous_id'.div_const (δ / 2)).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
    hnhds
  filter_upwards [hpre] with y hy
  have hy' : -(Real.pi / 2) < y / (δ / 2) ∧ y / (δ / 2) < Real.pi / 2 := hy
  exact (congrArg Ev (nmReparam_inv hδ hy'.1 hy'.2)).symm

/-! ### Stress as the strain derivative of the energy -/

/-- The derivative of `t ↦ H(tΔ)` at `0` is `DH(0)Δ`. -/
private lemma nm_line_hasDerivAt {H : NMStrain → E →L[ℂ] E} (hDiff : DifferentiableAt ℝ H 0)
    (Δ : NMStrain) : HasDerivAt (fun t : ℝ => H (t • Δ)) (fderiv ℝ H 0 Δ) 0 := by
  have hH0 : HasFDerivAt H (fderiv ℝ H 0) ((0 : ℝ) • Δ) := by
    rw [zero_smul]; exact hDiff.hasFDerivAt
  have hLine : HasDerivAt (fun t : ℝ => t • Δ) ((1 : ℝ) • Δ) 0 :=
    (hasDerivAt_id' (x := (0 : ℝ))).smul_const Δ
  have h := hH0.comp_hasDerivAt 0 hLine
  rw [one_smul] at h
  exact h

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
  have hpos : 0 < ‖Δ‖ + 1 := by positivity
  have hδ' : 0 < δ / (‖Δ‖ + 1) := div_pos hδ hpos
  have hline : ∀ s ∈ Set.Ioo (-(δ / (‖Δ‖ + 1))) (δ / (‖Δ‖ + 1)),
      s • Δ ∈ Metric.ball (0 : NMStrain) δ := by
    intro s hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
    have h1 : |s| * (‖Δ‖ + 1) < δ := (lt_div_iff₀ hpos).mp (abs_lt.mpr ⟨hs.1, hs.2⟩)
    nlinarith [abs_nonneg s]
  have hLineSmooth : ContDiff ℝ 2 (fun s : ℝ => s • Δ) := by
    first
    | fun_prop
    | exact contDiff_id.smul contDiff_const
  have hDiff : DifferentiableAt ℝ H 0 :=
    (hSmooth.differentiableOn (by decide)).differentiableAt (Metric.ball_mem_nhds 0 hδ)
  have hEig0 : H ((0 : ℝ) • Δ) u = (Ev ((0 : ℝ) • Δ) : ℂ) • u := by
    rw [zero_smul]; exact hEig
  have hHF := nm_hellmann_feynman_local (H := fun s : ℝ => H (s • Δ))
    (Ev := fun s : ℝ => Ev (s • Δ)) hδ' (hSmooth.comp hLineSmooth.contDiffOn hline)
    (fun s hs => hSelfAdj _ (hline s hs)) (hEvCont.comp hLineSmooth.continuous.continuousOn hline)
    hg (fun s hs => hGap _ (hline s hs)) hu hEig0
  rw [(nm_line_hasDerivAt hDiff Δ).deriv] at hHF
  exact hHF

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
  unfold nmStress
  rw [(nm_strain_hellmann_feynman hδ hSmooth hSelfAdj hEvCont hg hGap hu hEig Δ).deriv]

/-- **Stress tensor components.** `σ_αβ = (1/Ω) Re⟨u, (∂H/∂ε_αβ) u⟩`, the strain derivative taken
along the symmetric unit strain `(e_αβ + e_βα)/2`. -/
theorem nm_stress_tensor_component {H : NMStrain → E →L[ℂ] E} {Ev : NMStrain → ℝ} {δ g : ℝ}
    {u : E} (hδ : 0 < δ) (hSmooth : ContDiffOn ℝ 2 H (Metric.ball 0 δ))
    (hSelfAdj : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, IsSelfAdjoint (H ε))
    (hEvCont : ContinuousOn Ev (Metric.ball 0 δ)) (hg : 0 < g)
    (hGap : ∀ ε ∈ Metric.ball (0 : NMStrain) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      H ε v = (e : ℂ) • v → e = Ev ε ∨ g ≤ |e - Ev ε|)
    (hu : ‖u‖ = 1) (hEig : H 0 u = (Ev 0 : ℂ) • u) (Ω : ℝ) (α β : Fin 3) :
    nmStressTensor Ω Ev α β = (inner ℂ u ((fderiv ℝ H 0 (nmUnitStrain α β)) u)).re / Ω :=
  nm_stress_theorem hδ hSmooth hSelfAdj hEvCont hg hGap hu hEig Ω (nmUnitStrain α β)

/-- The diagonal unit strains add up to the identity strain. -/
theorem nmUnitStrain_trace : ∑ α, nmUnitStrain α α = nmIdentityStrain := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nmUnitStrain, nmIdentityStrain, Fin.sum_univ_three, Finset.sum_apply]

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
  rw [← nmUnitStrain_trace, map_sum, sum_apply, inner_sum, Complex.re_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun α _ =>
    nm_stress_theorem hδ hSmooth hSelfAdj hEvCont hg hGap hu hEig Ω (nmUnitStrain α α)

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
  have hDiff : DifferentiableAt ℝ H 0 :=
    (hSmooth.differentiableOn (by decide)).differentiableAt (Metric.ball_mem_nhds 0 hδ)
  rw [nm_stress_trace hδ hSmooth hSelfAdj hEvCont hg hGap hu hEig Ω,
    ← hDilation.unique (nm_line_hasDerivAt hDiff nmIdentityStrain), add_apply, smul_apply,
    smul_apply, inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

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
  unfold nmPressure
  rw [nm_stress_trace_dilation hδ hSmooth hSelfAdj hEvCont hg hGap hu hEig T V k hDilation Ω]
  have hx := div_mul_cancel₀ (-2 * (inner ℂ u (T u)).re + k * (inner ℂ u (V u)).re) hΩ
  linear_combination -hx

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
  rw [nm_pressure_virial hδ hSmooth hSelfAdj hEvCont hg hGap hu hEig T V (-1) hDilation hΩ]
  ring

/-! ### The explicit uniform dilation -/

/-- At zero dilation the Hamiltonian is `T + V`. -/
theorem nm_dilatedHamiltonian_zero (T V : E →L[ℂ] E) (k : ℝ) :
    nmDilatedHamiltonian T V k 0 = T + V := by
  simp [nmDilatedHamiltonian]

/-- The dilated Hamiltonian is self-adjoint when `T` and `V` are. -/
theorem nm_dilatedHamiltonian_isSelfAdjoint {T V : E →L[ℂ] E} (hT : IsSelfAdjoint T)
    (hV : IsSelfAdjoint V) (k s : ℝ) : IsSelfAdjoint (nmDilatedHamiltonian T V k s) := by
  have hr : ∀ r : ℝ, IsSelfAdjoint ((r : ℂ)) := fun r => by
    rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
  unfold nmDilatedHamiltonian
  exact ((hr _).smul hT).add ((hr _).smul hV)

/-- The dilated Hamiltonian is a smooth family. -/
theorem nm_dilatedHamiltonian_contDiff (T V : E →L[ℂ] E) (k : ℝ) :
    ContDiff ℝ 2 (nmDilatedHamiltonian T V k) := by
  have h1 : ContDiff ℝ 2 (fun s : ℝ => ((Real.exp (-2 * s) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have h2 : ContDiff ℝ 2 (fun s : ℝ => ((Real.exp (k * s) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  show ContDiff ℝ 2 (fun s : ℝ =>
    ((Real.exp (-2 * s) : ℝ) : ℂ) • T + ((Real.exp (k * s) : ℝ) : ℂ) • V)
  first
  | exact (h1.smul contDiff_const).add (h2.smul contDiff_const)
  | fun_prop

/-- **The dilation stress operator.** `d/ds H(s)` at `s = 0` is `−2T + kV`. -/
theorem nm_dilatedHamiltonian_hasDerivAt (T V : E →L[ℂ] E) (k : ℝ) :
    HasDerivAt (nmDilatedHamiltonian T V k) (((-2 : ℝ) : ℂ) • T + ((k : ℝ) : ℂ) • V) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ((Real.exp (-2 * s) : ℝ) : ℂ)) ((-2 : ℝ) : ℂ) 0 :=
    ((((hasDerivAt_id' (x := (0 : ℝ))).const_mul (-2)).exp).ofReal_comp).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ => ((Real.exp (k * s) : ℝ) : ℂ)) ((k : ℝ) : ℂ) 0 :=
    ((((hasDerivAt_id' (x := (0 : ℝ))).const_mul k).exp).ofReal_comp).congr_deriv (by simp)
  exact (h1.smul_const T).add (h2.smul_const V)

/-- **Pressure from the dilation.** For an isolated level `Ev` of the dilated Hamiltonian (local
hypotheses on `(−δ, δ)`), `dEv/ds(0) = −2⟨T⟩ + k⟨V⟩`; with `dΩ/ds = 3Ω` this is `−3PΩ`. -/
theorem nm_dilation_pressure {T V : E →L[ℂ] E} {k δ g : ℝ} {Ev : ℝ → ℝ} {u : E}
    (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V) (hδ : 0 < δ)
    (hEvCont : ContinuousOn Ev (Set.Ioo (-δ) δ)) (hg : 0 < g)
    (hGap : ∀ s ∈ Set.Ioo (-δ) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      nmDilatedHamiltonian T V k s v = (e : ℂ) • v → e = Ev s ∨ g ≤ |e - Ev s|)
    (hu : ‖u‖ = 1) (hEig : (T + V) u = (Ev 0 : ℂ) • u) :
    HasDerivAt Ev (-2 * (inner ℂ u (T u)).re + k * (inner ℂ u (V u)).re) 0 := by
  have hEig0 : nmDilatedHamiltonian T V k 0 u = (Ev 0 : ℂ) • u := by
    rw [nm_dilatedHamiltonian_zero]; exact hEig
  have h := nm_hellmann_feynman_local hδ (nm_dilatedHamiltonian_contDiff T V k).contDiffOn
    (fun s _ => nm_dilatedHamiltonian_isSelfAdjoint hT hV k s) hEvCont hg hGap hu hEig0
  rw [(nm_dilatedHamiltonian_hasDerivAt T V k).deriv, add_apply, smul_apply, smul_apply,
    inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at h
  exact h

/-- **Coulomb case of the dilation** (`k = −1`): `−dEv/ds(0) = 2⟨T⟩ + ⟨V⟩`, i.e. `3PΩ`. -/
theorem nm_dilation_pressure_coulomb {T V : E →L[ℂ] E} {δ g : ℝ} {Ev : ℝ → ℝ} {u : E}
    (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V) (hδ : 0 < δ)
    (hEvCont : ContinuousOn Ev (Set.Ioo (-δ) δ)) (hg : 0 < g)
    (hGap : ∀ s ∈ Set.Ioo (-δ) δ, ∀ (e : ℝ) (v : E), v ≠ 0 →
      nmDilatedHamiltonian T V (-1) s v = (e : ℂ) • v → e = Ev s ∨ g ≤ |e - Ev s|)
    (hu : ‖u‖ = 1) (hEig : (T + V) u = (Ev 0 : ℂ) • u) :
    -deriv Ev 0 = 2 * (inner ℂ u (T u)).re + (inner ℂ u (V u)).re := by
  rw [(nm_dilation_pressure hT hV hδ hEvCont hg hGap hu hEig).deriv]
  ring

/-! ### Consistency with the virial theorem (QM-05) -/

/-- Real part of QM-05's homogeneous virial theorem: `2 Re⟨T⟩ = k Re⟨V⟩`. -/
private lemma nm_virial_re (T V D W : E →L[ℂ] E) (hH : IsSelfAdjoint (T + V)) (hbar : ℝ)
    (hHbar : hbar ≠ 0) (hComm : ⁅T + V, D⁆ = ((hbar : ℂ) * Complex.I) • (W - 2 • T)) (k : ℝ)
    (hW : W = (k : ℂ) • V) (ψ : E) (energy : ℝ) (hEig : (T + V) ψ = (energy : ℂ) • ψ) :
    2 * (inner ℂ ψ (T ψ)).re = k * (inner ℂ ψ (V ψ)).re := by
  have h := congrArg Complex.re (Coelestis.QuantumFoundations.virial_homogeneous T V D W hH hbar
    hHbar hComm k hW ψ energy hEig)
  rw [Complex.re_ofReal_mul] at h
  rw [← h]
  first
  | simp [Complex.mul_re]
  | norm_num [Complex.mul_re]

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
  have hvir := nm_virial_re T V D W (hT.add hV) hbar hHbar hComm k hW u (Ev 0) hEig
  exact (nm_dilation_pressure hT hV hδ hEvCont hg hGap hu hEig).congr_deriv (by linarith)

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
  have hSA : IsSelfAdjoint (T + V) := by
    rw [← hH0]; exact hSelfAdj 0 (Metric.mem_ball_self hδ)
  have hEigTV : (T + V) u = (Ev 0 : ℂ) • u := by
    rw [← hH0]; exact hEig
  have hvir := nm_virial_re T V D W hSA hbar hHbar hComm k hW u (Ev 0) hEigTV
  have h3 := nm_pressure_virial hδ hSmooth hSelfAdj hEvCont hg hGap hu hEig T V k hDilation hΩ
  have h0 : 3 * nmPressure Ω Ev * Ω = 0 := by rw [h3]; linarith
  rcases mul_eq_zero.mp h0 with h | h
  · linarith
  · exact absurd h hΩ

end Coelestis.SolidElectronic
