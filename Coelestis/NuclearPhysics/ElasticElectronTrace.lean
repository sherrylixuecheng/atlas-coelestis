import Coelestis.NuclearPhysics.ElasticElectronScattering
import Coelestis.ParticlePhysics.PartonDiracRepresentation

/-!
# NP-21 · Lepton trace and lab kinematics behind the Mott and Rosenbluth numerators

Theory: one-photon-exchange elastic scattering of a massless lepton on a target. The
spin-averaged lepton tensor contracted with currents `X, Y` is `½ Tr(k̸′ X̸ k̸ Y̸)`, evaluated
with the Physlib Dirac matrices through PP-22's four-gamma trace. For a target of mass `M`
initially at rest with four-momentum `p`, the recoil momentum is `p′ = k + p − k′` and the
lab energies are `E = k·p / M`, `E′ = k′·p / M`.

Setting and assumptions: Minkowski signature (+,−,−,−); `k² = k′² = 0`, `p² = p′² = M²`.
The lab energies enter only through the invariants `k·p = ME` and `k′·p = ME′`; the
scattering angle enters through `k·k′ = 2EE′ sin²(θ/2)` exactly as in NP-21.2.

Version: this derives two inputs of NP-21.1–NP-21.3 that were supplied before: the elastic
shell relation `k·k′ = M(E − E′)` (from the four-momentum on-shell conditions) and the
spin-zero numerator `L(J, J)` with `J = p + p′` (from the Dirac trace). For spin ½ it derives
the contraction of the representative `A J⊗J + G_M²(q⊗q − Q² g)` with the massless lepton tensor:
transversality `L(X, q) = 0` eliminates the difference from the conserved tensor's `−q⊗q`. The metric trace
`g_{μν} L^{μν} = −4 k·k′` gives the numerator `A·L(J, J) + 8 (k·k′)² G_M²` of NP-21.3.

Proof sketch: expand the Minkowski product bilinearly; the trace identity reduces every
contraction to scalar products; on-shell conditions fix them in terms of `M, E, E′, k·k′`.

Not covered: the spinor completeness relation `Σ u ū = k̸` identifying the spin sum with the
trace; the spin-½ hadron tensor and its derivation from `F₁, F₂`; the phase-space factor;
two-photon exchange and Coulomb distortion.

Catalogue id: NP-21 (proposed NP-21.4–NP-21.10). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Coelestis.ParticlePhysics
open scoped Lorentz.Vector

/-- Spin-averaged massless lepton tensor contracted with `X` and `Y`: `½ Tr(k̸′ X̸ k̸ Y̸)`. -/
noncomputable def elasticLeptonTrace (k k' X Y : Lorentz.Vector) : ℂ :=
  (1 / 2 : ℂ) * Matrix.trace (partonSlash k' * partonSlash X * partonSlash k * partonSlash Y)

/-- Metric trace `g_{μν} L^{μν}` of the lepton tensor, summed over the Lorentz basis. -/
noncomputable def elasticLeptonMetricTrace (k k' : Lorentz.Vector) : ℂ :=
  ∑ μ : Fin 1 ⊕ Fin 3, ((minkowskiMatrix μ μ : ℝ) : ℂ) *
    elasticLeptonTrace k k' (Lorentz.Vector.basis μ) (Lorentz.Vector.basis μ)

/-- The lepton trace in scalar products. -/
theorem elastic_lepton_trace_eq (k k' X Y : Lorentz.Vector) :
    elasticLeptonTrace k k' X Y =
      ((2 * (⟪k', X⟫ₘ * ⟪k, Y⟫ₘ - ⟪k', k⟫ₘ * ⟪X, Y⟫ₘ + ⟪k', Y⟫ₘ * ⟪X, k⟫ₘ) : ℝ) : ℂ) := by
  rw [elasticLeptonTrace, parton_dirac_current_trace]
  push_cast
  ring

/-- Invariant mass squared of the recoil four-momentum `k + p − k′`. -/
theorem elastic_recoil_minkowski_sq (k k' p : Lorentz.Vector) :
    ⟪k + p - k', k + p - k'⟫ₘ =
      ⟪k, k⟫ₘ + ⟪p, p⟫ₘ + ⟪k', k'⟫ₘ + 2 * ⟪k, p⟫ₘ - 2 * ⟪k, k'⟫ₘ - 2 * ⟪k', p⟫ₘ := by
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  rw [Lorentz.Vector.minkowskiProduct_symm p k, Lorentz.Vector.minkowskiProduct_symm k' k,
    Lorentz.Vector.minkowskiProduct_symm p k']
  ring

/-- On-shell massless leptons and an on-shell target at rest give the elastic shell relation
`k·k′ = M(E − E′)`. -/
theorem elastic_shell_of_four_momenta (k k' p : Lorentz.Vector) (M E E' : ℝ)
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hp : ⟪p, p⟫ₘ = M ^ 2)
    (hRecoil : ⟪k + p - k', k + p - k'⟫ₘ = M ^ 2)
    (hLabE : ⟪k, p⟫ₘ = M * E) (hLabE' : ⟪k', p⟫ₘ = M * E') :
    ⟪k, k'⟫ₘ = M * (E - E') := by
  rw [elastic_recoil_minkowski_sq, hk, hk', hp, hLabE, hLabE'] at hRecoil
  linear_combination (-1 / 2 : ℝ) * hRecoil

/-- The massless lepton tensor is transverse: `L(X, k − k′) = 0`. -/
theorem elastic_lepton_trace_transverse (k k' X : Lorentz.Vector)
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) :
    elasticLeptonTrace k k' X (k - k') = 0 := by
  have hk'k : ⟪k', k⟫ₘ = ⟪k, k'⟫ₘ := Lorentz.Vector.minkowskiProduct_symm k' k
  have hXk' : ⟪X, k'⟫ₘ = ⟪k', X⟫ₘ := Lorentz.Vector.minkowskiProduct_symm X k'
  rw [elastic_lepton_trace_eq, Complex.ofReal_eq_zero]
  simp only [map_sub, ContinuousLinearMap.sub_apply, hk, hk', hk'k, hXk']
  ring

/-- The metric trace of the massless lepton tensor is `−4 k·k′`. -/
theorem elastic_lepton_metric_trace (k k' : Lorentz.Vector) :
    elasticLeptonMetricTrace k k' = ((-4 * ⟪k, k'⟫ₘ : ℝ) : ℂ) := by
  have hTerm (μ : Fin 1 ⊕ Fin 3) :
      ((minkowskiMatrix μ μ : ℝ) : ℂ) *
          elasticLeptonTrace k k' (Lorentz.Vector.basis μ) (Lorentz.Vector.basis μ) =
        ((4 * (minkowskiMatrix μ μ * k' μ * k μ) - 2 * ⟪k', k⟫ₘ : ℝ) : ℂ) := by
    have hBasis : (Lorentz.Vector.basis μ : Lorentz.Vector) μ = 1 := by
      simp [Lorentz.Vector.basis_apply]
    have hη := minkowskiMatrix.η_apply_mul_η_apply_diag μ
    rw [elastic_lepton_trace_eq, ← Complex.ofReal_mul, Complex.ofReal_inj]
    simp only [Lorentz.Vector.minkowskiProduct_basis_left,
      Lorentz.Vector.minkowskiProduct_basis_right, hBasis]
    linear_combination (4 * minkowskiMatrix μ μ * k' μ * k μ - 2 * ⟪k', k⟫ₘ) * hη
  have hSum : ∑ μ : Fin 1 ⊕ Fin 3, (4 * (minkowskiMatrix μ μ * k' μ * k μ) - 2 * ⟪k', k⟫ₘ) =
      4 * ⟪k', k⟫ₘ - 8 * ⟪k', k⟫ₘ := by
    rw [Lorentz.Vector.minkowskiProduct_toCoord_minkowskiMatrix k' k]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  unfold elasticLeptonMetricTrace
  rw [Finset.sum_congr rfl (fun μ _ => hTerm μ), ← Complex.ofReal_sum, Complex.ofReal_inj, hSum,
    Lorentz.Vector.minkowskiProduct_symm k' k]
  ring

/-- Spin-zero numerator from the Dirac trace: with `J = p + p′` the lepton trace is the
charge-current numerator of NP-21.2 in lab invariants. -/
theorem elastic_charge_numerator_of_trace (k k' p : Lorentz.Vector) (M E E' : ℝ)
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hp : ⟪p, p⟫ₘ = M ^ 2)
    (hRecoil : ⟪k + p - k', k + p - k'⟫ₘ = M ^ 2)
    (hLabE : ⟪k, p⟫ₘ = M * E) (hLabE' : ⟪k', p⟫ₘ = M * E') :
    elasticLeptonTrace k k' (p + (k + p - k')) (p + (k + p - k')) =
      (elasticChargeNumerator M E E' ⟪k, k'⟫ₘ : ℂ) := by
  have hShell := elastic_shell_of_four_momenta k k' p M E E' hk hk' hp hRecoil hLabE hLabE'
  have hpk : ⟪p, k⟫ₘ = M * E := by
    rw [Lorentz.Vector.minkowskiProduct_symm]
    exact hLabE
  have hpk' : ⟪p, k'⟫ₘ = M * E' := by
    rw [Lorentz.Vector.minkowskiProduct_symm]
    exact hLabE'
  have hk'k : ⟪k', k⟫ₘ = ⟪k, k'⟫ₘ := Lorentz.Vector.minkowskiProduct_symm k' k
  rw [elastic_lepton_trace_eq, Complex.ofReal_inj]
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    hk, hk', hp, hLabE, hLabE', hpk, hpk', hk'k]
  unfold elasticChargeNumerator
  linear_combination 8 * ⟪k, k'⟫ₘ * hShell

/-- Spin-half numerator: contract the representative of the conserved tensor modulo longitudinal terms
`A J⊗J + G_M²(q⊗q − Q² g)` with the transverse lepton tensor, using `q = k − k′`, `Q² = 2 k·k′`. -/
theorem rosenbluth_numerator_of_trace (k k' p : Lorentz.Vector) (M E E' A GM : ℝ)
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hp : ⟪p, p⟫ₘ = M ^ 2)
    (hRecoil : ⟪k + p - k', k + p - k'⟫ₘ = M ^ 2)
    (hLabE : ⟪k, p⟫ₘ = M * E) (hLabE' : ⟪k', p⟫ₘ = M * E') :
    (A : ℂ) * elasticLeptonTrace k k' (p + (k + p - k')) (p + (k + p - k')) +
        (GM : ℂ) ^ 2 * (elasticLeptonTrace k k' (k - k') (k - k') -
          ((2 * ⟪k, k'⟫ₘ : ℝ) : ℂ) * elasticLeptonMetricTrace k k') =
      ((A * elasticChargeNumerator M E E' ⟪k, k'⟫ₘ + 8 * ⟪k, k'⟫ₘ ^ 2 * GM ^ 2 : ℝ) : ℂ) := by
  rw [elastic_charge_numerator_of_trace k k' p M E E' hk hk' hp hRecoil hLabE hLabE',
    elastic_lepton_trace_transverse k k' (k - k') hk hk', elastic_lepton_metric_trace]
  push_cast
  ring

/-- Mott cross section with recoil from four-momenta: the shell relation and the spin-zero
numerator are derived, not supplied. -/
theorem mott_spin_zero_cross_section_of_trace (k k' p : Lorentz.Vector)
    (α M E E' s formSq : ℝ)
    (hM : 0 < M) (hEpos : 0 < E) (hE'pos : 0 < E') (hs : 0 < s)
    (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) (hp : ⟪p, p⟫ₘ = M ^ 2)
    (hRecoil : ⟪k + p - k', k + p - k'⟫ₘ = M ^ 2)
    (hLabE : ⟪k, p⟫ₘ = M * E) (hLabE' : ⟪k', p⟫ₘ = M * E')
    (hTransfer : ⟪k, k'⟫ₘ = 2 * E * E' * s) :
    elasticBornCrossSection α M E E' ⟪k, k'⟫ₘ
        (formSq * (elasticLeptonTrace k k' (p + (k + p - k')) (p + (k + p - k'))).re) =
      α ^ 2 / (4 * E ^ 2 * s ^ 2) * (E' / E) * (1 - s) * formSq := by
  rw [elastic_charge_numerator_of_trace k k' p M E E' hk hk' hp hRecoil hLabE hLabE',
    Complex.ofReal_re]
  exact mott_spin_zero_cross_section α M E E' s ⟪k, k'⟫ₘ formSq hM hEpos hE'pos hs
    (elastic_shell_of_four_momenta k k' p M E E' hk hk' hp hRecoil hLabE hLabE') hTransfer

end Coelestis.NuclearPhysics
