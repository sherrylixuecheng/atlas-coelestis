import CoelestisStatements.NuclearPhysics.ElasticElectronTrace
import CoelestisStatements.NuclearPhysics.ElasticElectronPhaseSpace

/-!
# NP-21 · Lab four-momenta joining the lepton trace to the two-body phase space

**Theory.** One-photon-exchange elastic scattering of a massless lepton on a target of mass `M`
at rest. NP-21.4–NP-21.10 (`ElasticElectronTrace`) work with abstract four-momenta `k, k′, p`
and NP-21.11–NP-21.14 (`ElasticElectronPhaseSpace`) work with the lab variables `(E, x, s)`:
incoming energy `E`, outgoing lepton energy `x = |k′|`, `s = sin²(θ/2)`. Here the two are joined
by the explicit lab four-momenta, in the (+,−,−,−) signature and coordinates `(t, x, y, z)`:

* `k = (E, 0, 0, E)` (beam along `z`),
* `k′ = (x, x sin θ, 0, x cos θ)` with `cos θ = 1 − 2s`, `sin θ = 2√(s(1 − s))`,
* `p = (M, 0, 0, 0)` (target at rest).

**Setting and assumptions.** `0 ≤ s ≤ 1` (so that `θ ∈ [0, π]` is a real angle), and for the
elastic final state and the cross sections `M > 0`, `E > 0`, and `0 < s` as in NP-21.13/NP-21.14.
The scattering plane is fixed to `xz`; by rotational invariance about the beam this loses nothing
for the invariants used.

**Results.** The lab four-momenta satisfy every invariant the trace results assume
(`k² = k′² = 0`, `p² = M²`, `k·p = ME`, `k′·p = Mx`), and `k·k′ = 2Exs`; the recoil
`p′ = k + p − k′` is on shell exactly at `x = E′ = E/(1 + 2Es/M)`, which is also exactly the zero of
the energy defect used for the phase-space delta. Hence the Dirac-trace numerator evaluated at
these four-momenta, the transfer `Q² = 2k·k′` from the same four-momenta, the flux `4ME` and
the two-body phase space compose: the limit of the box-regularised cross section is the
recoil-corrected Mott cross section (spin 0) and the Rosenbluth cross section (spin ½).

**Proof sketch.** Coordinates give the invariants (`sin²θ + cos²θ = 1` through `√·² = ·`); the
recoil mass shell reduces to the shell relation `M(E − x) = 2Exs`, solved by NP-21.1; the energy
defect zero is the same relation after squaring `E_{p′} = E + M − x`. The composite theorems
rewrite the trace numerator by NP-21.8/NP-21.9 and the transfer by the invariants, and then are
NP-21.13/NP-21.14.

**Not covered.** The spinor completeness relation `Σ u ū = k̸` identifying the spin sum with the
trace, and deriving the conserved spin-½ target tensor from `F₁, F₂` (its contraction stays a supplied
input, so the entry's fidelity remains `key-step-assumed`); spherical coordinates and the `δ³`
recoil integration (the setting of NP-21.11); two-photon exchange and Coulomb distortion.

Catalogue id: NP-21 (NP-21.15 and NP-21.16, the two composite theorems; the three kinematic links
are unnumbered helpers). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Filter Topology
open scoped Lorentz.Vector

/-- Lorentz vector with time component `t` and spatial components `(a, b, c)`. -/
noncomputable def labFourVector (t a b c : ℝ) : Lorentz.Vector :=
  ⟨Sum.elim (fun _ => t) ![a, b, c]⟩

/-- Incoming massless lepton of lab energy `E` along the `z` axis. -/
noncomputable def labBeamMomentum (E : ℝ) : Lorentz.Vector :=
  labFourVector E 0 0 E

/-- Outgoing massless lepton of lab energy `x` at `sin²(θ/2) = s`, in the `xz` plane:
`(x, x sin θ, 0, x cos θ)` with `sin θ = 2√(s(1 − s))`, `cos θ = 1 − 2s`. -/
noncomputable def labScatteredMomentum (s x : ℝ) : Lorentz.Vector :=
  labFourVector x (x * (2 * Real.sqrt (s * (1 - s)))) 0 (x * (1 - 2 * s))

/-- Target of mass `M` at rest. -/
noncomputable def labTargetMomentum (M : ℝ) : Lorentz.Vector :=
  labFourVector M 0 0 0

/-- **Lab invariants (unnumbered helper).** The lab four-momenta are on shell, give the lab
energies through `k·p = ME`, `k′·p = Mx`, and have `k·k′ = 2Exs`. -/
theorem lab_four_momenta_invariants (M E s x : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ⟪labBeamMomentum E, labBeamMomentum E⟫ₘ = 0 ∧
      ⟪labScatteredMomentum s x, labScatteredMomentum s x⟫ₘ = 0 ∧
      ⟪labTargetMomentum M, labTargetMomentum M⟫ₘ = M ^ 2 ∧
      ⟪labBeamMomentum E, labTargetMomentum M⟫ₘ = M * E ∧
      ⟪labScatteredMomentum s x, labTargetMomentum M⟫ₘ = M * x ∧
      ⟪labBeamMomentum E, labScatteredMomentum s x⟫ₘ = 2 * E * x * s := by
  sorry

/-- **Elastic final state from four-momentum conservation (unnumbered helper).** The recoil
`p′ = k + p − k′` is on the mass shell `p′² = M²` exactly when the outgoing lepton energy is
`E′ = E/(1 + 2Es/M)`. -/
theorem lab_recoil_on_shell_iff (M E s x : ℝ) (hM : 0 < M) (hE : 0 < E) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    ⟪labBeamMomentum E + labTargetMomentum M - labScatteredMomentum s x,
        labBeamMomentum E + labTargetMomentum M - labScatteredMomentum s x⟫ₘ = M ^ 2 ↔
      x = E / (1 + 2 * E * s / M) := by
  sorry

/-- **Phase-space root is the elastic final state (unnumbered helper).** The energy defect
`x + E_{p′}(x) − E − M` of NP-21.11 vanishes exactly at `x = E′ = E/(1 + 2Es/M)`, the outgoing
energy for which the recoil four-momentum is on shell (`lab_recoil_on_shell_iff`). -/
theorem lab_energy_defect_eq_zero_iff (M E s x : ℝ) (hM : 0 < M) (hE : 0 < E) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    labEnergyDefect M E s x = 0 ↔ x = E / (1 + 2 * E * s / M) := by
  sorry

/-- **Mott cross section in lab variables from four-momenta (NP-21.15).** With the lab
four-momenta at the elastic energy `E′`, the transfer `Q² = 2k·k′` and the spin-zero numerator
from the Dirac trace with `J = p + p′`, the flux `4ME` and the box-regularised two-body phase
space, the cross section per solid angle tends to the recoil-corrected Mott value times `|F|²`. -/
theorem mott_spin_zero_cross_section_of_lab_kinematics (α M E s formSq : ℝ) (hM : 0 < M)
    (hE : 0 < E) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let E' := E / (1 + 2 * E * s / M)
    let k := labBeamMomentum E
    let k' := labScatteredMomentum s E'
    let p := labTargetMomentum M
    Tendsto (fun ε => (4 * Real.pi * α) ^ 2 / (2 * ⟪k, k'⟫ₘ) ^ 2 *
        (formSq * (elasticLeptonTrace k k' (p + (k + p - k')) (p + (k + p - k'))).re) /
          (4 * M * E) * labPhaseSpaceBox M E s ε) (𝓝[>] 0)
      (𝓝 (α ^ 2 / (4 * E ^ 2 * s ^ 2) * (E' / E) * (1 - s) * formSq)) := by
  sorry

/-- **Rosenbluth cross section in lab variables from four-momenta (NP-21.16).** With the
lab four-momenta at the elastic energy `E′`, the lepton tensor from the Dirac trace contracted
with `A J⊗J + G_M²(q⊗q − Q²g)`, a representative modulo longitudinal terms, `Q² = 2k·k′`,
`τ = Q²/(4M²)`, `A = (G_E² + τG_M²)/(1 + τ)`, the flux `4ME` and the box-regularised two-body
phase space, the cross section per solid angle tends to the Sachs form `K((1 − s)A + 2τsG_M²)`,
also at backward scattering. -/
theorem rosenbluth_spin_half_cross_section_of_lab_kinematics (α M E s GE GM : ℝ) (hM : 0 < M)
    (hE : 0 < E) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let E' := E / (1 + 2 * E * s / M)
    let k := labBeamMomentum E
    let k' := labScatteredMomentum s E'
    let p := labTargetMomentum M
    let τ := ⟪k, k'⟫ₘ / (2 * M ^ 2)
    let A : ℝ := (GE ^ 2 + τ * GM ^ 2) / (1 + τ)
    let K : ℝ := α ^ 2 / (4 * E ^ 2 * s ^ 2) * (E' / E)
    Tendsto (fun ε => (4 * Real.pi * α) ^ 2 / (2 * ⟪k, k'⟫ₘ) ^ 2 *
        ((A : ℂ) * elasticLeptonTrace k k' (p + (k + p - k')) (p + (k + p - k')) +
          (GM : ℂ) ^ 2 * (elasticLeptonTrace k k' (k - k') (k - k') -
            ((2 * ⟪k, k'⟫ₘ : ℝ) : ℂ) * elasticLeptonMetricTrace k k')).re /
          (4 * M * E) * labPhaseSpaceBox M E s ε) (𝓝[>] 0)
      (𝓝 (K * ((1 - s) * A + 2 * τ * s * GM ^ 2))) := by
  sorry

end Coelestis.NuclearPhysics
