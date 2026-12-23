import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# MR-38 · Electron drift–diffusion current as a quasi-Fermi-level gradient

**Theory.** In one dimension the electron current density of the drift–diffusion model is
`J_n = q μ_n n E + q D_n n'`, with elementary charge `q > 0` (electron charge `−q`), mobility
`μ_n`, diffusion coefficient `D_n` and electric field `E`. With the Einstein relation
`D_n = μ_n kT / q` and nondegenerate (Boltzmann) electrons with a position-dependent
quasi-Fermi level, `n = N_c exp((E_F − E_c)/kT)`, and the conduction-band edge following the
electrostatic potential, `dE_c/dx = q E`, the two terms combine into
`J_n = μ_n n dE_F/dx`.
Consequently, on an interval where the density is positive, the current vanishes everywhere iff
the (quasi-)Fermi level is flat there: the equilibrium condition of a nonuniform semiconductor.

**Setting.** Real functions of the position `x`: band edge `E_c`, quasi-Fermi level `E_F`, field
`E`; constants `q ≠ 0`, `μ`, `D`, `kT > 0`, `N_c`. Explicit hypotheses: the Einstein relation
`hEinstein`, the band-edge slope `hBand : E_c' = qE` and differentiability of `E_F`. For the
equivalence also `N_c > 0` (so `n > 0`) and `μ ≠ 0`; the interval is open, `(a, b)`.

**Version.** Nondegenerate statistics, constant mobility and effective density of states,
electrons only; the hole current `J_p = q μ_p p E − q D_p p'` is the mirror case.

**Proof sketch.** `n' = n (E_F' − qE)/kT` by the chain rule; substituting `D = μkT/q` the drift
term cancels. On `(a, b)`, `μ n ≠ 0` turns `J = 0` into `E_F' = 0`, and a function with zero
derivative on a preconnected open set is constant (`IsOpen.exists_is_const_of_deriv_eq_zero`).

**Not covered.** Degenerate (Fermi–Dirac) statistics and the generalized Einstein relation,
field-dependent mobility, the derivation of the drift–diffusion equations from the Boltzmann
transport equation, Poisson's equation and continuity equations, and the p-n junction
(MR-14), which assumes flat quasi-Fermi levels across the depletion region.

Catalogue id: proposed new entry or proposition (see report); related MR-12, MR-14, DD-01.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Set

/-- Nondegenerate electron density `n(x) = N_c exp((E_F(x) − E_c(x))/kT)`. -/
noncomputable def quasiFermiElectronDensity (Nc kT : ℝ) (Ec EF : ℝ → ℝ) (x : ℝ) : ℝ :=
  Nc * Real.exp ((EF x - Ec x) / kT)

/-- Drift–diffusion electron current density `J_n = q μ n E + q D n'`. -/
noncomputable def driftDiffusionElectronCurrent (q μ D : ℝ) (n E : ℝ → ℝ) (x : ℝ) : ℝ :=
  q * μ * n x * E x + q * D * deriv n x

private theorem hasDerivAt_density {Nc kT q : ℝ} {Ec EF E : ℝ → ℝ} {x EF' : ℝ}
    (hBand : HasDerivAt Ec (q * E x) x) (hFermi : HasDerivAt EF EF' x) :
    HasDerivAt (quasiFermiElectronDensity Nc kT Ec EF)
      (quasiFermiElectronDensity Nc kT Ec EF x * ((EF' - q * E x) / kT)) x := by
  have h := (((hFermi.sub hBand).div_const kT).exp).const_mul Nc
  unfold quasiFermiElectronDensity
  convert h using 1
  simp only [Pi.sub_apply]
  ring

/-- **Drift plus diffusion is the quasi-Fermi gradient.** Under the Einstein relation
`D = μkT/q` and `E_c' = qE`, the electron current is `J_n = μ n E_F'`. -/
theorem driftDiffusion_eq_quasiFermi_gradient {q μ D kT Nc : ℝ} {Ec EF E : ℝ → ℝ} {x EF' : ℝ}
    (hq : q ≠ 0) (hkT : 0 < kT) (hEinstein : D = μ * kT / q)
    (hBand : HasDerivAt Ec (q * E x) x) (hFermi : HasDerivAt EF EF' x) :
    driftDiffusionElectronCurrent q μ D (quasiFermiElectronDensity Nc kT Ec EF) E x =
      μ * quasiFermiElectronDensity Nc kT Ec EF x * EF' := by
  unfold driftDiffusionElectronCurrent
  rw [(hasDerivAt_density (Nc := Nc) (kT := kT) hBand hFermi).deriv, hEinstein]
  have hkT' : kT ≠ 0 := hkT.ne'
  field_simp
  ring

/-- **Zero current iff flat Fermi level.** On an open interval, with `n > 0` and `μ ≠ 0`, the
drift–diffusion electron current vanishes at every point iff the quasi-Fermi level is constant
there. -/
theorem driftDiffusion_current_zero_iff_flat {q μ D kT Nc a b : ℝ} {Ec EF E : ℝ → ℝ}
    (hq : q ≠ 0) (hkT : 0 < kT) (hNc : 0 < Nc) (hμ : μ ≠ 0) (hEinstein : D = μ * kT / q)
    (hBand : ∀ x, HasDerivAt Ec (q * E x) x) (hFermi : ∀ x, DifferentiableAt ℝ EF x) :
    (∀ x ∈ Ioo a b,
        driftDiffusionElectronCurrent q μ D (quasiFermiElectronDensity Nc kT Ec EF) E x = 0) ↔
      ∃ C, ∀ x ∈ Ioo a b, EF x = C := by
  have hJ : ∀ x, driftDiffusionElectronCurrent q μ D (quasiFermiElectronDensity Nc kT Ec EF) E x =
      μ * quasiFermiElectronDensity Nc kT Ec EF x * deriv EF x := fun x =>
    driftDiffusion_eq_quasiFermi_gradient hq hkT hEinstein (hBand x) (hFermi x).hasDerivAt
  have hn : ∀ x, 0 < quasiFermiElectronDensity Nc kT Ec EF x := fun x => by
    unfold quasiFermiElectronDensity; positivity
  constructor
  · intro hZero
    refine isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x _ => (hFermi x).differentiableWithinAt) ?_
    intro x hx
    have h := hZero x hx
    rw [hJ x] at h
    have hμn : μ * quasiFermiElectronDensity Nc kT Ec EF x ≠ 0 := mul_ne_zero hμ (hn x).ne'
    simpa using (mul_eq_zero.mp h).resolve_left hμn
  · rintro ⟨C, hC⟩ x hx
    rw [hJ x]
    have hloc : EF =ᶠ[nhds x] fun _ => C := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hC y hy
    rw [hloc.deriv_eq, deriv_const, mul_zero]

end Coelestis.MaterialsResponse
