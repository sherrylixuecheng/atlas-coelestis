import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tree-level leptonic pion width ratio (PP-36, supporting PP-16)

In the pion rest frame with a massless neutrino, the shared momentum magnitude
(p) is also the neutrino energy. The charged-lepton energy (E) satisfies
(E+p=m_π) and (E²=p²+m_ℓ²). Eliminating (E) fixes (p).

The reduced tree-level width is assumed to be (C m_ℓ² p²), with the same
positive coefficient (C) for both channels under lepton universality. The
two powers of (p) come from two-body phase space and the spin-summed
kinematic factor. Substituting the rest-frame momenta and cancelling the common
coefficient gives the ratio. Deriving the spin sum and the helicity factor
from the weak matrix element, integrating the phase-space measure, and
including radiative or structure-dependent corrections are outside this result.
-/

namespace Coelestis.ParticlePhysics

private theorem momentum_eq_mass_gap
    (mPi mass momentum energy : ℝ) (hPi : 0 < mPi)
    (hEnergy : energy + momentum = mPi)
    (hShell : energy ^ 2 = momentum ^ 2 + mass ^ 2) :
    momentum = (mPi ^ 2 - mass ^ 2) / (2 * mPi) := by
  apply (eq_div_iff (by positivity)).2
  have hEnergy' : energy = mPi - momentum := by linarith
  rw [hEnergy'] at hShell
  nlinarith

/-- Under the reduced tree-level width law, the electron-to-muon ratio is the
squared lepton mass ratio multiplied by the squared ratio of mass gaps. -/
theorem pion_leptonic_width_ratio
    (mPi mE mMu pE pMu energyE energyMu common widthE widthMu : ℝ)
    (hMuPos : 0 < mMu) (hMuOpen : mMu < mPi) (hCommon : 0 < common)
    (hEnergyE : energyE + pE = mPi) (hShellE : energyE ^ 2 = pE ^ 2 + mE ^ 2)
    (hEnergyMu : energyMu + pMu = mPi) (hShellMu : energyMu ^ 2 = pMu ^ 2 + mMu ^ 2)
    (hWidthE : widthE = common * mE ^ 2 * pE ^ 2)
    (hWidthMu : widthMu = common * mMu ^ 2 * pMu ^ 2) :
    0 < widthMu ∧
      widthE / widthMu =
        (mE / mMu) ^ 2 * ((mPi ^ 2 - mE ^ 2) / (mPi ^ 2 - mMu ^ 2)) ^ 2 := by
  have hPi : 0 < mPi := hMuPos.trans hMuOpen
  have hGapMu : 0 < mPi ^ 2 - mMu ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hMuOpen) (add_pos hPi hMuPos)]
  have hpE := momentum_eq_mass_gap mPi mE pE energyE hPi hEnergyE hShellE
  have hpMu := momentum_eq_mass_gap mPi mMu pMu energyMu hPi hEnergyMu hShellMu
  have hpMuPos : 0 < pMu := by
    rw [hpMu]
    positivity
  constructor
  · rw [hWidthMu]
    positivity
  · rw [hWidthE, hWidthMu, hpE, hpMu]
    field_simp [ne_of_gt hPi, ne_of_gt hMuPos, ne_of_gt hGapMu, ne_of_gt hCommon]

end Coelestis.ParticlePhysics
