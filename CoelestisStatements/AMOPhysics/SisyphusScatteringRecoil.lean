import CoelestisStatements.AMOPhysics.SisyphusMultilevelReduction
import CoelestisStatements.AMOPhysics.SisyphusCoolingBalance
import CoelestisStatements.AMOPhysics.SisyphusIsotropicRecoil
import CoelestisStatements.AMOPhysics.SisyphusRecoilThreshold

/-!
# AM-23 · Scattering rate of the reduced lin ⊥ lin model and the recoil threshold without an input rate

**What changes.** `SisyphusRecoilThreshold.sisyphus_recoil_modified_threshold` takes the photon
scattering rate `R` and the recoil momentum `p` as free inputs. Here `R` is derived from the AM-43
low-saturation elimination (`SisyphusMultilevelReduction`): it is `Γ Tr ρ_ee` for the eliminated
excited density matrix `ρ_ee = κ V ρ Vᴴ`, at the stationary populations of the derived two-population
rate equation. The recoil momentum is the photon momentum `p = ℏk`.

**Results.**
* `sisyphus_scattering_rate`: for diagonal ground populations `p₊, p₋` and the lowest-order steady
  coherences and excited populations (hypotheses `hCoh`, `hExc` of AM-43), the scattering rate is
  `Γ Tr ρ_ee = Γ κ ((|a|² + |b|²/3) p₊ + (|a|²/3 + |b|²) p₋)`. It is real.
* `sisyphus_linperp_scattering_rate`: with lin ⊥ lin intensities `(1 ± cos θ)/2`, `κ = s` and the
  stationary populations `γ±/(γ₊ + γ₋)` of the AM-43 rate equation, `Γ Tr ρ_ee = Γ s (2 + cos²θ)/3`.
* `sisyphus_recoil_threshold_from_rate_model`: averaged over the four AM-39 phases `θ_j = jπ/4`,
  the scattering rate is `R̄ = 5Γs/6`. With the axial recoil coefficient of isotropic emission,
  `D = sisyphusDiffusion + R̄ · ⟨(ℏk u)²⟩/2`, and the AM-39 friction `A`,
  `D/A = ℏ (d s/4 + 5Γ² s/(108 d))`, and `D/A < ℏΓ/2 ↔ d s + 5Γ² s/(27 d) < 2Γ`.

**Assumptions.** Red detuning `δ = −d`, low saturation and adiabatic following exactly as in AM-43
(`hCoh`, `hExc`); ground populations at the stationary values for the atom at rest (low-velocity
limit); isotropic emission pattern projected on the axis (the dipole pattern of the σ/π lines is
not used); the recoil diffusion is evaluated with the stationary local rate and averaged over the
same four phases as AM-39.

**Not covered.** Absorption-recoil fluctuations, the true dipole emission pattern, the time-dependent
elimination error, coupling of the internal state to atomic motion beyond the local stationary
populations, and Fokker–Planck validity.

Catalogue id: AM-23. Statement (proofs by `sorry`).
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Matrix Complex Real

/-- **Scattering rate of the eliminated excited manifold.** For diagonal ground populations and
the lowest-order steady coherences and excited populations of AM-43, the photon scattering rate
`Γ Tr ρ_ee` is `Γ κ ((|a|² + |b|²/3) p₊ + (|a|²/3 + |b|²) p₋)`. -/
theorem sisyphus_scattering_rate (Γ δ Ω : ℝ) (hΓ : 0 < Γ) (a b : ℂ) (pUp pDn : ℝ)
    (ρeg : Matrix (Fin 4) (Fin 2) ℂ) (ρee : Matrix (Fin 4) (Fin 4) ℂ)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg =
      (Ω / 2 : ℂ) • (sisyphusCoupling a b * diagonal ![(pUp : ℂ), (pDn : ℂ)]))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) •
      (sisyphusCoupling a b * ρegᴴ - ρeg * (sisyphusCoupling a b)ᴴ)) :
    (Γ : ℂ) * trace ρee = ((Γ * sisyphusKappa Γ δ Ω *
      ((normSq a + normSq b / 3) * pUp + (normSq a / 3 + normSq b) * pDn) : ℝ) : ℂ) := by
  sorry

/-- **lin ⊥ lin scattering rate at the stationary populations.** With σ± intensities
`(1 ± cos θ)/2`, saturation `κ = s > 0` and the stationary populations `γ±/(γ₊ + γ₋)` of the AM-43
rate equation, the scattering rate is `Γ s (2 + cos² θ)/3`. -/
theorem sisyphus_linperp_scattering_rate (Γ δ Ω s θ : ℝ) (hΓ : 0 < Γ) (hs : 0 < s)
    (hκ : sisyphusKappa Γ δ Ω = s) (a b : ℂ)
    (ha : normSq a = (1 + Real.cos θ) / 2) (hb : normSq b = (1 - Real.cos θ) / 2)
    (ρeg : Matrix (Fin 4) (Fin 2) ℂ) (ρee : Matrix (Fin 4) (Fin 4) ℂ)
    (hCoh : ((δ : ℂ) + I * (Γ / 2 : ℂ)) • ρeg =
      (Ω / 2 : ℂ) • (sisyphusCoupling a b * diagonal
        ![((sisyphusRateUp Γ δ Ω a / (sisyphusRateUp Γ δ Ω a + sisyphusRateDown Γ δ Ω b) : ℝ) : ℂ),
          ((sisyphusRateDown Γ δ Ω b / (sisyphusRateUp Γ δ Ω a + sisyphusRateDown Γ δ Ω b) : ℝ) :
            ℂ)]))
    (hExc : (Γ : ℂ) • ρee = -(I * (Ω / 2 : ℂ)) •
      (sisyphusCoupling a b * ρegᴴ - ρeg * (sisyphusCoupling a b)ᴴ)) :
    Γ * (trace ρee).re = Γ * s * (2 + Real.cos θ ^ 2) / 3 := by
  sorry

/-- **Recoil threshold with the scattering rate derived.** Average the derived lin ⊥ lin scattering
rate over the four AM-39 phases `θ_j = jπ/4`; this gives `R̄ = 5Γs/6`. Add the axial recoil of
isotropic emission at photon momentum `ℏk` to the AM-39 dipole diffusion and divide by the AM-39
friction. The equilibrium energy is `ℏ (d s/4 + 5Γ² s/(108 d))`, and it lies below `ℏΓ/2` exactly
when `d s + 5Γ² s/(27 d) < 2Γ`. -/
theorem sisyphus_recoil_threshold_from_rate_model (ℏ k d Γ Ω s : ℝ)
    (hℏ : 0 < ℏ) (hk : 0 < k) (hd : 0 < d) (hΓ : 0 < Γ) (hs : 0 < s)
    (hκ : sisyphusKappa Γ (-d) Ω = s) (a b : ℝ → ℂ)
    (ha : ∀ θ, normSq (a θ) = (1 + Real.cos θ) / 2)
    (hb : ∀ θ, normSq (b θ) = (1 - Real.cos θ) / 2)
    (ρeg : ℝ → Matrix (Fin 4) (Fin 2) ℂ) (ρee : ℝ → Matrix (Fin 4) (Fin 4) ℂ)
    (hCoh : ∀ θ, (((-d : ℝ) : ℂ) + I * (Γ / 2 : ℂ)) • ρeg θ =
      (Ω / 2 : ℂ) • (sisyphusCoupling (a θ) (b θ) * diagonal
        ![((sisyphusRateUp Γ (-d) Ω (a θ) /
            (sisyphusRateUp Γ (-d) Ω (a θ) + sisyphusRateDown Γ (-d) Ω (b θ)) : ℝ) : ℂ),
          ((sisyphusRateDown Γ (-d) Ω (b θ) /
            (sisyphusRateUp Γ (-d) Ω (a θ) + sisyphusRateDown Γ (-d) Ω (b θ)) : ℝ) : ℂ)]))
    (hExc : ∀ θ, (Γ : ℂ) • ρee θ = -(I * (Ω / 2 : ℂ)) •
      (sisyphusCoupling (a θ) (b θ) * (ρeg θ)ᴴ - ρeg θ * (sisyphusCoupling (a θ) (b θ))ᴴ)) :
    let R := (∑ j : Fin 4, Γ * (trace (ρee (((j : ℕ) : ℝ) * π / 4))).re) / 4
    let D := sisyphusDiffusion ℏ k d Γ s + R * isotropicAxialRecoilMoment (ℏ * k) 2 / 2
    let A := sisyphusFriction ℏ k d Γ s
    R = 5 / 6 * Γ * s ∧ D / A = ℏ * (d * s / 4 + 5 * Γ ^ 2 * s / (108 * d)) ∧
      (D / A < ℏ * Γ / 2 ↔ d * s + 5 * Γ ^ 2 * s / (27 * d) < 2 * Γ) := by
  sorry

end Coelestis.AMOPhysics
