import Coelestis.AMOPhysics.SisyphusScatteringRecoil
import Coelestis.AMOPhysics.SisyphusForceDiffusion
import Coelestis.AMOPhysics.SisyphusPopulationLag

/-!
# AM-23 · Sisyphus threshold with recoil, diffusion from Green–Kubo and friction from the mean force

**What changes.** `SisyphusScatteringRecoil.sisyphus_recoil_threshold_from_rate_model` derives the
scattering rate, but it still divides the AM-39 supplied coefficients: the retained dipole diffusion
`sisyphusDiffusion` (a phase-averaged formula) and the friction `sisyphusFriction`. Here the dipole
diffusion is the Green–Kubo integral of the stationary force autocorrelation of the AM-43
two-population process (`SisyphusForceDiffusion.sisyphus_diffusion_from_rate_model`, AM-39 draft),
and the friction is the negative zero-velocity slope of the phase-averaged mean force of the
population-lag model (`SisyphusPopulationLag.am39_friction_eq_neg_slope`, AM-48.4). Neither
supplied coefficient appears in the statement.

**Result.** `sisyphus_recoil_threshold_green_kubo`: with `D` the four-phase average of the
integrated force autocorrelation plus `R̄ ⟨(ℏk u)²⟩/2` (isotropic emission recoil at the derived
four-phase scattering rate `R̄`) and `A = −∂_v F̄(0)`,
`D/A = ℏ (d s/4 + 5Γ² s/(108 d))`, and `D/A < ℏΓ/2 ↔ d s + 5Γ² s/(27 d) < 2Γ`.
Both diffusion terms are one half of the second Kramers–Moyal moment, so `k_B T = D/A`.

**Assumptions.** Red detuning `δ = −d`; `κ = s`; lin ⊥ lin σ± intensities `(1 ± cos θ)/2`;
low saturation and adiabatic following as in AM-43 (`hCoh`, `hExc`, at the stationary
populations); the conditional populations `pU`, `pD` solve the AM-43 two-state rate equation from
`+` and from `−`; jump picture at fixed position (atom at rest during a correlation time);
isotropic emission projected on the axis; four-phase average as in AM-39.

**Not covered.** Absorption-recoil fluctuations, the true dipole emission pattern, the
time-dependent elimination error, coupling to atomic motion beyond the local stationary
populations, and Fokker–Planck validity.

Catalogue id: AM-23. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Matrix Complex Real MeasureTheory Set

/-- **Recoil threshold with no supplied coefficient.** Dipole diffusion from the Green–Kubo integral
of the AM-43 two-state force autocorrelation, recoil from the derived scattering rate at photon
momentum `ℏk`, friction from the mean-force slope. The equilibrium energy is
`ℏ (d s/4 + 5Γ² s/(108 d))`, below `ℏΓ/2` exactly when `d s + 5Γ² s/(27 d) < 2Γ`. -/
theorem sisyphus_recoil_threshold_green_kubo (ℏ k d Γ Ω s : ℝ)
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
      (sisyphusCoupling (a θ) (b θ) * (ρeg θ)ᴴ - ρeg θ * (sisyphusCoupling (a θ) (b θ))ᴴ))
    (pU pD : ℝ → ℝ → ℝ)
    (hU : ∀ θ t, HasDerivAt (pU θ) (sisyphusRateUp Γ (-d) Ω (a θ) * (1 - pU θ t) -
      sisyphusRateDown Γ (-d) Ω (b θ) * pU θ t) t)
    (hD : ∀ θ t, HasDerivAt (pD θ) (sisyphusRateUp Γ (-d) Ω (a θ) * (1 - pD θ t) -
      sisyphusRateDown Γ (-d) Ω (b θ) * pD θ t) t)
    (hU0 : ∀ θ, pU θ 0 = 1) (hD0 : ∀ θ, pD θ 0 = 0) :
    let R := (∑ j : Fin 4, Γ * (trace (ρee (((j : ℕ) : ℝ) * π / 4))).re) / 4
    let Ddip := (∑ j : Fin 4, ∫ t in Ioi 0, sisyphusForceCorrelation
        (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftUp Γ (-d) Ω (a φ) (b φ))
          (((j : ℕ) : ℝ) * π / 4))
        (-(2 * k) * deriv (fun φ => ℏ * sisyphusShiftDown Γ (-d) Ω (a φ) (b φ))
          (((j : ℕ) : ℝ) * π / 4))
        (sisyphusRateUp Γ (-d) Ω (a (((j : ℕ) : ℝ) * π / 4)) /
          (sisyphusRateUp Γ (-d) Ω (a (((j : ℕ) : ℝ) * π / 4)) +
            sisyphusRateDown Γ (-d) Ω (b (((j : ℕ) : ℝ) * π / 4))))
        (pU (((j : ℕ) : ℝ) * π / 4)) (pD (((j : ℕ) : ℝ) * π / 4)) t) / 4
    let D := Ddip + R * isotropicAxialRecoilMoment (ℏ * k) 2 / 2
    let A := -deriv (am39MeanForce ℏ k d Γ s) 0
    D / A = ℏ * (d * s / 4 + 5 * Γ ^ 2 * s / (108 * d)) ∧
      (D / A < ℏ * Γ / 2 ↔ d * s + 5 * Γ ^ 2 * s / (27 * d) < 2 * Γ) := by
  intro R Ddip D A
  have hDdip : Ddip = sisyphusDiffusion ℏ k d Γ s :=
    sisyphus_diffusion_from_rate_model ℏ k d Γ Ω s hΓ hs hκ a b ha hb pU pD hU hD hU0 hD0
  have hA : A = sisyphusFriction ℏ k d Γ s := by
    show -deriv (am39MeanForce ℏ k d Γ s) 0 = _
    rw [am39_friction_eq_neg_slope ℏ k d Γ s hΓ hs, (sisyphus_friction_diffusion ℏ k d Γ s hΓ hs).1]
  have hMain := sisyphus_recoil_threshold_from_rate_model ℏ k d Γ Ω s hℏ hk hd hΓ hs hκ a b ha hb
    ρeg ρee hCoh hExc
  simp only at hMain
  obtain ⟨-, h1, h2⟩ := hMain
  have hDe : D = sisyphusDiffusion ℏ k d Γ s + R * isotropicAxialRecoilMoment (ℏ * k) 2 / 2 := by
    show Ddip + R * isotropicAxialRecoilMoment (ℏ * k) 2 / 2 = _
    rw [hDdip]
  rw [hDe, hA]
  exact ⟨h1, h2⟩

end Coelestis.AMOPhysics
