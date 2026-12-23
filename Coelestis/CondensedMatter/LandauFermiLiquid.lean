import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# CD-97 · Landau Fermi-liquid relations in three dimensions: `m*/m`, compressibility, spin susceptibility

**Theory.** In Landau's theory of a normal, isotropic, spin-1/2 Fermi liquid in three
dimensions, the energy of the quasiparticle `(p, σ)` changes with the quasiparticle
distribution as `δε_{pσ} = Σ_{p'σ'} f_{pσ,p'σ'} δn_{p'σ'}`. On the Fermi surface the Landau
function depends only on the angle `θ` between `p` and `p'` and on the relative spin,
`f_{σσ'}(θ) = fˢ(θ) + σσ' fᵃ(θ)`. Three classical consequences are formalized here:

* the effective-mass relation `m*/m = 1 + F₁ˢ/3`, from Galilean invariance;
* the compressibility `κ/κ₀ = (m*/m)/(1 + F₀ˢ) = (1 + F₁ˢ/3)/(1 + F₀ˢ)`;
* the spin susceptibility `χ/χ₀ = (m*/m)/(1 + F₀ᵃ) = (1 + F₁ˢ/3)/(1 + F₀ᵃ)`,

where `κ₀` and `χ₀` (Pauli) belong to the free Fermi gas of bare mass `m` with the same Fermi
momentum `p_F`.

**Normalization (Baym–Pethick).** `N(0) = m* p_F/(π² ħ³)` is the quasiparticle density of
states at the Fermi surface per unit volume, summed over both spin directions (`fermiDOS`).
The dimensionless Landau functions are `Fˢ = N(0) fˢ` and `Fᵃ = N(0) fᵃ`, given as functions of
`x = cos θ ∈ [-1, 1]`. The average over the Fermi sphere of a function of `cos θ` is
`⟨g⟩ = (1/2) ∫_{-1}^{1} g(x) dx` (`fermiSurfaceAverage`; the azimuthal integral has been done).
The Legendre coefficients `F_l = (2l+1)/2 ∫_{-1}^{1} F(x) P_l(x) dx` for `l = 0, 1` are then
`F₀ = ⟨F⟩` (`landauF0`) and `F₁ = 3 ⟨F(x) x⟩` (`landauF1`). Interval integrals are Lean's
`intervalIntegral`; every hypothesis is stated in terms of these same integrals, so no
integrability assumption is needed for the algebra.

**Assumptions (each an explicit hypothesis).**
* `hGalilean`: Landau's consequence of Galilean invariance (momentum density = bare mass times
  particle current), `p/m = ∇_p ε_p − Σ_{p'σ'} f_{σσ'}(p,p') ∇_{p'} n⁰_{p'}`, evaluated at
  `|p| = p_F` with `∇_{p'} n⁰ = −δ(ε_{p'} − μ) v_F p̂'`, `v_F = p_F/m*`, and projected on `p̂`:
  `p_F/m = p_F/m* + (p_F/m*) ⟨Fˢ(x) x⟩`. The derivation of this relation (and of the
  projection of the backflow vector onto `p̂`) is assumed, not formalized.
* `hOccUp`, `hOccDown`: linearized occupation on the Fermi surface for a uniform shift `dμ` of the
  chemical potential and a uniform Zeeman field `H` (quasiparticle moment `μB`, spin-up moment
  along `H`): the spin-resolved density changes are
  `dn_σ = (N(0)/2)(dμ + σ μB H − dε_σ)`, with the per-spin density of states `N(0)/2`.
* `hLandauUp`, `hLandauDown`: Landau's energy functional for an isotropic response, in which only
  the `l = 0` averages enter: `N(0) dε_σ = F₀ˢ (dn_↑ + dn_↓) + σ F₀ᵃ (dn_↑ − dn_↓)`.
* `hDOS`: `N(0) = m* p_F/(π² ħ³)`; the free-gas reference has the same `p_F` (Luttinger) and
  density of states `m p_F/(π² ħ³)`.
* `hStableS`, `hStableA`: `1 + F₀ˢ > 0` and `1 + F₀ᵃ > 0` (Pomeranchuk stability, `l = 0`).
* Positivity of `m`, `m*`, `p_F`, `ħ`, the density `n`, and nonzero probes `dμ`, `H`, `μB`.

The compressibility is `κ = n⁻² ∂n/∂μ` (`compressibility`), with `∂n/∂μ` the linear-response
coefficient `(dn_↑ + dn_↓)/dμ`; the spin susceptibility is `χ = M/H` with magnetization
`M = μB (dn_↑ − dn_↓)` and Pauli value `χ₀ = μB² m p_F/(π² ħ³)`.

**Version.** Three dimensions, spin-symmetric (paramagnetic, unpolarized) neutral Fermi liquid at
zero temperature, linear response, Baym–Pethick normalization; Galilean invariance enters as the
explicit hypothesis `hGalilean`. The two-dimensional version (`m*/m = 1 + F₁ˢ`, other angular
weights) would be a separate entry. Catalogue relation: the zero-sound root bound of CD-28 uses
the same Landau parameters but is a different result.

**Results.**
* `backflow_average`: `⟨Fˢ(x) x⟩ = F₁ˢ/3` (the angular step of the effective-mass relation).
* `effectiveMass_galilean`: `m*/m = 1 + F₁ˢ/3`; `landauF1_gt_neg_three`: hence `F₁ˢ > −3`.
* `landau_density_response`, `landau_spin_response`: the self-consistent linear response obeys
  `(1 + F₀ˢ)(dn_↑ + dn_↓) = N(0) dμ` and `(1 + F₀ᵃ)(dn_↑ − dn_↓) = N(0) μB H`.
* `landau_compressibility`: `∂n/∂μ = N(0)/(1 + F₀ˢ)`;
  `landau_spin_susceptibility`: `χ = μB² N(0)/(1 + F₀ᵃ)`.
* `fermiDOS_ratio`: `N(0)/N₀(0) = m*/m`.
* `compressibility_ratio`: `κ/κ₀ = (1 + F₁ˢ/3)/(1 + F₀ˢ)`;
  `susceptibility_ratio`: `χ/χ₀ = (1 + F₁ˢ/3)/(1 + F₀ᵃ)`.

**Proof sketch.** `F₁ = 3⟨F x⟩` turns `hGalilean` into `p_F m* = p_F (1 + F₁ˢ/3) m`; cancel `p_F`.
Adding and subtracting the two occupation equations and eliminating `N(0) dε_σ` with the Landau
equations decouples the density and spin channels. Dividing by the probes and by the free-gas
values, `N(0)/N₀(0) = m*/m` and the effective-mass relation give the ratios.

**Not covered.** The derivation of `hGalilean` from Galilean invariance and the Landau functional
(momentum-current identity, integration by parts, Fermi-surface delta function, projection of the
backflow vector `⟨Fˢ p̂'⟩ = ⟨Fˢ cos θ⟩ p̂` on the sphere); the reduction of the sphere average to
`x = cos θ`; existence of quasiparticles and of the Landau functional; convergence of the
Legendre expansion and the `l ≥ 2` parameters; the Fermi-liquid specific heat; finite temperature;
charged (Coulomb) liquids; spin–orbit coupling; the two-dimensional relations; the general
Pomeranchuk criteria `1 + F_l/(2l+1) > 0` beyond the consequences above.

Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Average over the Fermi sphere of a function of `x = cos θ`: `⟨g⟩ = (1/2) ∫_{-1}^{1} g(x) dx`. -/
noncomputable def fermiSurfaceAverage (g : ℝ → ℝ) : ℝ :=
  (1 / 2) * ∫ x in (-1 : ℝ)..1, g x

/-- The `l = 0` Landau parameter `F₀ = (1/2) ∫_{-1}^{1} F(x) P₀(x) dx = ⟨F⟩`. -/
noncomputable def landauF0 (F : ℝ → ℝ) : ℝ :=
  fermiSurfaceAverage F

/-- The `l = 1` Landau parameter `F₁ = (3/2) ∫_{-1}^{1} F(x) P₁(x) dx = 3 ⟨F(x) x⟩`. -/
noncomputable def landauF1 (F : ℝ → ℝ) : ℝ :=
  3 * fermiSurfaceAverage (fun x => F x * x)

/-- Density of states at the Fermi surface per unit volume, both spins:
`N(0) = mass · p_F / (π² ħ³)`. -/
noncomputable def fermiDOS (mass pF ħ : ℝ) : ℝ :=
  mass * pF / (Real.pi ^ 2 * ħ ^ 3)

/-- Compressibility `κ = n⁻² ∂n/∂μ` from the density `n` and the response `∂n/∂μ`. -/
noncomputable def compressibility (n dndμ : ℝ) : ℝ :=
  dndμ / n ^ 2

/-- The angular step of the effective-mass relation: `⟨F(x) x⟩ = F₁/3`. -/
theorem backflow_average (F : ℝ → ℝ) :
    fermiSurfaceAverage (fun x => F x * x) = landauF1 F / 3 := by
  unfold landauF1
  ring

/-- **Effective-mass relation.** Under Landau's Galilean-invariance relation on the Fermi
surface, `p_F/m = p_F/m* + (p_F/m*) ⟨Fˢ(x) x⟩`, the effective mass obeys `m*/m = 1 + F₁ˢ/3`. -/
theorem effectiveMass_galilean (m mstar pF : ℝ) (Fs : ℝ → ℝ)
    (hm : 0 < m) (hmstar : 0 < mstar) (hpF : 0 < pF)
    (hGalilean : pF / m = pF / mstar + pF / mstar * fermiSurfaceAverage (fun x => Fs x * x)) :
    mstar / m = 1 + landauF1 Fs / 3 := by
  rw [backflow_average Fs] at hGalilean
  have h2 : pF / m = pF * (1 + landauF1 Fs / 3) / mstar := by
    rw [hGalilean]
    ring
  rw [div_eq_div_iff hm.ne' hmstar.ne'] at h2
  rw [div_eq_iff hm.ne']
  apply mul_left_cancel₀ hpF.ne'
  linear_combination h2

/-- With positive bare and effective masses, the Galilean relation forces `F₁ˢ > −3`. -/
theorem landauF1_gt_neg_three (m mstar pF : ℝ) (Fs : ℝ → ℝ)
    (hm : 0 < m) (hmstar : 0 < mstar) (hpF : 0 < pF)
    (hGalilean : pF / m = pF / mstar + pF / mstar * fermiSurfaceAverage (fun x => Fs x * x)) :
    -3 < landauF1 Fs := by
  have hMass := effectiveMass_galilean m mstar pF Fs hm hmstar hpF hGalilean
  have hPos : 0 < mstar / m := div_pos hmstar hm
  linarith

/-- **Density channel.** The self-consistent isotropic linear response to `dμ` and `H` obeys
`(1 + F₀ˢ)(dn_↑ + dn_↓) = N(0) dμ`. -/
theorem landau_density_response (N0 μB H dμ dnUp dnDown dεUp dεDown : ℝ) (Fs Fa : ℝ → ℝ)
    (hOccUp : dnUp = N0 / 2 * (dμ + μB * H - dεUp))
    (hOccDown : dnDown = N0 / 2 * (dμ - μB * H - dεDown))
    (hLandauUp : N0 * dεUp = landauF0 Fs * (dnUp + dnDown) + landauF0 Fa * (dnUp - dnDown))
    (hLandauDown : N0 * dεDown = landauF0 Fs * (dnUp + dnDown) - landauF0 Fa * (dnUp - dnDown)) :
    (1 + landauF0 Fs) * (dnUp + dnDown) = N0 * dμ := by
  linear_combination hOccUp + hOccDown - (1 / 2 : ℝ) * (hLandauUp + hLandauDown)

/-- **Spin channel.** The self-consistent isotropic linear response to `dμ` and `H` obeys
`(1 + F₀ᵃ)(dn_↑ − dn_↓) = N(0) μB H`. -/
theorem landau_spin_response (N0 μB H dμ dnUp dnDown dεUp dεDown : ℝ) (Fs Fa : ℝ → ℝ)
    (hOccUp : dnUp = N0 / 2 * (dμ + μB * H - dεUp))
    (hOccDown : dnDown = N0 / 2 * (dμ - μB * H - dεDown))
    (hLandauUp : N0 * dεUp = landauF0 Fs * (dnUp + dnDown) + landauF0 Fa * (dnUp - dnDown))
    (hLandauDown : N0 * dεDown = landauF0 Fs * (dnUp + dnDown) - landauF0 Fa * (dnUp - dnDown)) :
    (1 + landauF0 Fa) * (dnUp - dnDown) = N0 * μB * H := by
  linear_combination hOccUp - hOccDown - (1 / 2 : ℝ) * (hLandauUp - hLandauDown)

/-- **Density response.** `∂n/∂μ = (dn_↑ + dn_↓)/dμ = N(0)/(1 + F₀ˢ)`. -/
theorem landau_compressibility (N0 μB H dμ dnUp dnDown dεUp dεDown : ℝ) (Fs Fa : ℝ → ℝ)
    (hStableS : 0 < 1 + landauF0 Fs) (hdμ : dμ ≠ 0)
    (hOccUp : dnUp = N0 / 2 * (dμ + μB * H - dεUp))
    (hOccDown : dnDown = N0 / 2 * (dμ - μB * H - dεDown))
    (hLandauUp : N0 * dεUp = landauF0 Fs * (dnUp + dnDown) + landauF0 Fa * (dnUp - dnDown))
    (hLandauDown : N0 * dεDown = landauF0 Fs * (dnUp + dnDown) - landauF0 Fa * (dnUp - dnDown)) :
    (dnUp + dnDown) / dμ = N0 / (1 + landauF0 Fs) := by
  have hResp := landau_density_response N0 μB H dμ dnUp dnDown dεUp dεDown Fs Fa
    hOccUp hOccDown hLandauUp hLandauDown
  rw [div_eq_div_iff hdμ hStableS.ne']
  linear_combination hResp

/-- **Landau spin susceptibility.** `χ = μB (dn_↑ − dn_↓)/H = μB² N(0)/(1 + F₀ᵃ)`. -/
theorem landau_spin_susceptibility (N0 μB H dμ dnUp dnDown dεUp dεDown : ℝ) (Fs Fa : ℝ → ℝ)
    (hStableA : 0 < 1 + landauF0 Fa) (hH : H ≠ 0)
    (hOccUp : dnUp = N0 / 2 * (dμ + μB * H - dεUp))
    (hOccDown : dnDown = N0 / 2 * (dμ - μB * H - dεDown))
    (hLandauUp : N0 * dεUp = landauF0 Fs * (dnUp + dnDown) + landauF0 Fa * (dnUp - dnDown))
    (hLandauDown : N0 * dεDown = landauF0 Fs * (dnUp + dnDown) - landauF0 Fa * (dnUp - dnDown)) :
    μB * (dnUp - dnDown) / H = μB ^ 2 * N0 / (1 + landauF0 Fa) := by
  have hResp := landau_spin_response N0 μB H dμ dnUp dnDown dεUp dεDown Fs Fa
    hOccUp hOccDown hLandauUp hLandauDown
  rw [div_eq_div_iff hH hStableA.ne']
  linear_combination μB * hResp

/-- The interacting and free densities of states at the same `p_F` are in the ratio `m*/m`. -/
theorem fermiDOS_ratio (m mstar pF ħ : ℝ) (hpF : 0 < pF) (hħ : 0 < ħ) :
    fermiDOS mstar pF ħ / fermiDOS m pF ħ = mstar / m := by
  have hc : Real.pi ^ 2 * ħ ^ 3 ≠ 0 := by positivity
  unfold fermiDOS
  rw [div_div_div_cancel_right₀ hc, mul_div_mul_right _ _ hpF.ne']

/-- **Compressibility relation.** `κ/κ₀ = (1 + F₁ˢ/3)/(1 + F₀ˢ)`, where `κ = n⁻² ∂n/∂μ` for the
Fermi liquid and `κ₀ = n⁻² N₀(0)` for the free gas of bare mass `m` at the same `p_F`. -/
theorem compressibility_ratio (m mstar pF ħ n N0 μB H dμ dnUp dnDown dεUp dεDown : ℝ)
    (Fs Fa : ℝ → ℝ)
    (hm : 0 < m) (hmstar : 0 < mstar) (hpF : 0 < pF) (hħ : 0 < ħ) (hn : 0 < n)
    (hGalilean : pF / m = pF / mstar + pF / mstar * fermiSurfaceAverage (fun x => Fs x * x))
    (hDOS : N0 = fermiDOS mstar pF ħ)
    (hStableS : 0 < 1 + landauF0 Fs) (hdμ : dμ ≠ 0)
    (hOccUp : dnUp = N0 / 2 * (dμ + μB * H - dεUp))
    (hOccDown : dnDown = N0 / 2 * (dμ - μB * H - dεDown))
    (hLandauUp : N0 * dεUp = landauF0 Fs * (dnUp + dnDown) + landauF0 Fa * (dnUp - dnDown))
    (hLandauDown : N0 * dεDown = landauF0 Fs * (dnUp + dnDown) - landauF0 Fa * (dnUp - dnDown)) :
    compressibility n ((dnUp + dnDown) / dμ) / compressibility n (fermiDOS m pF ħ) =
      (1 + landauF1 Fs / 3) / (1 + landauF0 Fs) := by
  have hMass := effectiveMass_galilean m mstar pF Fs hm hmstar hpF hGalilean
  have hS := landau_compressibility N0 μB H dμ dnUp dnDown dεUp dεDown Fs Fa hStableS hdμ
    hOccUp hOccDown hLandauUp hLandauDown
  have hRatio := fermiDOS_ratio m mstar pF ħ hpF hħ
  unfold compressibility
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hn.ne'), hS, hDOS, ← hMass, ← hRatio]
  exact div_right_comm _ _ _

/-- **Spin-susceptibility relation.** `χ/χ₀ = (1 + F₁ˢ/3)/(1 + F₀ᵃ)`, where
`χ = μB (dn_↑ − dn_↓)/H` for the Fermi liquid and `χ₀ = μB² N₀(0)` is the Pauli susceptibility of
the free gas of bare mass `m` at the same `p_F`. -/
theorem susceptibility_ratio (m mstar pF ħ N0 μB H dμ dnUp dnDown dεUp dεDown : ℝ)
    (Fs Fa : ℝ → ℝ)
    (hm : 0 < m) (hmstar : 0 < mstar) (hpF : 0 < pF) (hħ : 0 < ħ)
    (hGalilean : pF / m = pF / mstar + pF / mstar * fermiSurfaceAverage (fun x => Fs x * x))
    (hDOS : N0 = fermiDOS mstar pF ħ)
    (hStableA : 0 < 1 + landauF0 Fa) (hμB : μB ≠ 0) (hH : H ≠ 0)
    (hOccUp : dnUp = N0 / 2 * (dμ + μB * H - dεUp))
    (hOccDown : dnDown = N0 / 2 * (dμ - μB * H - dεDown))
    (hLandauUp : N0 * dεUp = landauF0 Fs * (dnUp + dnDown) + landauF0 Fa * (dnUp - dnDown))
    (hLandauDown : N0 * dεDown = landauF0 Fs * (dnUp + dnDown) - landauF0 Fa * (dnUp - dnDown)) :
    (μB * (dnUp - dnDown) / H) / (μB ^ 2 * fermiDOS m pF ħ) =
      (1 + landauF1 Fs / 3) / (1 + landauF0 Fa) := by
  have hMass := effectiveMass_galilean m mstar pF Fs hm hmstar hpF hGalilean
  have hχ := landau_spin_susceptibility N0 μB H dμ dnUp dnDown dεUp dεDown Fs Fa hStableA hH
    hOccUp hOccDown hLandauUp hLandauDown
  have hRatio := fermiDOS_ratio m mstar pF ħ hpF hħ
  rw [hχ, hDOS, ← hMass, ← hRatio,
    div_right_comm (μB ^ 2 * fermiDOS mstar pF ħ) (1 + landauF0 Fa),
    mul_div_mul_left _ _ (pow_ne_zero 2 hμB)]

end Coelestis.CondensedMatter
