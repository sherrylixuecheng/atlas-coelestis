import Coelestis.Astrophysics.VirialStar

set_option autoImplicit false

/-!
# Kelvin–Helmholtz contraction of a virialized star (extension of AC-13)

A star with no nuclear energy source shines by contracting. If every instant of the contraction
is a Newtonian hydrostatic star of ideal monatomic gas (AC-13, `IsHydrostaticStar`), the virial
theorem `2K + Ω = 0` (AC-13.3, `IsHydrostaticStar.virial`) ties the thermal energy `K` and the
gravitational energy `Ω` together, and energy conservation `Ė = −L` fixes how the released
gravitational energy is shared.

Results:
* (a) `IsHydrostaticStar.totalEnergy_eq`: the total energy `E = K + Ω` of a hydrostatic star
  equals `Ω/2` and equals `−K`. For the uniform-density star (AC-13.4, `uniformStar`)
  `E = −(3/10) G M² / R` (`uniformStar_totalEnergy`).
* (b) `quasiStatic_luminosity`: for a time-dependent family in which every instant is a
  hydrostatic star, with `Ω(t)` differentiable at `t` with derivative `Ω'` and energy balance
  `Ė(t) = −L(t)`, one has `L(t) = −Ω'/2` and `K̇(t) = L(t)`. Half of the released gravitational
  energy `−Ω'` is radiated and half heats the gas (negative heat capacity). Differentiability of
  `K` is a conclusion, not a hypothesis.
* (c) `kelvinHelmholtzTime Ω L := −Ω / L`, the ratio of the gravitational binding energy to the
  luminosity. For a hydrostatic star it equals `2K/L` (`IsHydrostaticStar.kelvinHelmholtzTime_eq`);
  for the uniform-density star it is exactly `3 G M² / (5 R L)`
  (`kelvinHelmholtzTime_uniform`).
* (d) `uniform_contraction_time`: a homologous uniform-density star of fixed mass `M`, radiating
  at constant `L > 0` on `[t₁, t₂]`, satisfies
  `t₂ − t₁ = 3 G M² / (10 L) · (1/R(t₂) − 1/R(t₁))`, i.e. half the change of `t_KH` between the
  two radii.

**Prefactor convention.** Textbooks quote the Kelvin–Helmholtz timescale with different
prefactors (`|Ω|/L`, `K/L`, `G M²/(R L)`, `G M²/(2 R L)`, ...), usually as an order-of-magnitude
estimate `t_KH ≈ G M²/(R L)`. This file fixes the explicit definition `t_KH = −Ω / L` and proves
no approximate statement. The convention of Kippenhahn–Weigert, ch. 3, is to be checked against
the book; sources to be checked: Kippenhahn & Weigert, *Stellar Structure and Evolution*, ch. 3.

Setting and assumptions: those of AC-13 (static spherical Newtonian star of radius `R > 0` with a
regular centre and `P(R) = 0`, shell form of `Ω`, `K = (3/2)∫P dV` for an ideal monatomic gas),
imposed at every instant (quasi-static evolution, hypothesis `hQuasiStatic`); energy balance
`Ė = −L` is the hypothesis `hEnergyBalance` (no nuclear sources, no neutrino losses, no kinetic
energy of the contraction flow). The sign and size of `L` are not restricted in (a)–(c).

Proof sketch: (a) is linear arithmetic on the virial theorem. (b) at every instant `E = Ω/2` and
`K = −Ω/2` as functions of time, so uniqueness of derivatives gives `−L = Ω'/2` and `K̇ = −Ω'/2`.
(c) rewrites `Ω` by AC-13.4. (d) integrates `Ė = −L` over `[t₁, t₂]` (fundamental theorem of
calculus) and evaluates `E = −(3/10) G M²/R` at both ends.

Not covered: the order-of-magnitude statement `t_KH ≈ G M²/(R L)`; other prefactor conventions
as theorems; deriving quasi-static evolution from time-dependent hydrodynamics; non-ideal or
non-monatomic gases (where `E = Ω/2` changes); nuclear burning, radiative transfer or a model for
`L`; non-homologous contraction in (d); existence or convergence of the contraction; general
relativity.

Catalogue id: AC-42 (extension of AC-13). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.Astrophysics

open Real Set intervalIntegral

/-- Total energy `E = K + Ω` of a star of ideal monatomic gas. -/
noncomputable def starTotalEnergy (G R : ℝ) (ρ P m : ℝ → ℝ) : ℝ :=
  monatomicThermalEnergy R P + gravitationalEnergy G R ρ m

/-- Kelvin–Helmholtz time with the explicit convention `t_KH = −Ω / L`: gravitational binding
energy divided by luminosity. -/
noncomputable def kelvinHelmholtzTime (Ω L : ℝ) : ℝ := -Ω / L

/-- (a) For a hydrostatic star of ideal monatomic gas, `E = Ω/2` and `E = −K`. -/
theorem IsHydrostaticStar.totalEnergy_eq {G R : ℝ} {ρ P m : ℝ → ℝ}
    (hStar : IsHydrostaticStar G R ρ P m) :
    starTotalEnergy G R ρ P m = gravitationalEnergy G R ρ m / 2 ∧
      starTotalEnergy G R ρ P m = -monatomicThermalEnergy R P := by
  have h := hStar.virial
  unfold starTotalEnergy
  constructor <;> linarith

/-- (a) The uniform-density star has total energy `E = −(3/10) G M² / R`. -/
theorem uniformStar_totalEnergy {G R ρ₀ : ℝ} (hR : 0 < R) :
    starTotalEnergy G R (fun _ => ρ₀) (uniformPressure G R ρ₀) (uniformMass ρ₀) =
      -(3 / 10 * G * uniformMass ρ₀ R ^ 2 / R) := by
  rw [((uniformStar hR).1.totalEnergy_eq).1, (uniformStar hR).2]
  ring

/-- (b) Quasi-static contraction: if every instant is a hydrostatic star, `Ω` has derivative `Ω'`
at `t` and the total energy obeys `Ė = −L`, then `L(t) = −Ω'/2` and `K̇(t) = L(t)`. -/
theorem quasiStatic_luminosity {G : ℝ} {R : ℝ → ℝ} {ρ P m : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {t Ω' : ℝ}
    (hQuasiStatic : ∀ s, IsHydrostaticStar G (R s) (ρ s) (P s) (m s))
    (hOmegaDeriv : HasDerivAt (fun s => gravitationalEnergy G (R s) (ρ s) (m s)) Ω' t)
    (hEnergyBalance :
      HasDerivAt (fun s => starTotalEnergy G (R s) (ρ s) (P s) (m s)) (-L t) t) :
    L t = -Ω' / 2 ∧
      HasDerivAt (fun s => monatomicThermalEnergy (R s) (P s)) (L t) t := by
  have hE : (fun s => starTotalEnergy G (R s) (ρ s) (P s) (m s)) =
      fun s => (1 / 2 : ℝ) * gravitationalEnergy G (R s) (ρ s) (m s) := by
    funext s
    rw [((hQuasiStatic s).totalEnergy_eq).1]
    ring
  have hK : (fun s => monatomicThermalEnergy (R s) (P s)) =
      fun s => (-1 / 2 : ℝ) * gravitationalEnergy G (R s) (ρ s) (m s) := by
    funext s
    have h := (hQuasiStatic s).virial
    linarith
  have hEΩ : HasDerivAt (fun s => starTotalEnergy G (R s) (ρ s) (P s) (m s))
      ((1 / 2 : ℝ) * Ω') t := by
    rw [hE]
    exact hOmegaDeriv.const_mul (1 / 2 : ℝ)
  have hL : -L t = (1 / 2 : ℝ) * Ω' := hEnergyBalance.unique hEΩ
  refine ⟨by linarith, ?_⟩
  rw [hK]
  convert hOmegaDeriv.const_mul (-1 / 2 : ℝ) using 1
  linarith

/-- (c) For a hydrostatic star, `t_KH = −Ω / L = 2K / L`. -/
theorem IsHydrostaticStar.kelvinHelmholtzTime_eq {G R : ℝ} {ρ P m : ℝ → ℝ}
    (hStar : IsHydrostaticStar G R ρ P m) (L : ℝ) :
    kelvinHelmholtzTime (gravitationalEnergy G R ρ m) L =
      2 * monatomicThermalEnergy R P / L := by
  have h := hStar.virial
  unfold kelvinHelmholtzTime
  rw [show -gravitationalEnergy G R ρ m = 2 * monatomicThermalEnergy R P by linarith]

/-- (c) For the uniform-density star of mass `M = (4π/3) ρ₀ R³`, `t_KH = 3 G M² / (5 R L)`. -/
theorem kelvinHelmholtzTime_uniform {G R ρ₀ : ℝ} (hR : 0 < R) (L : ℝ) :
    kelvinHelmholtzTime (gravitationalEnergy G R (fun _ => ρ₀) (uniformMass ρ₀)) L =
      3 * G * uniformMass ρ₀ R ^ 2 / (5 * R * L) := by
  rw [(uniformStar hR).2]
  unfold kelvinHelmholtzTime
  ring

/-- (d) Homologous contraction of a uniform-density star of fixed mass `M` at constant
luminosity `L > 0`: if `Ė = −L` on `[t₁, t₂]`, then
`t₂ − t₁ = 3 G M² / (10 L) · (1/R(t₂) − 1/R(t₁))`. -/
theorem uniform_contraction_time {G M L t₁ t₂ : ℝ} {R ρ₀ : ℝ → ℝ}
    (hOrder : t₁ ≤ t₂) (hLumPos : 0 < L)
    (hRadiusPos : ∀ s ∈ Icc t₁ t₂, 0 < R s)
    (hMass : ∀ s ∈ Icc t₁ t₂, uniformMass (ρ₀ s) (R s) = M)
    (hEnergyBalance : ∀ s ∈ Icc t₁ t₂, HasDerivAt
      (fun s => starTotalEnergy G (R s) (fun _ => ρ₀ s) (uniformPressure G (R s) (ρ₀ s))
        (uniformMass (ρ₀ s))) (-L) s) :
    t₂ - t₁ = 3 * G * M ^ 2 / (10 * L) * (1 / R t₂ - 1 / R t₁) := by
  have h₁ : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, hOrder⟩
  have h₂ : t₂ ∈ Icc t₁ t₂ := ⟨hOrder, le_rfl⟩
  have hFTC := integral_eq_sub_of_hasDerivAt (f' := fun _ => -L)
    (fun x hx => hEnergyBalance x (by rwa [uIcc_of_le hOrder] at hx)) intervalIntegrable_const
  simp only [integral_const, smul_eq_mul] at hFTC
  rw [uniformStar_totalEnergy (hRadiusPos t₂ h₂),
    uniformStar_totalEnergy (hRadiusPos t₁ h₁), hMass t₂ h₂, hMass t₁ h₁] at hFTC
  have key : L * (t₂ - t₁) = 3 * G * M ^ 2 / 10 * (1 / R t₂ - 1 / R t₁) := by
    linear_combination (-1 : ℝ) * hFTC
  calc t₂ - t₁ = L * (t₂ - t₁) / L := (mul_div_cancel_left₀ _ hLumPos.ne').symm
    _ = 3 * G * M ^ 2 / (10 * L) * (1 / R t₂ - 1 / R t₁) := by rw [key]; ring

end Coelestis.Astrophysics
