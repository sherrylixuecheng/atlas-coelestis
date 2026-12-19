import Coelestis.Plasma.IdealMHDBoxMass
import Coelestis.Plasma.IdealMHDMaterialFlux

/-!
# PL-06 · Ideal MHD conservation laws and Alfvén's frozen-in flux theorem (assembly)

**Theory.** For smooth solutions of compressible ideal magnetohydrodynamics, mass, momentum
and total energy are conserved (their rate of change in a fixed volume is minus the outward
flux through its boundary), and the magnetic flux through any surface carried by the flow is
constant in time (Alfvén, 1942).

**Setting.** Magnetic units with permeability one, as in the PL-06 drafts. Fields on ℝ³
(`Fin 3 → ℝ`): density ρ, pressure p, internal energy per volume e, velocity u, magnetic
field B, all C¹ in (t, x). The equations are supplied pointwise through first jets at time t
on a fixed closed box [a, b]: continuity ρₜ + u·∇ρ + ρ ∇·u = 0, internal energy
eₜ + u·∇e + (e + p) ∇·u = 0, ∇·B = 0, momentum ρ(uₜ + (u·∇)u) + ∇p = (∇×B)×B and induction
Bₜ = ∇×(u×B). Conserved densities and fluxes are those of `IdealMHDLocalConservation` and
`IdealMHDBoxConservation`. For the flux theorem the flow map X(t, ·) is C² with ∂ₜX = u(t, X),
∇·B = 0 and Bₜ = ∇×(u×B) hold at every (t, x), and the surface is a differentiable
parametrization S of labels with an arbitrary measure on the label plane.

**Results.**
* Re-exports of the drafts with their hypotheses verbatim: `alfven_material_frame_flux_eq`
  (`material_surface_flux_eq`), `alfven_patch_flux_pullback` (`material_patch_flux_pullback`),
  `ideal_mhd_induction_material_law` (`induction_material_stretching`),
  `alfven_frozen_in_flux` (`ideal_mhd_flux_of_smooth_flow`),
  `ideal_mhd_local_conservation` (`ideal_mhd_local_momentum_energy`),
  `ideal_mhd_box_mass` (`ideal_mhd_mass_box_balance`) and
  `ideal_mhd_box_momentum_energy` (`ideal_mhd_momentum_energy_box_balance`).
* `ideal_mhd_box_mass_of_jets`: the mass balance under the same jet hypotheses as the
  momentum and energy balances (the draft states continuity with Fréchet derivatives).
* `ideal_mhd_conservation_and_frozen_flux` (headline): for one set of fields (ρ, p, e, u, B)
  the box balances of mass, every momentum component and total energy at time t, and the
  equality of the magnetic flux through the transported surface at any two times s₀, s₁.

**Proof sketch.** The balances and the flux theorem are the drafts' results. The jet form of
continuity is turned into the Fréchet form by uniqueness of derivatives along coordinate
lines and linearity of the Fréchet derivative; the regularity hypotheses of the flux theorem
on u and B follow from C¹ regularity.

**Not covered.** Existence or uniqueness of solutions, weak solutions and shocks, boundary
conditions and global (whole-space) conservation, magnetic helicity and cross-helicity
(PL-12), conservation on moving or curved volumes, and the flux of B through a fixed surface.
The flux theorem concerns signed flux densities integrated over a fixed label measure; no
embedded-surface change of variables is constructed.

Catalogue id: PL-06 (with PL-34 and PL-26 for the Cauchy invariant and affine flux identity).
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Matrix Coelestis.ContinuumMechanics
open scoped BigOperators Matrix Topology

local notation "R3" => (Fin 3 → ℝ)

/-- Flux through a material surface element with given frame equations is constant
(re-export of `material_surface_flux_eq`). -/
theorem alfven_material_frame_flux_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (b u v : X → ℝ → Fin 3 → ℝ) (A : X → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hb : ∀ x t i, HasDerivAt (fun s => b x s i)
      ((A x t).mulVec (b x t) i -
        (A x t 0 0 + A x t 1 1 + A x t 2 2) * b x t i) t)
    (hu : ∀ x t i, HasDerivAt (fun s => u x s i) ((A x t).mulVec (u x t) i) t)
    (hv : ∀ x t i, HasDerivAt (fun s => v x s i) ((A x t).mulVec (v x t) i) t)
    (s t : ℝ) :
    (∫ x, (materialFluxFrame (b x t) (u x t) (v x t)).det ∂μ) =
      ∫ x, (materialFluxFrame (b x s) (u x s) (v x s)).det ∂μ :=
  material_surface_flux_eq μ b u v A hb hu hv s t

/-- Pullback of the flux density along a material patch, given the magnetic Cauchy formula
(re-export of `material_patch_flux_pullback`). -/
theorem alfven_patch_flux_pullback
    (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (X : (ℝ × ℝ) → (Fin 3 → ℝ))
    (z : ℝ × ℝ) (F : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (D : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hΦ : HasFDerivAt Φ F (X z)) (hX : HasFDerivAt X D z)
    (B B₀ : Fin 3 → ℝ) (hdet : (patchDeformationMatrix F).det ≠ 0)
    (hB : B = (patchDeformationMatrix F).det⁻¹ • F B₀) :
    HasFDerivAt (Φ ∘ X) (F.comp D) z ∧
      (materialFluxFrame B ((F.comp D) (1, 0)) ((F.comp D) (0, 1))).det =
      (materialFluxFrame B₀ (D (1, 0)) (D (0, 1))).det :=
  material_patch_flux_pullback Φ X z F D hΦ hX B B₀ hdet hB

/-- The solenoidal induction equation in material (stretching) form
(re-export of `induction_material_stretching`). -/
theorem ideal_mhd_induction_material_law (u B Bt : Fin 3 → ℝ)
    (A C : Matrix (Fin 3) (Fin 3) ℝ) (hSolenoidal : C.trace = 0)
    (hInduction : Bt = cartesianCurl (inductionCrossGradient u B A C)) :
    Bt + C.mulVec u = A.mulVec B - A.trace • B :=
  induction_material_stretching u B Bt A C hSolenoidal hInduction

/-- Alfvén's frozen-in flux theorem for smooth material parametrizations
(re-export of `ideal_mhd_flux_of_smooth_flow`). -/
theorem alfven_frozen_in_flux
    (X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hX : ContDiff ℝ 2 X) (hu : ∀ t, Differentiable ℝ (u t))
    (hB : Differentiable ℝ B)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = u t (X (t, a)))
    (hdiv : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => B (t, y)) x)).trace = 0)
    (hInd : ∀ t x, fderiv ℝ B (t, x) (1, 0) =
      cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => u t y ⨯₃ B (t, y)) x)))
    (S : ℝ × ℝ → Fin 3 → ℝ) (hS : Differentiable ℝ S)
    (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame (B (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (B (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m :=
  ideal_mhd_flux_of_smooth_flow X u B hX hu hB hflow hdiv hInd S hS m s t

/-- Local conservative momentum and total-energy laws
(re-export of `ideal_mhd_local_momentum_energy`). -/
theorem ideal_mhd_local_conservation
    (ρ p e ρt et : ℝ) (u B ut Bt gρ gp ge : Fin 3 → ℝ)
    (A C : Matrix (Fin 3) (Fin 3) ℝ)
    (hMass : ρt + u ⬝ᵥ gρ + ρ * A.trace = 0)
    (hInternal : et + u ⬝ᵥ ge + (e + p) * A.trace = 0)
    (hSolenoidal : C.trace = 0)
    (hMomentum : ∀ i, ρ * (ut i + (A *ᵥ u) i) + gp i =
      (cartesianCurl C ⨯₃ B) i)
    (hInduction : Bt = cartesianCurl (inductionCrossGradient u B A C)) :
    (∀ i, ρt * u i + ρ * ut i +
      (∑ j, (gρ j * u i * u j + ρ * A i j * u j + ρ * u i * A j j -
        (C i j * B j + B i * C j j))) +
      (gp i + ∑ j, B j * C j i) = 0) ∧
    idealMHDEnergyVariation ρ ρt et u B ut Bt +
      (∑ j,
        ((idealMHDEnergyVariation ρ (gρ j) (ge j) u B (fun i => A i j) (fun i => C i j)
          + gp j + (B ⬝ᵥ (fun i => C i j))) * u j +
          (idealMHDEnergy ρ e u B + p + (B ⬝ᵥ B) / 2) * A j j -
          ((((fun i => A i j) ⬝ᵥ B) + (u ⬝ᵥ (fun i => C i j))) * B j +
            (u ⬝ᵥ B) * C j j))) = 0 :=
  ideal_mhd_local_momentum_energy ρ p e ρt et u B ut Bt gρ gp ge A C
    hMass hInternal hSolenoidal hMomentum hInduction

/-- Mass balance on a fixed box (re-export of `ideal_mhd_mass_box_balance`). -/
theorem ideal_mhd_box_mass
    (a b : R3) (hab : a ≤ b) (t : ℝ) (ρ : ℝ → R3 → ℝ) (u : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hMass : ∀ x ∈ Icc a b, fderiv ℝ (fun s => ρ s x) t 1 +
      fderiv ℝ (ρ t) x (u t x) +
      ρ t x * (∑ j, fderiv ℝ (u t) x (Pi.single j 1) j) = 0) :
    HasDerivAt (fun s => ∫ x in Icc a b, ρ s x)
      (-mhdBoxFlux a b (fun x j => ρ t x * u t x j)) t :=
  ideal_mhd_mass_box_balance a b hab t ρ u hρ hu hMass

/-- Momentum and total-energy balances on a fixed box
(re-export of `ideal_mhd_momentum_energy_box_balance`). -/
theorem ideal_mhd_box_momentum_energy
    (a b : R3) (hab : a ≤ b) (t : ℝ)
    (ρ p e : ℝ → R3 → ℝ) (u B : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hp : ContDiff ℝ 1 (Function.uncurry p))
    (he : ContDiff ℝ 1 (Function.uncurry e))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hB : ContDiff ℝ 1 (Function.uncurry B))
    (ρt et : R3 → ℝ) (ut Bt : R3 → R3)
    (gρ gp ge : R3 → R3) (A C : R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hTime : ∀ x ∈ Icc a b,
      HasDerivAt (fun s => ρ s x) (ρt x) t ∧
      HasDerivAt (fun s => e s x) (et x) t ∧
      (∀ j, HasDerivAt (fun s => u s x j) (ut x j) t) ∧
      (∀ j, HasDerivAt (fun s => B s x j) (Bt x j) t))
    (hSpace : ∀ x ∈ Icc a b, ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => ρ t (x + s • Pi.single j 1)) (gρ x j) 0 ∧
      HasDerivAt (fun s : ℝ => p t (x + s • Pi.single j 1)) (gp x j) 0 ∧
      HasDerivAt (fun s : ℝ => e t (x + s • Pi.single j 1)) (ge x j) 0 ∧
      (∀ i, HasDerivAt (fun s : ℝ => u t (x + s • Pi.single j 1) i) (A x i j) 0) ∧
      (∀ i, HasDerivAt (fun s : ℝ => B t (x + s • Pi.single j 1) i) (C x i j) 0))
    (hPDE : ∀ x ∈ Icc a b,
      ρt x + u t x ⬝ᵥ gρ x + ρ t x * (A x).trace = 0 ∧
      et x + u t x ⬝ᵥ ge x + (e t x + p t x) * (A x).trace = 0 ∧
      (C x).trace = 0 ∧
      (∀ i, ρ t x * (ut x i + (A x *ᵥ u t x) i) + gp x i =
        (cartesianCurl (C x) ⨯₃ B t x) i) ∧
      Bt x = cartesianCurl (inductionCrossGradient (u t x) (B t x) (A x) (C x))) :
    (∀ i : Fin 3, HasDerivAt (fun s => ∫ x in Icc a b, ρ s x * u s x i)
      (-mhdBoxFlux a b (fun x j => idealMHDMomentumFlux (ρ t x) (p t x) (u t x) (B t x) i j)) t) ∧
    HasDerivAt (fun s => ∫ x in Icc a b, idealMHDEnergy (ρ s x) (e s x) (u s x) (B s x))
      (-mhdBoxFlux a b (fun x j => idealMHDEnergyFlux (ρ t x) (p t x) (e t x) (u t x) (B t x) j)) t :=
  ideal_mhd_momentum_energy_box_balance a b hab t ρ p e u B hρ hp he hu hB
    ρt et ut Bt gρ gp ge A C hTime hSpace hPDE

/-- Derivative of a differentiable map along the coordinate line through `x`. -/
private theorem assembly_line_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : R3 → F) (x : R3) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => g (x + s • Pi.single j 1)) (fderiv ℝ g x (Pi.single j 1)) 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • (Pi.single j 1 : R3))
      ((1 : ℝ) • (Pi.single j 1 : R3)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1 : R3)).const_add x
  rw [one_smul] at hline
  exact hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

/-- Continuity in jet form at one point gives continuity in Fréchet form there. -/
private theorem assembly_mass_of_jets (t : ℝ) (ρ : ℝ → R3 → ℝ) (u : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hu : ContDiff ℝ 1 (Function.uncurry u))
    (x : R3) (ρt : ℝ) (gρ : R3) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hρt : HasDerivAt (fun s => ρ s x) ρt t)
    (hgρ : ∀ j : Fin 3, HasDerivAt (fun s : ℝ => ρ t (x + s • Pi.single j 1)) (gρ j) 0)
    (hA : ∀ j : Fin 3, ∀ i, HasDerivAt (fun s : ℝ => u t (x + s • Pi.single j 1) i) (A i j) 0)
    (hMass : ρt + u t x ⬝ᵥ gρ + ρ t x * A.trace = 0) :
    fderiv ℝ (fun s => ρ s x) t 1 + fderiv ℝ (ρ t) x (u t x) +
      ρ t x * (∑ j, fderiv ℝ (u t) x (Pi.single j 1) j) = 0 := by
  have hpair : ContDiff ℝ 1 (fun y : R3 => (t, y)) := contDiff_const.prodMk contDiff_id
  have hρx : Differentiable ℝ (ρ t) := (hρ.comp hpair).differentiable one_ne_zero
  have hux : Differentiable ℝ (u t) := (hu.comp hpair).differentiable one_ne_zero
  have h1 : fderiv ℝ (fun s => ρ s x) t 1 = ρt := by
    rw [fderiv_apply_one_eq_deriv, hρt.deriv]
  have hg (j : Fin 3) : fderiv ℝ (ρ t) x (Pi.single j 1) = gρ j :=
    (assembly_line_deriv (ρ t) x (hρx x) j).unique (hgρ j)
  have hd (j : Fin 3) : fderiv ℝ (u t) x (Pi.single j 1) j = A j j :=
    (hasDerivAt_pi.1 (assembly_line_deriv (u t) x (hux x) j) j).unique (hA j j)
  have hcoord : u t x = ∑ j : Fin 3, u t x j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have hsum : fderiv ℝ (ρ t) x (u t x) = u t x ⬝ᵥ gρ := by
    conv_lhs => rw [hcoord]
    simp only [map_sum, map_smul, smul_eq_mul, hg, dotProduct]
  have htr : (∑ j, fderiv ℝ (u t) x (Pi.single j 1) j) = A.trace := by
    simp only [hd, Matrix.trace, Matrix.diag]
  rw [h1, hsum, htr]
  exact hMass

/-- Mass balance on a fixed box under the jet hypotheses used for momentum and energy. -/
theorem ideal_mhd_box_mass_of_jets
    (a b : R3) (hab : a ≤ b) (t : ℝ) (ρ : ℝ → R3 → ℝ) (u : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (ρt : R3 → ℝ) (gρ : R3 → R3) (A : R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hTime : ∀ x ∈ Icc a b, HasDerivAt (fun s => ρ s x) (ρt x) t)
    (hSpace : ∀ x ∈ Icc a b, ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => ρ t (x + s • Pi.single j 1)) (gρ x j) 0 ∧
      (∀ i, HasDerivAt (fun s : ℝ => u t (x + s • Pi.single j 1) i) (A x i j) 0))
    (hMass : ∀ x ∈ Icc a b, ρt x + u t x ⬝ᵥ gρ x + ρ t x * (A x).trace = 0) :
    HasDerivAt (fun s => ∫ x in Icc a b, ρ s x)
      (-mhdBoxFlux a b (fun x j => ρ t x * u t x j)) t :=
  ideal_mhd_mass_box_balance a b hab t ρ u hρ hu fun x hx =>
    assembly_mass_of_jets t ρ u hρ hu x (ρt x) (gρ x) (A x) (hTime x hx)
      (fun j => (hSpace x hx j).1) (fun j => (hSpace x hx j).2) (hMass x hx)

/-- **PL-06 headline.** For C¹ compressible ideal-MHD fields (ρ, p, e, u, B) satisfying the
continuity, internal-energy, solenoidal, momentum and induction equations in jet form on a
fixed box at time t, the mass, each momentum component and the total energy in the box
change at minus their outward boundary fluxes. If moreover the C² flow map X follows u and
∇·B = 0 and Bₜ = ∇×(u×B) hold everywhere, the magnetic flux through every transported
differentiable surface S is the same at any two times s₀ and s₁ (Alfvén). -/
theorem ideal_mhd_conservation_and_frozen_flux
    (a b : R3) (hab : a ≤ b) (t : ℝ)
    (ρ p e : ℝ → R3 → ℝ) (u B : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hp : ContDiff ℝ 1 (Function.uncurry p))
    (he : ContDiff ℝ 1 (Function.uncurry e))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hB : ContDiff ℝ 1 (Function.uncurry B))
    (ρt et : R3 → ℝ) (ut Bt : R3 → R3)
    (gρ gp ge : R3 → R3) (A C : R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hTime : ∀ x ∈ Icc a b,
      HasDerivAt (fun s => ρ s x) (ρt x) t ∧
      HasDerivAt (fun s => e s x) (et x) t ∧
      (∀ j, HasDerivAt (fun s => u s x j) (ut x j) t) ∧
      (∀ j, HasDerivAt (fun s => B s x j) (Bt x j) t))
    (hSpace : ∀ x ∈ Icc a b, ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => ρ t (x + s • Pi.single j 1)) (gρ x j) 0 ∧
      HasDerivAt (fun s : ℝ => p t (x + s • Pi.single j 1)) (gp x j) 0 ∧
      HasDerivAt (fun s : ℝ => e t (x + s • Pi.single j 1)) (ge x j) 0 ∧
      (∀ i, HasDerivAt (fun s : ℝ => u t (x + s • Pi.single j 1) i) (A x i j) 0) ∧
      (∀ i, HasDerivAt (fun s : ℝ => B t (x + s • Pi.single j 1) i) (C x i j) 0))
    (hPDE : ∀ x ∈ Icc a b,
      ρt x + u t x ⬝ᵥ gρ x + ρ t x * (A x).trace = 0 ∧
      et x + u t x ⬝ᵥ ge x + (e t x + p t x) * (A x).trace = 0 ∧
      (C x).trace = 0 ∧
      (∀ i, ρ t x * (ut x i + (A x *ᵥ u t x) i) + gp x i =
        (cartesianCurl (C x) ⨯₃ B t x) i) ∧
      Bt x = cartesianCurl (inductionCrossGradient (u t x) (B t x) (A x) (C x)))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ s y, fderiv ℝ X (s, y) (1, 0) = u s (X (s, y)))
    (hdiv : ∀ s x, (patchDeformationMatrix (fderiv ℝ (B s) x)).trace = 0)
    (hInd : ∀ s x, fderiv ℝ (Function.uncurry B) (s, x) (1, 0) =
      cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => u s y ⨯₃ B s y) x)))
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (m : Measure (ℝ × ℝ)) (s₀ s₁ : ℝ) :
    HasDerivAt (fun s => ∫ x in Icc a b, ρ s x)
      (-mhdBoxFlux a b (fun x j => ρ t x * u t x j)) t ∧
    (∀ i : Fin 3, HasDerivAt (fun s => ∫ x in Icc a b, ρ s x * u s x i)
      (-mhdBoxFlux a b (fun x j => idealMHDMomentumFlux (ρ t x) (p t x) (u t x) (B t x) i j)) t) ∧
    HasDerivAt (fun s => ∫ x in Icc a b, idealMHDEnergy (ρ s x) (e s x) (u s x) (B s x))
      (-mhdBoxFlux a b (fun x j => idealMHDEnergyFlux (ρ t x) (p t x) (e t x) (u t x) (B t x) j)) t ∧
    (∫ z, (materialFluxFrame (B s₁ (X (s₁, S z)))
      (fderiv ℝ (fun w => X (s₁, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s₁, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (B s₀ (X (s₀, S z)))
      (fderiv ℝ (fun w => X (s₀, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s₀, S w)) z (0, 1))).det ∂m := by
  have hME := ideal_mhd_box_momentum_energy a b hab t ρ p e u B hρ hp he hu hB
    ρt et ut Bt gρ gp ge A C hTime hSpace hPDE
  have hMass := ideal_mhd_box_mass_of_jets a b hab t ρ u hρ hu ρt gρ A
    (fun x hx => (hTime x hx).1)
    (fun x hx j => ⟨(hSpace x hx j).1, (hSpace x hx j).2.2.2.1⟩)
    (fun x hx => (hPDE x hx).1)
  have hpair (s : ℝ) : ContDiff ℝ 1 (fun y : R3 => (s, y)) := contDiff_const.prodMk contDiff_id
  have hux (s : ℝ) : Differentiable ℝ (u s) := (hu.comp (hpair s)).differentiable one_ne_zero
  have hFlux := alfven_frozen_in_flux X u (Function.uncurry B) hX hux
    (hB.differentiable one_ne_zero) hflow hdiv hInd S hS m s₀ s₁
  exact ⟨hMass, hME.1, hME.2, hFlux⟩

end Coelestis.Plasma
