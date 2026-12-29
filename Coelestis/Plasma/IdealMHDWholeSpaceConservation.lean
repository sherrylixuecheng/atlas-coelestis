import Coelestis.Plasma.IdealMHDAssembly

/-!
# PL-06 · Whole-space conservation of mass, momentum and energy in ideal MHD

**Theory.** For smooth solutions of compressible ideal magnetohydrodynamics whose fields
vanish outside a bounded region, the total mass, every component of the total momentum and
the total (internal, kinetic and magnetic) energy on all of ℝ³ are constant in time.

**Setting.** Magnetic units with permeability one, as in `IdealMHDAssembly` (PL-43). Fields
on ℝ³ (`Fin 3 → ℝ`): density ρ, pressure p, internal energy per volume e, velocity u and
magnetic field B, all C¹ in (t, x). At every time t the equations hold through first jets on
a fixed closed box [a, b]: continuity, internal energy, ∇·B = 0, momentum with the Lorentz
force (∇×B)×B and induction Bₜ = ∇×(u×B), exactly as in the PL-43 box balances, now with the
jets indexed by time. Support hypothesis (explicit): at every time all five fields vanish
outside the open box ∏ (aᵢ, bᵢ), i.e. the fluid and its field are confined to a bounded
region surrounded by vacuum with zero field; this is compact support in space, uniformly in
time, since every compact set lies in such a box.

**Result.** `ideal_mhd_whole_space_conservation`: for any two times s₀, s₁ the integrals over
ℝ³ of ρ, of ρuᵢ (each i) and of the total energy density e + ρ|u|²/2 + |B|²/2 agree.

**Proof sketch.** On each face of the box the point lies outside the open box, so every
field and hence every conservative flux vanishes there; the PL-43 box balances give zero
time derivative of the box integrals at every time, which are therefore constant. The fields
vanish off the closed box, so the box integrals are the whole-space integrals.

**Not covered.** Solutions without compact support (decay at infinity), existence of such
solutions, weak solutions and shocks, and magnetic helicity (PL-12).

Catalogue id: PL-06. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Matrix Coelestis.ContinuumMechanics
open scoped BigOperators Matrix Topology

local notation "R3" => (Fin 3 → ℝ)

/-- **PL-06 (whole-space conservation).** Compressible ideal-MHD fields that are C¹, satisfy
the equations in jet form on a box at every time, and vanish outside the open box at every
time have constant total mass, total momentum and total energy on ℝ³. -/
theorem ideal_mhd_whole_space_conservation
    (a b : R3) (hab : a ≤ b)
    (ρ p e : ℝ → R3 → ℝ) (u B : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hp : ContDiff ℝ 1 (Function.uncurry p))
    (he : ContDiff ℝ 1 (Function.uncurry e))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hB : ContDiff ℝ 1 (Function.uncurry B))
    (ρt et : ℝ → R3 → ℝ) (ut Bt : ℝ → R3 → R3)
    (gρ gp ge : ℝ → R3 → R3) (A C : ℝ → R3 → Matrix (Fin 3) (Fin 3) ℝ)
    (hTime : ∀ t, ∀ x ∈ Icc a b,
      HasDerivAt (fun s => ρ s x) (ρt t x) t ∧
      HasDerivAt (fun s => e s x) (et t x) t ∧
      (∀ j, HasDerivAt (fun s => u s x j) (ut t x j) t) ∧
      (∀ j, HasDerivAt (fun s => B s x j) (Bt t x j) t))
    (hSpace : ∀ t, ∀ x ∈ Icc a b, ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => ρ t (x + s • Pi.single j 1)) (gρ t x j) 0 ∧
      HasDerivAt (fun s : ℝ => p t (x + s • Pi.single j 1)) (gp t x j) 0 ∧
      HasDerivAt (fun s : ℝ => e t (x + s • Pi.single j 1)) (ge t x j) 0 ∧
      (∀ i, HasDerivAt (fun s : ℝ => u t (x + s • Pi.single j 1) i) (A t x i j) 0) ∧
      (∀ i, HasDerivAt (fun s : ℝ => B t (x + s • Pi.single j 1) i) (C t x i j) 0))
    (hPDE : ∀ t, ∀ x ∈ Icc a b,
      ρt t x + u t x ⬝ᵥ gρ t x + ρ t x * (A t x).trace = 0 ∧
      et t x + u t x ⬝ᵥ ge t x + (e t x + p t x) * (A t x).trace = 0 ∧
      (C t x).trace = 0 ∧
      (∀ i, ρ t x * (ut t x i + (A t x *ᵥ u t x) i) + gp t x i =
        (cartesianCurl (C t x) ⨯₃ B t x) i) ∧
      Bt t x = cartesianCurl (inductionCrossGradient (u t x) (B t x) (A t x) (C t x)))
    (hSupport : ∀ t x, x ∉ Set.pi univ (fun i => Ioo (a i) (b i)) →
      ρ t x = 0 ∧ p t x = 0 ∧ e t x = 0 ∧ u t x = 0 ∧ B t x = 0) :
    (∀ s₀ s₁ : ℝ, ∫ x, ρ s₁ x = ∫ x, ρ s₀ x) ∧
    (∀ (i : Fin 3) (s₀ s₁ : ℝ), ∫ x, ρ s₁ x * u s₁ x i = ∫ x, ρ s₀ x * u s₀ x i) ∧
    (∀ s₀ s₁ : ℝ, ∫ x, idealMHDEnergy (ρ s₁ x) (e s₁ x) (u s₁ x) (B s₁ x) =
      ∫ x, idealMHDEnergy (ρ s₀ x) (e s₀ x) (u s₀ x) (B s₀ x)) := by
  -- Every face point lies outside the open box.
  have hFace (F : R3 → Fin 3 → ℝ)
      (hF : ∀ x, x ∉ Set.pi univ (fun i => Ioo (a i) (b i)) → F x = 0) :
      mhdBoxFlux a b F = 0 := by
    unfold mhdBoxFlux
    refine Finset.sum_eq_zero fun j _ => ?_
    have hOut (c : ℝ) (hc : c = a j ∨ c = b j) (y : Fin 2 → ℝ) :
        F (j.insertNth c y) j = 0 := by
      have hx : j.insertNth c y ∉ Set.pi univ (fun i => Ioo (a i) (b i)) := by
        intro hx
        have hj := hx j (mem_univ j)
        rw [Fin.insertNth_apply_same] at hj
        rcases hc with rfl | rfl
        · exact lt_irrefl _ hj.1
        · exact lt_irrefl _ hj.2
      simp [hF _ hx]
    simp [hOut (b j) (Or.inr rfl), hOut (a j) (Or.inl rfl)]
  have hSub : Set.pi univ (fun i => Ioo (a i) (b i)) ⊆ Icc a b := fun x hx =>
    ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩
  -- A box integral with zero derivative and an integrand vanishing off the box is a
  -- conserved whole-space integral.
  have hConst (q : ℝ → R3 → ℝ)
      (hd : ∀ t, HasDerivAt (fun s => ∫ x in Icc a b, q s x) 0 t)
      (hq : ∀ t x, x ∉ Set.pi univ (fun i => Ioo (a i) (b i)) → q t x = 0) (s₀ s₁ : ℝ) :
      ∫ x, q s₁ x = ∫ x, q s₀ x := by
    have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) s₁ s₀
    have hw (s : ℝ) : ∫ x in Icc a b, q s x = ∫ x, q s x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hq s x fun h => hx (hSub h)
    simpa only [hw] using hc
  refine ⟨?_, ?_, ?_⟩
  · refine hConst ρ (fun t => ?_) (fun t x hx => (hSupport t x hx).1)
    have h := ideal_mhd_box_mass_of_jets a b hab t ρ u hρ hu (ρt t) (gρ t) (A t)
      (fun x hx => (hTime t x hx).1)
      (fun x hx j => ⟨(hSpace t x hx j).1, (hSpace t x hx j).2.2.2.1⟩)
      (fun x hx => (hPDE t x hx).1)
    have hz : mhdBoxFlux a b (fun x j => ρ t x * u t x j) = 0 := hFace _ fun x hx => by
      obtain ⟨-, -, -, hu0, -⟩ := hSupport t x hx
      funext j
      simp [hu0]
    rwa [hz, neg_zero] at h
  · intro i
    refine hConst (fun s x => ρ s x * u s x i) (fun t => ?_) (fun t x hx => by
      simp [(hSupport t x hx).1])
    have h := (ideal_mhd_box_momentum_energy a b hab t ρ p e u B hρ hp he hu hB
      (ρt t) (et t) (ut t) (Bt t) (gρ t) (gp t) (ge t) (A t) (C t)
      (hTime t) (hSpace t) (hPDE t)).1 i
    have hz : mhdBoxFlux a b
        (fun x j => idealMHDMomentumFlux (ρ t x) (p t x) (u t x) (B t x) i j) = 0 :=
      hFace _ fun x hx => by
        obtain ⟨-, hp0, -, hu0, hB0⟩ := hSupport t x hx
        funext j
        simp [idealMHDMomentumFlux, hp0, hu0, hB0]
    rwa [hz, neg_zero] at h
  · refine hConst (fun s x => idealMHDEnergy (ρ s x) (e s x) (u s x) (B s x)) (fun t => ?_)
      (fun t x hx => by
        obtain ⟨hρ0, -, he0, hu0, hB0⟩ := hSupport t x hx
        simp [idealMHDEnergy, hρ0, he0, hu0, hB0])
    have h := (ideal_mhd_box_momentum_energy a b hab t ρ p e u B hρ hp he hu hB
      (ρt t) (et t) (ut t) (Bt t) (gρ t) (gp t) (ge t) (A t) (C t)
      (hTime t) (hSpace t) (hPDE t)).2
    have hz : mhdBoxFlux a b
        (fun x j => idealMHDEnergyFlux (ρ t x) (p t x) (e t x) (u t x) (B t x) j) = 0 :=
      hFace _ fun x hx => by
        obtain ⟨-, -, -, hu0, hB0⟩ := hSupport t x hx
        funext j
        simp [idealMHDEnergyFlux, hu0, hB0]
    rwa [hz, neg_zero] at h

end Coelestis.Plasma
