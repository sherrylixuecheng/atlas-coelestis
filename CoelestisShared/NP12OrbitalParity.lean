import Mathlib

/-!
# Orbital parity of a two-nucleon partial wave (NP-12)

The relative orbital wave function of two nucleons with angular momentum `L` is a combination of
functions `r ↦ R(‖r‖) · p(r)`, where `p` is a harmonic polynomial on `ℝ³`, homogeneous of degree
`L` (a solid harmonic, so `p(r) = ‖r‖^L Y_LM(r̂)` for a combination of spherical harmonics).
Exchanging the two nucleons sends the relative coordinate `r` to `-r`. This file proves that the
space inversion `f ↦ f ∘ (-·)` acts as `(-1)^L` on that span and restricts it to the span. The
restricted map carries the invariance proof, so it lives here and is shared by `Coelestis/` and
`CoelestisStatements/`.

Proof sketch: `‖-r‖ = ‖r‖` and `p(-r) = (-1)^L p(r)` for a homogeneous `p` of degree `L`
(`MvPolynomial.IsHomogeneous.eval_smul`), so every generator lies in the kernel of
`inversion - (-1)^L`, hence so does the span.

Not covered: the identification of the solid harmonics with the `ℓ(ℓ+1) = L(L+1)` eigenspace of
the orbital angular momentum operator; harmonicity is part of the definition but the parity
argument uses only homogeneity.

Entry: NP-12. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace CoelestisShared.NP12OrbitalParity

/-- Radial function times a harmonic polynomial homogeneous of degree `L`. -/
def partialWaveGenerators (L : ℕ) : Set (EuclideanSpace ℝ (Fin 3) → ℂ) :=
  {h | ∃ (R : ℝ → ℂ) (p : MvPolynomial (Fin 3) ℂ), p.IsHomogeneous L ∧
      (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) = 0 ∧
      h = fun r => R ‖r‖ * MvPolynomial.eval (fun i => ((r i : ℝ) : ℂ)) p}

/-- Orbital wave functions of relative angular momentum `L`. -/
noncomputable def partialWave (L : ℕ) : Submodule ℂ (EuclideanSpace ℝ (Fin 3) → ℂ) :=
  Submodule.span ℂ (partialWaveGenerators L)

/-- Space inversion `r ↦ -r` of the relative coordinate, acting on wave functions. -/
def spaceInversion :
    (EuclideanSpace ℝ (Fin 3) → ℂ) →ₗ[ℂ] (EuclideanSpace ℝ (Fin 3) → ℂ) where
  toFun f r := f (-r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spaceInversion_apply (f : EuclideanSpace ℝ (Fin 3) → ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    spaceInversion f r = f (-r) := rfl

theorem spaceInversion_generator {L : ℕ} {h : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hh : h ∈ partialWaveGenerators L) : spaceInversion h = ((-1 : ℂ) ^ L) • h := by
  obtain ⟨R, p, hHom, -, rfl⟩ := hh
  funext r
  have hArg : (fun i => (((-r) i : ℝ) : ℂ)) = (-1 : ℂ) • fun i => ((r i : ℝ) : ℂ) := by
    funext i
    simp
  simp only [spaceInversion_apply, Pi.smul_apply, smul_eq_mul, norm_neg, hArg,
    hHom.eval_smul]
  ring

theorem partialWave_le_ker (L : ℕ) :
    partialWave L ≤ LinearMap.ker (spaceInversion - ((-1 : ℂ) ^ L) • LinearMap.id) := by
  rw [partialWave, Submodule.span_le]
  intro h hh
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  exact spaceInversion_generator hh

/-- Space inversion multiplies every partial wave of angular momentum `L` by `(-1)^L`. -/
theorem spaceInversion_of_mem_partialWave {L : ℕ} {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : f ∈ partialWave L) : spaceInversion f = ((-1 : ℂ) ^ L) • f := by
  have hKer := partialWave_le_ker L hf
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hKer
  exact hKer

theorem spaceInversion_mapsTo_partialWave (L : ℕ) :
    ∀ f ∈ partialWave L, spaceInversion f ∈ partialWave L := fun f hf => by
  rw [spaceInversion_of_mem_partialWave hf]
  exact (partialWave L).smul_mem _ hf

/-- Space inversion restricted to the partial waves of angular momentum `L`. -/
noncomputable def orbitalParity (L : ℕ) : partialWave L →ₗ[ℂ] partialWave L :=
  spaceInversion.restrict (p := partialWave L) (q := partialWave L)
    (spaceInversion_mapsTo_partialWave L)

theorem orbitalParity_apply (L : ℕ) (f : partialWave L) :
    orbitalParity L f = ((-1 : ℂ) ^ L) • f := by
  apply Subtype.ext
  rw [orbitalParity, LinearMap.coe_restrict_apply, Submodule.coe_smul]
  exact spaceInversion_of_mem_partialWave f.2

end CoelestisShared.NP12OrbitalParity
