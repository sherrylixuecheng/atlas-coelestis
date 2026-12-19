import Coelestis.AdvancedQuantum.LandauLevelLadderEquiv

/-!
# QA-19 (toward) · Magnetic translations and magnetic-periodic Landau eigenspaces

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`, vector
potential `A = (−α B y, (1 − α) B x)` for any real gauge parameter `α` (`α = 0` Landau gauge,
`α = 1/2` symmetric gauge), with QA-37's pointwise operators `Πₓ = −iħ∂ₓ + αeBy`,
`Π_y = −iħ∂_y − (1 − α)eBx`, `H = (Πₓ² + Π_y²)/(2m)`, `a`, `a†`
(`Coelestis.AdvancedQuantum.LandauLevels`) and the smooth eigenspaces `𝓛ₙ` with the ladder
isomorphisms `𝓛₀ ≃ 𝓛ₙ` (`Coelestis.AdvancedQuantum.LandauLevelLadderEquiv`).

The magnetic translation by `(a, b)` in the gauge `α` is
`(T_{(a,b)} ψ)(x, y) = e^{iφ(x,y)} ψ(x − a, y − b)`,
`φ(x, y) = (eB/ħ)((1 − α) a y − α b x)`.
Proved here, for every gauge `α`:

* `T` commutes with `Πₓ` (`Π_y`) on wave functions differentiable along `x` (along `y`), hence
  with `a`, `a†` on such functions and with `H` on `C²` functions; `T` preserves `C^k` for every
  `k`, and is `ℂ`-linear;
* `T` maps each smooth eigenspace `𝓛ₙ` into itself, and `(a†)ⁿ T = T (a†)ⁿ` on `C^∞` functions,
  so the ladder isomorphism `𝓛₀ ≃ 𝓛ₙ` intertwines the translations;
* for any set `G` of translation vectors and any function `χ : ℝ² → ℂ`, the subspace
  `𝓛ₙ(G, χ) = {ψ ∈ 𝓛ₙ | T_g ψ = χ(g) ψ for all g ∈ G}` (magnetic-periodic states, `χ ≡ 1`, or
  states with magnetic Bloch phases `χ`) is linearly isomorphic to `𝓛₀(G, χ)` via `(a†)ⁿ`; so all
  levels have the same `Module.rank` of magnetic-periodic states;
* the magnetic translation algebra `T_u T_v = e^{iθ(u,v)} T_v T_u` with
  `θ(u, v) = (eB/ħ)(u₁v₂ − u₂v₁)`, i.e. `2π` times the flux through the parallelogram spanned by
  `u, v` in units of the flux quantum `h/e`; `θ` does not depend on `α`.

**Assumptions.** `e, B, m > 0` where the ladder structure is used. Wave functions are functions
`ℝ → ℝ → ℂ`, operators act pointwise, and the eigenspaces are smooth eigenspaces without any `L²`
condition. `χ` is an arbitrary function (no character property is assumed or needed).

**Proof sketch.** Along `x`, `x ↦ e^{iφ}` has derivative `−i(eBαb/ħ) e^{iφ}`; the product rule
gives `Πₓ(Tψ) = e^{iφ}(−iħ∂ₓψ + αeB(y − b)ψ)(x − a, y − b) = T(Πₓψ)`; similarly along `y`.
`C²` gives the slice derivatives of `Πₓψ` and `Π_yψ` (QA-37), so `T` commutes with
`H = (Πₓ² + Π_y²)/(2m)`. The covariance condition `T_g ψ = χ(g) ψ` is then preserved by `a`, `a†`,
and the inverse pair `a†`, `a/(n + 1)` of `landauLevelRaiseEquiv` restricts to the subspaces.
The algebra is the identity `φ_u(x, y) + φ_v(x − a, y − b) − φ_v(x, y) − φ_u(x − a', y − b') =
(eB/ħ)(ab' − a'b)`.

**Not covered.** The torus count: that for a lattice `G` with integer flux `N` per cell and a
compatible `χ`, the lowest magnetic-periodic space has dimension `N` (theta functions); hence the
equal ranks here are not yet the value `N`. Also not covered: `L²` theory, self-adjointness of
`H`, completeness of the spectrum, and the projective representation as a group homomorphism.

Catalogue: toward QA-19 (builds on QA-37).
-/

open Complex Constants
open scoped ContDiff

namespace Coelestis.AdvancedQuantum

/-- Phase `φ(x, y) = (eB/ħ)((1 − α) a y − α b x)` of the magnetic translation by `(a, b)` in the
gauge `A = (−α B y, (1 − α) B x)`. -/
noncomputable def magneticPhase (α e B a b x y : ℝ) : ℝ :=
  e * B / (ℏ : ℝ) * ((1 - α) * a * y - α * b * x)

/-- Magnetic translation `(T_{(a,b)} ψ)(x, y) = e^{iφ(x,y)} ψ(x − a, y − b)` in the gauge
`A = (−α B y, (1 − α) B x)`. -/
noncomputable def magneticTranslation (α e B a b : ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => exp (I * magneticPhase α e B a b x y) * ψ (x - a) (y - b)

section Commutation

variable {α e B a b : ℝ} {ψ φ : ℝ → ℝ → ℂ}

private lemma hasDerivAt_magneticPhaseFactor_x (α e B a b x y : ℝ) :
    HasDerivAt (fun x' => exp (I * magneticPhase α e B a b x' y))
      (exp (I * magneticPhase α e B a b x y) *
        (I * ((-(e * B / (ℏ : ℝ) * α * b) : ℝ) : ℂ))) x := by
  have hf : (fun x' : ℝ => ((magneticPhase α e B a b x' y : ℝ) : ℂ)) =
      fun x' => (((-(e * B / (ℏ : ℝ) * α * b)) * x' +
        e * B / (ℏ : ℝ) * ((1 - α) * a * y) : ℝ) : ℂ) := by
    funext x'
    simp only [magneticPhase]
    push_cast
    ring
  have h : HasDerivAt (fun x' : ℝ => ((magneticPhase α e B a b x' y : ℝ) : ℂ))
      ((-(e * B / (ℏ : ℝ) * α * b) : ℝ) : ℂ) x := by
    rw [hf]; exact hasDerivAt_ofReal_affine _ _ x
  exact (h.const_mul I).cexp

private lemma hasDerivAt_magneticPhaseFactor_y (α e B a b x y : ℝ) :
    HasDerivAt (fun y' => exp (I * magneticPhase α e B a b x y'))
      (exp (I * magneticPhase α e B a b x y) *
        (I * ((e * B / (ℏ : ℝ) * (1 - α) * a : ℝ) : ℂ))) y := by
  have hf : (fun y' : ℝ => ((magneticPhase α e B a b x y' : ℝ) : ℂ)) =
      fun y' => (((e * B / (ℏ : ℝ) * (1 - α) * a) * y' +
        -(e * B / (ℏ : ℝ) * (α * b * x)) : ℝ) : ℂ) := by
    funext y'
    simp only [magneticPhase]
    push_cast
    ring
  have h : HasDerivAt (fun y' : ℝ => ((magneticPhase α e B a b x y' : ℝ) : ℂ))
      ((e * B / (ℏ : ℝ) * (1 - α) * a : ℝ) : ℂ) y := by
    rw [hf]; exact hasDerivAt_ofReal_affine _ _ y
  exact (h.const_mul I).cexp

/-- Pointwise form of `Πₓ T = T Πₓ`. -/
lemma kineticX_magneticTranslation_apply {x y : ℝ} {d : ℂ}
    (hψ : HasDerivAt (fun x' => ψ x' (y - b)) d (x - a)) :
    kineticX α e B (magneticTranslation α e B a b ψ) x y =
      exp (I * magneticPhase α e B a b x y) * kineticX α e B ψ (x - a) (y - b) := by
  have hT := (hasDerivAt_magneticPhaseFactor_x α e B a b x y).mul (hψ.comp_sub_const x a)
  rw [kineticX_apply_of_hasDerivAt (g := magneticTranslation α e B a b ψ) hT,
    kineticX_apply_of_hasDerivAt hψ]
  simp only [magneticTranslation]
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Pointwise form of `Π_y T = T Π_y`. -/
lemma kineticY_magneticTranslation_apply {x y : ℝ} {d : ℂ}
    (hψ : HasDerivAt (fun y' => ψ (x - a) y') d (y - b)) :
    kineticY α e B (magneticTranslation α e B a b ψ) x y =
      exp (I * magneticPhase α e B a b x y) * kineticY α e B ψ (x - a) (y - b) := by
  have hT := (hasDerivAt_magneticPhaseFactor_y α e B a b x y).mul (hψ.comp_sub_const y b)
  rw [kineticY_apply_of_hasDerivAt (g := magneticTranslation α e B a b ψ) hT,
    kineticY_apply_of_hasDerivAt hψ]
  simp only [magneticTranslation]
  have hℏ : ((ℏ : ℝ) : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **`T` commutes with `Πₓ`** on wave functions differentiable along `x`. -/
theorem kineticX_magneticTranslation (hψ : ∀ x y, DifferentiableAt ℝ (fun x' => ψ x' y) x) :
    kineticX α e B (magneticTranslation α e B a b ψ) =
      magneticTranslation α e B a b (kineticX α e B ψ) := by
  funext x y
  exact kineticX_magneticTranslation_apply (hψ (x - a) (y - b)).hasDerivAt

/-- **`T` commutes with `Π_y`** on wave functions differentiable along `y`. -/
theorem kineticY_magneticTranslation (hψ : ∀ x y, DifferentiableAt ℝ (fun y' => ψ x y') y) :
    kineticY α e B (magneticTranslation α e B a b ψ) =
      magneticTranslation α e B a b (kineticY α e B ψ) := by
  funext x y
  exact kineticY_magneticTranslation_apply (hψ (x - a) (y - b)).hasDerivAt

/-- **`T` commutes with `a`** on wave functions differentiable along both axes. -/
theorem ladderLower_magneticTranslation
    (hx : ∀ x y, DifferentiableAt ℝ (fun x' => ψ x' y) x)
    (hy : ∀ x y, DifferentiableAt ℝ (fun y' => ψ x y') y) :
    ladderLower α e B (magneticTranslation α e B a b ψ) =
      magneticTranslation α e B a b (ladderLower α e B ψ) := by
  funext x y
  simp only [ladderLower, kineticX_magneticTranslation hx, kineticY_magneticTranslation hy,
    magneticTranslation]
  ring

/-- **`T` commutes with `a†`** on wave functions differentiable along both axes. -/
theorem ladderRaise_magneticTranslation
    (hx : ∀ x y, DifferentiableAt ℝ (fun x' => ψ x' y) x)
    (hy : ∀ x y, DifferentiableAt ℝ (fun y' => ψ x y') y) :
    ladderRaise α e B (magneticTranslation α e B a b ψ) =
      magneticTranslation α e B a b (ladderRaise α e B ψ) := by
  funext x y
  simp only [ladderRaise, kineticX_magneticTranslation hx, kineticY_magneticTranslation hy,
    magneticTranslation]
  ring

private lemma differentiableAt_sliceX_of_contDiff (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    ∀ x y, DifferentiableAt ℝ (fun x' => ψ x' y) x := fun x y =>
  (hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y))).differentiableAt

private lemma differentiableAt_sliceY_of_contDiff (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    ∀ x y, DifferentiableAt ℝ (fun y' => ψ x y') y := fun x y =>
  (hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y))).differentiableAt

/-- **`T` commutes with `H`** on `C²` wave functions, for every gauge `α`. -/
theorem magneticHamiltonian_magneticTranslation (m : ℝ)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    magneticHamiltonian α m e B (magneticTranslation α e B a b ψ) =
      magneticTranslation α e B a b (magneticHamiltonian α m e B ψ) := by
  have hXX : ∀ x y, DifferentiableAt ℝ (fun x' => kineticX α e B ψ x' y) x := fun x y =>
    (hasDerivAt_kineticX_x α e B hψ x y).differentiableAt
  have hYY : ∀ x y, DifferentiableAt ℝ (fun y' => kineticY α e B ψ x y') y := fun x y =>
    (hasDerivAt_kineticY_y α e B hψ x y).differentiableAt
  funext x y
  simp only [magneticHamiltonian,
    kineticX_magneticTranslation (differentiableAt_sliceX_of_contDiff hψ),
    kineticY_magneticTranslation (differentiableAt_sliceY_of_contDiff hψ),
    kineticX_magneticTranslation hXX, kineticY_magneticTranslation hYY, magneticTranslation]
  ring

/-- **`T` preserves `C^k`** for every order `k`, including `C^∞`. -/
theorem contDiff_magneticTranslation {k : WithTop ℕ∞}
    (hψ : ContDiff ℝ k (Function.uncurry ψ)) :
    ContDiff ℝ k (Function.uncurry (magneticTranslation α e B a b ψ)) := by
  have hEq : Function.uncurry (magneticTranslation α e B a b ψ) = fun p : ℝ × ℝ =>
      exp (I * ((magneticPhase α e B a b p.1 p.2 : ℝ) : ℂ)) *
        Function.uncurry ψ (p - (a, b)) := by
    funext p; rfl
  have hPhase : ContDiff ℝ k (fun p : ℝ × ℝ => magneticPhase α e B a b p.1 p.2) := by
    unfold magneticPhase
    exact contDiff_const.mul ((contDiff_const.mul contDiff_snd).sub
      (contDiff_const.mul contDiff_fst))
  rw [hEq]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hPhase)).cexp.mul
    (hψ.comp (contDiff_id.sub contDiff_const))

/-- `T` is additive. -/
theorem magneticTranslation_add (ψ φ : ℝ → ℝ → ℂ) :
    magneticTranslation α e B a b (ψ + φ) =
      magneticTranslation α e B a b ψ + magneticTranslation α e B a b φ := by
  funext x y
  simp only [magneticTranslation, Pi.add_apply]
  ring

/-- `T` is homogeneous. -/
theorem magneticTranslation_smul (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    magneticTranslation α e B a b (c • ψ) = c • magneticTranslation α e B a b ψ := by
  funext x y
  simp only [magneticTranslation, Pi.smul_apply, smul_eq_mul]
  ring

end Commutation

/-! ## The magnetic translation algebra -/

section Algebra

variable {α e B : ℝ}

/-- **Composition.** `T_u T_v = e^{−i(eB/ħ)((1 − α) v₁ u₂ − α v₂ u₁)} T_{u + v}`. -/
theorem magneticTranslation_comp (a b a' b' : ℝ) (ψ : ℝ → ℝ → ℂ) :
    magneticTranslation α e B a b (magneticTranslation α e B a' b' ψ) =
      exp (-(I * ((e * B / (ℏ : ℝ) * ((1 - α) * a' * b - α * b' * a) : ℝ) : ℂ))) •
        magneticTranslation α e B (a + a') (b + b') ψ := by
  funext x y
  simp only [magneticTranslation, Pi.smul_apply, smul_eq_mul]
  rw [sub_sub, sub_sub, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [magneticPhase]
  push_cast
  ring

/-- **Magnetic translation algebra.** For every gauge `α`,
`T_u T_v = e^{iθ(u,v)} T_v T_u` with `θ(u, v) = (eB/ħ)(u₁v₂ − u₂v₁)`: `2π` times the flux
`B (u × v)` through the parallelogram spanned by `u, v` in units of the flux quantum `h/e`. -/
theorem magneticTranslation_commute (a b a' b' : ℝ) (ψ : ℝ → ℝ → ℂ) :
    magneticTranslation α e B a b (magneticTranslation α e B a' b' ψ) =
      exp (I * ((e * B / (ℏ : ℝ) * (a * b' - a' * b) : ℝ) : ℂ)) •
        magneticTranslation α e B a' b' (magneticTranslation α e B a b ψ) := by
  rw [magneticTranslation_comp, magneticTranslation_comp, smul_smul, ← Complex.exp_add,
    add_comm a' a, add_comm b' b]
  congr 2
  push_cast
  ring

end Algebra

/-! ## Translations of the smooth Landau eigenspaces -/

section Levels

variable {α m e B : ℝ}

/-- **`T` preserves each level.** Every magnetic translation maps the smooth eigenspace `𝓛ₙ`
into itself (any gauge, no sign conditions). -/
theorem magneticTranslation_mem_landauLevelSpace {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauLevelSpace α m e B n) (a b : ℝ) :
    magneticTranslation α e B a b ψ ∈ landauLevelSpace α m e B n := by
  obtain ⟨hSmooth, hH⟩ := mem_landauLevelSpace.1 hψ
  refine mem_landauLevelSpace.2 ⟨contDiff_magneticTranslation hSmooth, ?_⟩
  rw [magneticHamiltonian_magneticTranslation m (landauLadder_contDiff_two hSmooth), hH,
    magneticTranslation_smul]

lemma ladderRaise_magneticTranslation_of_contDiff {a b : ℝ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    ladderRaise α e B (magneticTranslation α e B a b ψ) =
      magneticTranslation α e B a b (ladderRaise α e B ψ) :=
  ladderRaise_magneticTranslation (differentiableAt_sliceX_of_contDiff hψ)
    (differentiableAt_sliceY_of_contDiff hψ)

lemma ladderLower_magneticTranslation_of_contDiff {a b : ℝ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    ladderLower α e B (magneticTranslation α e B a b ψ) =
      magneticTranslation α e B a b (ladderLower α e B ψ) :=
  ladderLower_magneticTranslation (differentiableAt_sliceX_of_contDiff hψ)
    (differentiableAt_sliceY_of_contDiff hψ)

/-- **The ladder isomorphism intertwines the translations.** `(a†)ⁿ T = T (a†)ⁿ` on `C^∞` wave
functions. -/
theorem ladderRaise_iterate_magneticTranslation (a b : ℝ) {ψ : ℝ → ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (n : ℕ) :
    (ladderRaise α e B)^[n] (magneticTranslation α e B a b ψ) =
      magneticTranslation α e B a b ((ladderRaise α e B)^[n] ψ) := by
  have hSmooth : ∀ k : ℕ, ContDiff ℝ ∞ (Function.uncurry ((ladderRaise α e B)^[k] ψ)) := by
    intro k
    induction k with
    | zero => exact hψ
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_ladderRaise ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      ladderRaise_magneticTranslation_of_contDiff (landauLadder_contDiff_two (hSmooth n))]

/-- Wave functions covariant under a family `G` of magnetic translations with multipliers `χ`:
`T_g ψ = χ(g) ψ` for every `g ∈ G` (`χ ≡ 1`: magnetic-periodic). -/
def magneticCovariantSpace (α e B : ℝ) (G : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℂ) :
    Submodule ℂ (ℝ → ℝ → ℂ) where
  carrier := {ψ | ∀ g ∈ G, magneticTranslation α e B g.1 g.2 ψ = χ g • ψ}
  add_mem' {ψ φ} hψ hφ g hg := by
    funext x y
    have h1 := congrFun (congrFun (hψ g hg) x) y
    have h2 := congrFun (congrFun (hφ g hg) x) y
    simp only [magneticTranslation, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 + h2
  zero_mem' g _ := by
    funext x y
    simp [magneticTranslation]
  smul_mem' c {ψ} hψ g hg := by
    funext x y
    have h1 := congrFun (congrFun (hψ g hg) x) y
    simp only [magneticTranslation, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    linear_combination c * h1

/-- The `(G, χ)`-covariant states of the `n`-th smooth Landau level,
`𝓛ₙ(G, χ) = {ψ ∈ 𝓛ₙ | T_g ψ = χ(g) ψ for all g ∈ G}`. -/
noncomputable def landauCovariantLevelSpace (α m e B : ℝ) (G : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℂ)
    (n : ℕ) : Submodule ℂ (ℝ → ℝ → ℂ) :=
  landauLevelSpace α m e B n ⊓ magneticCovariantSpace α e B G χ

variable {G : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℂ}

/-- **Raising preserves covariance.** `a† 𝓛ₙ(G, χ) ⊆ 𝓛ₙ₊₁(G, χ)`. -/
theorem ladderRaise_mem_landauCovariantLevelSpace (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace α m e B G χ n) :
    ladderRaise α e B ψ ∈ landauCovariantLevelSpace α m e B G χ (n + 1) := by
  obtain ⟨hLevel, hCov⟩ := Submodule.mem_inf.1 hψ
  have hSmooth := landauLadder_contDiff_two (mem_landauLevelSpace.1 hLevel).1
  refine Submodule.mem_inf.2 ⟨ladderRaise_mem_landauLevelSpace hMass hCharge hField hLevel, ?_⟩
  intro g hg
  have hG : magneticTranslation α e B g.1 g.2 ψ = χ g • ψ := hCov g hg
  rw [← ladderRaise_magneticTranslation_of_contDiff hSmooth, hG, ladderRaise_smul]

/-- **Lowering preserves covariance.** `a 𝓛ₙ₊₁(G, χ) ⊆ 𝓛ₙ(G, χ)`. -/
theorem ladderLower_mem_landauCovariantLevelSpace (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) {n : ℕ} {ψ : ℝ → ℝ → ℂ}
    (hψ : ψ ∈ landauCovariantLevelSpace α m e B G χ (n + 1)) :
    ladderLower α e B ψ ∈ landauCovariantLevelSpace α m e B G χ n := by
  obtain ⟨hLevel, hCov⟩ := Submodule.mem_inf.1 hψ
  have hSmooth := landauLadder_contDiff_two (mem_landauLevelSpace.1 hLevel).1
  refine Submodule.mem_inf.2 ⟨ladderLower_mem_landauLevelSpace hMass hCharge hField hLevel, ?_⟩
  intro g hg
  have hG : magneticTranslation α e B g.1 g.2 ψ = χ g • ψ := hCov g hg
  rw [← ladderLower_magneticTranslation_of_contDiff hSmooth, hG, ladderLower_smul]

/-- `a† : 𝓛ₙ(G, χ) ≃ 𝓛ₙ₊₁(G, χ)` with inverse `a/(n + 1)`. -/
private noncomputable def landauCovariantRaiseEquiv (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) :
    landauCovariantLevelSpace α m e B G χ n ≃ₗ[ℂ]
      landauCovariantLevelSpace α m e B G χ (n + 1) where
  toFun ψ := ⟨ladderRaise α e B ψ,
    ladderRaise_mem_landauCovariantLevelSpace hMass hCharge hField ψ.2⟩
  invFun φ := ⟨((n + 1 : ℕ) : ℂ)⁻¹ • ladderLower α e B φ,
    Submodule.smul_mem _ _ (ladderLower_mem_landauCovariantLevelSpace hMass hCharge hField φ.2)⟩
  map_add' ψ φ := Subtype.ext <|
    ladderRaise_add
      (landauLadder_contDiff_two (mem_landauLevelSpace.1 (Submodule.mem_inf.1 ψ.2).1).1)
      (landauLadder_contDiff_two (mem_landauLevelSpace.1 (Submodule.mem_inf.1 φ.2).1).1)
  map_smul' c ψ := Subtype.ext <| ladderRaise_smul c ψ.1
  left_inv ψ := by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    apply Subtype.ext
    show ((n + 1 : ℕ) : ℂ)⁻¹ • ladderLower α e B (ladderRaise α e B ψ.1) = ψ.1
    rw [ladderLower_ladderRaise_of_mem hMass hCharge hField (Submodule.mem_inf.1 ψ.2).1,
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  right_inv φ := by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    apply Subtype.ext
    show ladderRaise α e B (((n + 1 : ℕ) : ℂ)⁻¹ • ladderLower α e B φ.1) = φ.1
    rw [ladderRaise_smul,
      ladderRaise_ladderLower_of_mem hMass hCharge hField (Submodule.mem_inf.1 φ.2).1,
      smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The composite isomorphism `𝓛₀(G, χ) ≃ 𝓛ₙ(G, χ)` given by `(a†)ⁿ`. -/
private noncomputable def landauCovariantEquivLowest (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) :
    (n : ℕ) → landauCovariantLevelSpace α m e B G χ 0 ≃ₗ[ℂ]
      landauCovariantLevelSpace α m e B G χ n
  | 0 => LinearEquiv.refl ℂ _
  | n + 1 => (landauCovariantEquivLowest hMass hCharge hField n).trans
      (landauCovariantRaiseEquiv hMass hCharge hField n)

lemma landauCovariantEquivLowest_apply (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) (ψ : landauCovariantLevelSpace α m e B G χ 0) :
    (landauCovariantEquivLowest hMass hCharge hField n ψ : ℝ → ℝ → ℂ) =
      (ladderRaise α e B)^[n] ψ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- **Magnetic-periodic states of every level.** For every gauge `α`, `e, B, m > 0`, every set
`G` of translation vectors, every multiplier `χ` and every `n`, the `(G, χ)`-covariant states of
level `n` are linearly isomorphic to those of the lowest level, via `(a†)ⁿ`. -/
theorem landauCovariantLevelSpace_equiv_lowest (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (n : ℕ) :
    ∃ T : landauCovariantLevelSpace α m e B G χ 0 ≃ₗ[ℂ] landauCovariantLevelSpace α m e B G χ n,
      ∀ ψ, (T ψ : ℝ → ℝ → ℂ) = (ladderRaise α e B)^[n] ψ :=
  ⟨landauCovariantEquivLowest hMass hCharge hField n,
    landauCovariantEquivLowest_apply hMass hCharge hField n⟩

/-- **Equal multiplicity of magnetic-periodic states per level.** -/
theorem rank_landauCovariantLevelSpace (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) :
    Module.rank ℂ (landauCovariantLevelSpace α m e B G χ n) =
      Module.rank ℂ (landauCovariantLevelSpace α m e B G χ 0) :=
  (landauCovariantEquivLowest hMass hCharge hField n).rank_eq.symm

end Levels

end Coelestis.AdvancedQuantum
