import Coelestis.AdvancedQuantum.LandauLevels

/-!
# QA-19 (toward) · Ladder isomorphisms between the smooth Landau eigenspaces

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`,
vector potential `A = (−α B y, (1 − α) B x)` for any real `α`, with QA-37's pointwise operators
`Πₓ`, `Π_y`, `H = (Πₓ² + Π_y²)/(2m)`, `a = (Πₓ + iΠ_y)/√(2ħeB)` and `a† = (Πₓ − iΠ_y)/√(2ħeB)`
(`Coelestis.AdvancedQuantum.LandauLevels`).

The `n`-th smooth Landau eigenspace is
`𝓛ₙ = {ψ : ℝ → ℝ → ℂ | ψ is C^∞ on ℝ² and H ψ = ħω_c(n + 1/2) ψ pointwise}`, `ω_c = eB/m`.
Proved here:

* `a` and `a†` map `C^∞` wave functions to `C^∞` wave functions and are `ℂ`-linear there;
* `a†` maps `𝓛ₙ` into `𝓛ₙ₊₁`, `a` maps `𝓛ₙ₊₁` into `𝓛ₙ`, `a a† = (n + 1)` and `a† a = n` on `𝓛ₙ`;
* hence `a†` is a linear isomorphism `𝓛ₙ ≃ 𝓛ₙ₊₁` with inverse `a/(n + 1)`, and by induction every
  `𝓛ₙ` is linearly isomorphic to the lowest level `𝓛₀`; in particular all levels have the same
  `ℂ`-dimension (as cardinals);
* in the symmetric gauge `α = 1/2`, `𝓛₀` contains the linearly independent family
  `z^j e^{−|z|²/(4ℓ²)}` (QA-37), so every `𝓛ₙ` is infinite-dimensional.

**Assumptions.** `e, B, m > 0`; wave functions are `C^∞` functions on `ℝ²` and operators act
pointwise (no `L²` condition, no operator domains).

**Proof sketch.** `Πₓψ = −iħ Dψ(1,0) + αeBy ψ` (QA-37's `kineticX_apply`), and the derivative of
a `C^∞` function is `C^∞` (`contDiff_infty_iff_fderiv`), so `Πₓ`, `Π_y`, `a`, `a†` preserve `C^∞`;
additivity follows from the sum rule for slice derivatives. QA-37's ladder form
`H = ħω_c(a†a + 1/2)` turns `H ψ = ħω_c(n + 1/2)ψ` into `a†aψ = nψ`, and the commutator
`[a, a†] = 1` gives `a†a(a†ψ) = a†(a†a + 1)ψ = (n + 1)a†ψ` and `a†a(aψ) = (a a† − 1)aψ = (n − 1)aψ`.

**Not covered.** Magnetic translations are not defined in QA-37, so the restriction of these
isomorphisms to magnetic-periodic subspaces (equal multiplicity per level on a torus) is not
treated here; neither is the torus count `N = flux`, square integrability of the eigenspaces,
completeness of the spectrum in `L²(ℝ²)` or self-adjointness of `H`.

Catalogue: toward QA-19 (builds on QA-37).
-/

open Complex Constants
open scoped ContDiff

namespace Coelestis.AdvancedQuantum

section Smooth

variable {α e B : ℝ} {ψ φ : ℝ → ℝ → ℂ}

lemma landauLadder_contDiff_two (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ 2 (Function.uncurry ψ) :=
  hψ.of_le (WithTop.coe_le_coe.2 le_top)

private lemma landauLadder_contDiff_fderiv_apply (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (w : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry ψ) p w) :=
  (contDiff_infty_iff_fderiv.1 hψ).2.clm_apply contDiff_const

private lemma landauLadder_contDiff_ofReal_affine (a : ℝ) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((a * f p : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hf)

/-- `Πₓ` maps `C^∞` wave functions to `C^∞` wave functions. -/
theorem contDiff_kineticX (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (kineticX α e B ψ)) := by
  have hEq : Function.uncurry (kineticX α e B ψ) = fun p : ℝ × ℝ =>
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) p (1, 0) +
        ((α * e * B * p.2 : ℝ) : ℂ) * Function.uncurry ψ p := by
    funext p
    exact kineticX_apply α e B (landauLadder_contDiff_two hψ) p.1 p.2
  rw [hEq]
  exact (contDiff_const.mul (landauLadder_contDiff_fderiv_apply hψ (1, 0))).add
    ((landauLadder_contDiff_ofReal_affine (α * e * B) Prod.snd contDiff_snd).mul hψ)

/-- `Π_y` maps `C^∞` wave functions to `C^∞` wave functions. -/
theorem contDiff_kineticY (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (kineticY α e B ψ)) := by
  have hEq : Function.uncurry (kineticY α e B ψ) = fun p : ℝ × ℝ =>
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) p (0, 1) -
        (((1 - α) * e * B * p.1 : ℝ) : ℂ) * Function.uncurry ψ p := by
    funext p
    exact kineticY_apply α e B (landauLadder_contDiff_two hψ) p.1 p.2
  rw [hEq]
  exact (contDiff_const.mul (landauLadder_contDiff_fderiv_apply hψ (0, 1))).sub
    ((landauLadder_contDiff_ofReal_affine ((1 - α) * e * B) Prod.fst contDiff_fst).mul hψ)

/-- **`a` preserves smoothness.** -/
theorem contDiff_ladderLower (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (ladderLower α e B ψ)) :=
  contDiff_const.mul ((contDiff_kineticX hψ).add (contDiff_const.mul (contDiff_kineticY hψ)))

/-- **`a†` preserves smoothness.** -/
theorem contDiff_ladderRaise (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (ladderRaise α e B ψ)) :=
  contDiff_const.mul ((contDiff_kineticX hψ).sub (contDiff_const.mul (contDiff_kineticY hψ)))

lemma kineticX_add (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    kineticX α e B (ψ + φ) = kineticX α e B ψ + kineticX α e B φ := by
  funext x y
  have h := (hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y))).add
    (hasDerivAt_sliceX (hasFDerivAt_uncurry hφ (x, y)))
  rw [kineticX_apply_of_hasDerivAt (g := ψ + φ) h]
  show _ = kineticX α e B ψ x y + kineticX α e B φ x y
  rw [kineticX_apply α e B hψ, kineticX_apply α e B hφ]
  simp only [Pi.add_apply]
  ring

lemma kineticY_add (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    kineticY α e B (ψ + φ) = kineticY α e B ψ + kineticY α e B φ := by
  funext x y
  have h := (hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y))).add
    (hasDerivAt_sliceY (hasFDerivAt_uncurry hφ (x, y)))
  rw [kineticY_apply_of_hasDerivAt (g := ψ + φ) h]
  show _ = kineticY α e B ψ x y + kineticY α e B φ x y
  rw [kineticY_apply α e B hψ, kineticY_apply α e B hφ]
  simp only [Pi.add_apply]
  ring

lemma kineticX_smul (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    kineticX α e B (c • ψ) = c • kineticX α e B ψ := by
  funext x y
  simp only [kineticX, partialX, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field']
  ring

lemma kineticY_smul (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    kineticY α e B (c • ψ) = c • kineticY α e B ψ := by
  funext x y
  simp only [kineticY, partialY, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field']
  ring

lemma ladderLower_add (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    ladderLower α e B (ψ + φ) = ladderLower α e B ψ + ladderLower α e B φ := by
  funext x y
  simp only [ladderLower, kineticX_add hψ hφ, kineticY_add hψ hφ, Pi.add_apply]
  ring

lemma ladderRaise_add (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    ladderRaise α e B (ψ + φ) = ladderRaise α e B ψ + ladderRaise α e B φ := by
  funext x y
  simp only [ladderRaise, kineticX_add hψ hφ, kineticY_add hψ hφ, Pi.add_apply]
  ring

lemma ladderLower_smul (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    ladderLower α e B (c • ψ) = c • ladderLower α e B ψ := by
  funext x y
  simp only [ladderLower, kineticX_smul, kineticY_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma ladderRaise_smul (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    ladderRaise α e B (c • ψ) = c • ladderRaise α e B ψ := by
  funext x y
  simp only [ladderRaise, kineticX_smul, kineticY_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma magneticHamiltonian_add (m : ℝ) (hψ : ContDiff ℝ ∞ (Function.uncurry ψ))
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) :
    magneticHamiltonian α m e B (ψ + φ) =
      magneticHamiltonian α m e B ψ + magneticHamiltonian α m e B φ := by
  have h2ψ := landauLadder_contDiff_two hψ
  have h2φ := landauLadder_contDiff_two hφ
  funext x y
  simp only [magneticHamiltonian, kineticX_add h2ψ h2φ, kineticY_add h2ψ h2φ,
    kineticX_add (landauLadder_contDiff_two (contDiff_kineticX (α := α) (e := e) (B := B) hψ))
      (landauLadder_contDiff_two (contDiff_kineticX hφ)),
    kineticY_add (landauLadder_contDiff_two (contDiff_kineticY (α := α) (e := e) (B := B) hψ))
      (landauLadder_contDiff_two (contDiff_kineticY hφ)), Pi.add_apply]
  ring

lemma magneticHamiltonian_smul (m : ℝ) (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    magneticHamiltonian α m e B (c • ψ) = c • magneticHamiltonian α m e B ψ := by
  funext x y
  simp only [magneticHamiltonian, kineticX_smul, kineticY_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- `[a, a†] = 1` as an identity of functions, for `C²` wave functions. -/
lemma ladderLower_ladderRaise_eq (hCharge : 0 < e) (hField : 0 < B)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    ladderLower α e B (ladderRaise α e B ψ) = ladderRaise α e B (ladderLower α e B ψ) + ψ := by
  funext x y
  simp only [Pi.add_apply]
  linear_combination ladder_commutator α e B hCharge hField hψ x y

end Smooth

/-! ## Smooth wave functions and the ladder operators as linear maps -/

/-- The `ℂ`-vector space of `C^∞` wave functions on the plane. -/
def smoothWave : Submodule ℂ (ℝ → ℝ → ℂ) where
  carrier := {ψ | ContDiff ℝ ∞ (Function.uncurry ψ)}
  add_mem' {ψ φ} hψ hφ := by
    show ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p.1 p.2 + φ p.1 p.2)
    exact hψ.add hφ
  zero_mem' := by
    show ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))
    exact contDiff_const
  smul_mem' c {ψ} hψ := by
    show ContDiff ℝ ∞ (fun p : ℝ × ℝ => c * ψ p.1 p.2)
    exact contDiff_const.mul hψ

/-- The lowering operator `a` as a linear map on `C^∞` wave functions. -/
private noncomputable def ladderLowerMap (α e B : ℝ) : smoothWave →ₗ[ℂ] smoothWave where
  toFun ψ := ⟨ladderLower α e B ψ, contDiff_ladderLower ψ.2⟩
  map_add' ψ φ := Subtype.ext <|
    ladderLower_add (landauLadder_contDiff_two ψ.2) (landauLadder_contDiff_two φ.2)
  map_smul' c ψ := Subtype.ext <| ladderLower_smul c ψ.1

/-- The raising operator `a†` as a linear map on `C^∞` wave functions. -/
private noncomputable def ladderRaiseMap (α e B : ℝ) : smoothWave →ₗ[ℂ] smoothWave where
  toFun ψ := ⟨ladderRaise α e B ψ, contDiff_ladderRaise ψ.2⟩
  map_add' ψ φ := Subtype.ext <|
    ladderRaise_add (landauLadder_contDiff_two ψ.2) (landauLadder_contDiff_two φ.2)
  map_smul' c ψ := Subtype.ext <| ladderRaise_smul c ψ.1

/-- **`a` is a linear operator on `C^∞` wave functions.** -/
theorem exists_ladderLower_linearMap (α e B : ℝ) :
    ∃ L : smoothWave →ₗ[ℂ] smoothWave, ∀ ψ, (L ψ : ℝ → ℝ → ℂ) = ladderLower α e B ψ :=
  ⟨ladderLowerMap α e B, fun _ => rfl⟩

/-- **`a†` is a linear operator on `C^∞` wave functions.** -/
theorem exists_ladderRaise_linearMap (α e B : ℝ) :
    ∃ L : smoothWave →ₗ[ℂ] smoothWave, ∀ ψ, (L ψ : ℝ → ℝ → ℂ) = ladderRaise α e B ψ :=
  ⟨ladderRaiseMap α e B, fun _ => rfl⟩

/-! ## Smooth Landau eigenspaces -/

/-- The `n`-th smooth Landau eigenspace
`𝓛ₙ = {ψ ∈ C^∞(ℝ²) | H ψ = ħω_c(n + 1/2) ψ}` in the gauge `A = (−α B y, (1 − α) B x)`, written as
the span of that set; `mem_landauLevelSpace` shows the set is already a subspace. -/
noncomputable def landauLevelSpace (α m e B : ℝ) (n : ℕ) : Submodule ℂ (ℝ → ℝ → ℂ) :=
  Submodule.span ℂ {ψ | ContDiff ℝ ∞ (Function.uncurry ψ) ∧
    magneticHamiltonian α m e B ψ = (landauLevel m e B n : ℂ) • ψ}

/-- The smooth level-`n` eigenvectors, with their closure under linear combinations. -/
private def landauEigenSubmodule (α m e B : ℝ) (n : ℕ) : Submodule ℂ (ℝ → ℝ → ℂ) where
  carrier := {ψ | ContDiff ℝ ∞ (Function.uncurry ψ) ∧
    magneticHamiltonian α m e B ψ = (landauLevel m e B n : ℂ) • ψ}
  add_mem' {ψ φ} hψ hφ := by
    refine ⟨smoothWave.add_mem hψ.1 hφ.1, ?_⟩
    rw [magneticHamiltonian_add m hψ.1 hφ.1, hψ.2, hφ.2, smul_add]
  zero_mem' := by
    refine ⟨smoothWave.zero_mem, ?_⟩
    have h0 := magneticHamiltonian_smul (α := α) (e := e) (B := B) m 0 0
    simp only [zero_smul] at h0
    rw [h0, smul_zero]
  smul_mem' c {ψ} hψ := by
    refine ⟨smoothWave.smul_mem c hψ.1, ?_⟩
    rw [magneticHamiltonian_smul, hψ.2, smul_comm]

variable {α m e B : ℝ}

/-- **The smooth eigenspace.** `𝓛ₙ` consists exactly of the `C^∞` solutions of
`H ψ = ħω_c(n + 1/2) ψ`. -/
theorem mem_landauLevelSpace {n : ℕ} {ψ : ℝ → ℝ → ℂ} :
    ψ ∈ landauLevelSpace α m e B n ↔ ContDiff ℝ ∞ (Function.uncurry ψ) ∧
      magneticHamiltonian α m e B ψ = (landauLevel m e B n : ℂ) • ψ := by
  have hEq : landauLevelSpace α m e B n = landauEigenSubmodule α m e B n :=
    Submodule.span_eq (landauEigenSubmodule α m e B n)
  rw [hEq]
  rfl

/-- On `C^∞` wave functions the level-`n` equation is `a†a ψ = n ψ`. -/
theorem magneticHamiltonian_eq_iff_number (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (n : ℕ) :
    magneticHamiltonian α m e B ψ = (landauLevel m e B n : ℂ) • ψ ↔
      ladderRaise α e B (ladderLower α e B ψ) = (n : ℂ) • ψ := by
  have hω : (((ℏ : ℝ) * cyclotronFrequency m e B : ℝ) : ℂ) ≠ 0 := by
    have : 0 < (ℏ : ℝ) * cyclotronFrequency m e B := by
      have := ℏ_pos
      simp only [cyclotronFrequency]
      positivity
    exact_mod_cast this.ne'
  have hLadder := magneticHamiltonian_eq_ladder α m e B hCharge hField
    (landauLadder_contDiff_two hψ)
  have hLevel : (landauLevel m e B n : ℂ) =
      (((ℏ : ℝ) * cyclotronFrequency m e B : ℝ) : ℂ) * ((n : ℂ) + 1 / 2) := by
    simp only [landauLevel]
    push_cast
    ring
  constructor
  · intro h
    funext x y
    have hxy := congrFun (congrFun h x) y
    rw [hLadder, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, hLevel] at hxy
    simp only [Pi.smul_apply, smul_eq_mul]
    have := mul_left_cancel₀ hω (hxy.trans (mul_assoc _ _ _))
    linear_combination this
  · intro h
    funext x y
    rw [hLadder, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, hLevel]
    have hxy := congrFun (congrFun h x) y
    simp only [Pi.smul_apply, smul_eq_mul] at hxy
    rw [hxy]
    ring

/-- Membership in `𝓛ₙ` through the number operator. -/
theorem mem_landauLevelSpace_iff_number (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) {ψ : ℝ → ℝ → ℂ} :
    ψ ∈ landauLevelSpace α m e B n ↔ ContDiff ℝ ∞ (Function.uncurry ψ) ∧
      ladderRaise α e B (ladderLower α e B ψ) = (n : ℂ) • ψ := by
  rw [mem_landauLevelSpace]
  constructor
  · rintro ⟨hψ, hH⟩
    exact ⟨hψ, (magneticHamiltonian_eq_iff_number hMass hCharge hField hψ n).1 hH⟩
  · rintro ⟨hψ, hN⟩
    exact ⟨hψ, (magneticHamiltonian_eq_iff_number hMass hCharge hField hψ n).2 hN⟩

/-- **`a a† = n + 1` on level `n`.** -/
theorem ladderLower_ladderRaise_of_mem (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {n : ℕ} {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ landauLevelSpace α m e B n) :
    ladderLower α e B (ladderRaise α e B ψ) = ((n + 1 : ℕ) : ℂ) • ψ := by
  obtain ⟨hSmooth, hN⟩ := (mem_landauLevelSpace_iff_number hMass hCharge hField n).1 hψ
  rw [ladderLower_ladderRaise_eq hCharge hField (landauLadder_contDiff_two hSmooth), hN]
  push_cast
  rw [add_smul, one_smul]

/-- **`a† a = n` on level `n`.** -/
theorem ladderRaise_ladderLower_of_mem (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {n : ℕ} {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ landauLevelSpace α m e B n) :
    ladderRaise α e B (ladderLower α e B ψ) = (n : ℂ) • ψ :=
  ((mem_landauLevelSpace_iff_number hMass hCharge hField n).1 hψ).2

/-- **Raising.** `a†` maps level `n` into level `n + 1`. -/
theorem ladderRaise_mem_landauLevelSpace (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {n : ℕ} {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ landauLevelSpace α m e B n) :
    ladderRaise α e B ψ ∈ landauLevelSpace α m e B (n + 1) := by
  have hSmooth := (mem_landauLevelSpace.1 hψ).1
  refine (mem_landauLevelSpace_iff_number hMass hCharge hField (n + 1)).2
    ⟨contDiff_ladderRaise hSmooth, ?_⟩
  rw [ladderLower_ladderRaise_of_mem hMass hCharge hField hψ, ladderRaise_smul]

/-- **Lowering.** `a` maps level `n + 1` into level `n`. -/
theorem ladderLower_mem_landauLevelSpace (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {n : ℕ} {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ landauLevelSpace α m e B (n + 1)) :
    ladderLower α e B ψ ∈ landauLevelSpace α m e B n := by
  have hSmooth := (mem_landauLevelSpace.1 hψ).1
  have hLow := contDiff_ladderLower (α := α) (e := e) (B := B) hSmooth
  refine (mem_landauLevelSpace_iff_number hMass hCharge hField n).2 ⟨hLow, ?_⟩
  have hComm := ladderLower_ladderRaise_eq (α := α) hCharge hField
    (landauLadder_contDiff_two hLow)
  have hN := ladderRaise_ladderLower_of_mem hMass hCharge hField hψ
  rw [hN, ladderLower_smul] at hComm
  have : ladderRaise α e B (ladderLower α e B (ladderLower α e B ψ)) =
      ((n + 1 : ℕ) : ℂ) • ladderLower α e B ψ - ladderLower α e B ψ := by
    rw [hComm]; abel
  rw [this]
  push_cast
  rw [add_smul, one_smul]
  abel

/-- **Ladder isomorphism.** `a† : 𝓛ₙ → 𝓛ₙ₊₁` is a linear isomorphism with inverse `a/(n + 1)`. -/
noncomputable def landauLevelRaiseEquiv (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) : landauLevelSpace α m e B n ≃ₗ[ℂ] landauLevelSpace α m e B (n + 1) where
  toFun ψ := ⟨ladderRaise α e B ψ, ladderRaise_mem_landauLevelSpace hMass hCharge hField ψ.2⟩
  invFun φ := ⟨((n + 1 : ℕ) : ℂ)⁻¹ • ladderLower α e B φ,
    Submodule.smul_mem _ _ (ladderLower_mem_landauLevelSpace hMass hCharge hField φ.2)⟩
  map_add' ψ φ := Subtype.ext <|
    ladderRaise_add (landauLadder_contDiff_two (mem_landauLevelSpace.1 ψ.2).1)
      (landauLadder_contDiff_two (mem_landauLevelSpace.1 φ.2).1)
  map_smul' c ψ := Subtype.ext <| ladderRaise_smul c ψ.1
  left_inv ψ := by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    apply Subtype.ext
    show ((n + 1 : ℕ) : ℂ)⁻¹ • ladderLower α e B (ladderRaise α e B ψ.1) = ψ.1
    rw [ladderLower_ladderRaise_of_mem hMass hCharge hField ψ.2, smul_smul,
      inv_mul_cancel₀ hne, one_smul]
  right_inv φ := by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    apply Subtype.ext
    show ladderRaise α e B (((n + 1 : ℕ) : ℂ)⁻¹ • ladderLower α e B φ.1) = φ.1
    rw [ladderRaise_smul, ladderRaise_ladderLower_of_mem hMass hCharge hField φ.2, smul_smul,
      inv_mul_cancel₀ hne, one_smul]

/-- The composite isomorphism `𝓛₀ ≃ 𝓛ₙ` given by `(a†)ⁿ`, up to the inverse normalisation. -/
noncomputable def landauLevelEquivLowest (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) :
    (n : ℕ) → landauLevelSpace α m e B 0 ≃ₗ[ℂ] landauLevelSpace α m e B n
  | 0 => LinearEquiv.refl ℂ _
  | n + 1 => (landauLevelEquivLowest hMass hCharge hField n).trans
      (landauLevelRaiseEquiv hMass hCharge hField n)

/-- The forward map of `landauLevelEquivLowest` is `(a†)ⁿ`. -/
theorem landauLevelEquivLowest_apply (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) (ψ : landauLevelSpace α m e B 0) :
    (landauLevelEquivLowest hMass hCharge hField n ψ : ℝ → ℝ → ℂ) =
      (ladderRaise α e B)^[n] ψ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- **All smooth Landau eigenspaces are isomorphic.** For every gauge `α`, `e, B, m > 0` and every
`n`, the level-`n` eigenspace is linearly isomorphic to the lowest one, via `(a†)ⁿ`. -/
theorem landauLevelSpace_equiv_lowest (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) : ∃ T : landauLevelSpace α m e B 0 ≃ₗ[ℂ] landauLevelSpace α m e B n,
      ∀ ψ, (T ψ : ℝ → ℝ → ℂ) = (ladderRaise α e B)^[n] ψ :=
  ⟨landauLevelEquivLowest hMass hCharge hField n,
    landauLevelEquivLowest_apply hMass hCharge hField n⟩

/-- **Equal multiplicity of all levels.** Every smooth Landau eigenspace has the dimension of the
lowest one. -/
theorem rank_landauLevelSpace (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (n : ℕ) :
    Module.rank ℂ (landauLevelSpace α m e B n) = Module.rank ℂ (landauLevelSpace α m e B 0) :=
  (landauLevelEquivLowest hMass hCharge hField n).rank_eq.symm

/-! ## Symmetric gauge: every level is infinite-dimensional -/

lemma contDiff_infty_lowestLevelState (e B : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (lowestLevelState e B j)) := by
  have hX : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hY : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      ((Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))
  exact ((hX.add (contDiff_const.mul hY)).pow j).mul hG

/-- The symmetric-gauge states `z^j e^{−|z|²/(4ℓ²)}` lie in the lowest smooth eigenspace. -/
theorem lowestLevelState_mem_landauLevelSpace (hCharge : 0 < e) (hField : 0 < B) (j : ℕ) :
    lowestLevelState e B j ∈ landauLevelSpace (1 / 2) m e B 0 := by
  refine mem_landauLevelSpace.2 ⟨contDiff_infty_lowestLevelState e B j, ?_⟩
  funext x y
  exact magneticHamiltonian_lowestLevelState m e B hCharge hField j x y

/-- **Infinite degeneracy of every level (symmetric gauge).** Each smooth Landau eigenspace
`𝓛ₙ` has infinite dimension. -/
theorem aleph0_le_rank_landauLevelSpace (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) : Cardinal.aleph0 ≤ Module.rank ℂ (landauLevelSpace (1 / 2) m e B n) := by
  rw [rank_landauLevelSpace hMass hCharge hField n]
  have hInd : LinearIndependent ℂ (fun j : ℕ => (⟨lowestLevelState e B j,
      lowestLevelState_mem_landauLevelSpace hCharge hField j⟩ :
        landauLevelSpace (1 / 2) m e B 0)) :=
    LinearIndependent.of_comp (landauLevelSpace (1 / 2) m e B 0).subtype
      (lowestLevelState_linearIndependent e B)
  exact hInd.aleph0_le_rank

end Coelestis.AdvancedQuantum
