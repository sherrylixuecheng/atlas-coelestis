import CoelestisStatements.AdvancedQuantum.LandauLevels

/-!
# QA-19 (toward) · Ladder isomorphisms between the smooth Landau eigenspaces (statement)

**Theory.** For a spinless charged particle in a uniform magnetic field the ladder operators
`a`, `a†` built from the kinetic momenta move between neighbouring Landau levels, and
`a a† = n + 1`, `a† a = n` on level `n`. Hence all Landau levels are isomorphic as vector spaces:
every level has the same multiplicity as the lowest one (Fock 1928, Landau 1930).

**Setting.** QA-37's pointwise operators (`CoelestisStatements.AdvancedQuantum.LandauLevels`):
wave functions `ψ : ℝ → ℝ → ℂ`, vector potential `A = (−α B y, (1 − α) B x)` for any real `α`
(`α = 0` Landau gauge, `α = 1/2` symmetric gauge), `Πₓ = −iħ∂ₓ + αeBy`,
`Π_y = −iħ∂_y − (1 − α)eBx`, `H = (Πₓ² + Π_y²)/(2m)`, `a = (Πₓ + iΠ_y)/√(2ħeB)`,
`a† = (Πₓ − iΠ_y)/√(2ħeB)`, Landau energies `ħω_c(n + 1/2)`, `ω_c = eB/m`.
`smoothWave` is the space of `C^∞` wave functions (`ContDiff ℝ ∞` of the uncurried function on
`ℝ × ℝ`). `landauLevelSpace α m e B n` is the span of the `C^∞` solutions of
`H ψ = ħω_c(n + 1/2) ψ` (pointwise, as functions); `mem_landauLevelSpace` states that this set
is already a subspace, so `landauLevelSpace` is exactly the smooth eigenspace `𝓛ₙ`.

**Assumptions** (explicit hypotheses). `hMass : 0 < m`, `hCharge : 0 < e`, `hField : 0 < B`
where used; `C²` or `C^∞` regularity as stated.

**Results.**
* `contDiff_ladderLower`, `contDiff_ladderRaise`: `a`, `a†` map `C^∞` functions to `C^∞`
  functions; `ladderLower_add`, `ladderRaise_add`, `ladderLower_smul`, `ladderRaise_smul`: they are
  additive on `C²` functions and homogeneous; `exists_ladderLower_linearMap`,
  `exists_ladderRaise_linearMap`: they are `ℂ`-linear operators on `smoothWave`.
* `mem_landauLevelSpace`: `𝓛ₙ` is exactly the set of `C^∞` solutions of the level-`n` equation;
  `mem_landauLevelSpace_iff_number`: equivalently `a†a ψ = n ψ`.
* `ladderRaise_mem_landauLevelSpace`: `a† 𝓛ₙ ⊆ 𝓛ₙ₊₁`; `ladderLower_mem_landauLevelSpace`:
  `a 𝓛ₙ₊₁ ⊆ 𝓛ₙ`; `ladderLower_ladderRaise_of_mem`: `a a† = n + 1` on `𝓛ₙ`;
  `ladderRaise_ladderLower_of_mem`: `a† a = n` on `𝓛ₙ`.
* `landauLevelSpace_equiv_lowest`: for every gauge and every `n` there is a linear isomorphism
  `𝓛₀ ≃ 𝓛ₙ` whose forward map is `(a†)ⁿ`; `rank_landauLevelSpace`: all `𝓛ₙ` have the
  dimension of `𝓛₀`.
* `lowestLevelState_mem_landauLevelSpace`, `aleph0_le_rank_landauLevelSpace` (symmetric gauge):
  `𝓛₀` contains the states `z^j e^{−|z|²/(4ℓ²)}`, so every `𝓛ₙ` is infinite-dimensional.

**Not covered.** The eigenspaces are spaces of smooth functions without any `L²` condition, so
these are not the `L²` multiplicities. Magnetic translations are not defined in QA-37, so the
restriction of the isomorphisms to magnetic-periodic subspaces (equal multiplicity per level on
a torus) is not treated; neither is the torus count `N = flux`, completeness of the spectrum in
`L²(ℝ²)` or self-adjointness of `H`. These remain QA-19.

Catalogue: toward QA-19 (builds on QA-37). This file is a statement only: the proofs are `sorry`
and it is never part of the default build. The proofs live in
`Coelestis/AdvancedQuantum/LandauLevelLadderEquiv.lean` under the same names.
-/

open Complex Constants
open scoped ContDiff

namespace Coelestis.AdvancedQuantum

section Ladder

lemma hasDerivAt_sliceX {G : ℝ × ℝ → ℂ} {G' : ℝ × ℝ →L[ℝ] ℂ} {x y : ℝ}
    (hG : HasFDerivAt G G' (x, y)) : HasDerivAt (fun x' => G (x', y)) (G' (1, 0)) x := by
  have hLine : HasDerivAt (fun x' : ℝ => ((x', y) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hG.comp_hasDerivAt x hLine

lemma hasDerivAt_sliceY {G : ℝ × ℝ → ℂ} {G' : ℝ × ℝ →L[ℝ] ℂ} {x y : ℝ}
    (hG : HasFDerivAt G G' (x, y)) : HasDerivAt (fun y' => G (x, y')) (G' (0, 1)) y := by
  have hLine : HasDerivAt (fun y' : ℝ => ((x, y') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hG.comp_hasDerivAt y hLine

lemma kineticX_apply_of_hasDerivAt {α e B : ℝ} {g : ℝ → ℝ → ℂ} {x y : ℝ} {g' : ℂ}
    (hg : HasDerivAt (fun x' => g x' y) g' x) :
    kineticX α e B g x y = -(I * (ℏ : ℝ)) * g' + ((α * e * B * y : ℝ) : ℂ) * g x y := by
  simp [kineticX, partialX, hg.deriv]

lemma kineticY_apply_of_hasDerivAt {α e B : ℝ} {g : ℝ → ℝ → ℂ} {x y : ℝ} {g' : ℂ}
    (hg : HasDerivAt (fun y' => g x y') g' y) :
    kineticY α e B g x y = -(I * (ℏ : ℝ)) * g' - (((1 - α) * e * B * x : ℝ) : ℂ) * g x y := by
  simp [kineticY, partialY, hg.deriv]

variable {ψ : ℝ → ℝ → ℂ}

lemma hasFDerivAt_uncurry (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (p : ℝ × ℝ) :
    HasFDerivAt (Function.uncurry ψ) (fderiv ℝ (Function.uncurry ψ) p) p :=
  ((hψ.differentiable (by norm_num)) p).hasFDerivAt

lemma kineticX_apply (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    kineticX α e B ψ x y =
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) (x, y) (1, 0) + ((α * e * B * y : ℝ) : ℂ) * ψ x y :=
  kineticX_apply_of_hasDerivAt (hasDerivAt_sliceX (hasFDerivAt_uncurry hψ (x, y)))

lemma kineticY_apply (α e B : ℝ) (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    kineticY α e B ψ x y =
      -(I * (ℏ : ℝ)) * fderiv ℝ (Function.uncurry ψ) (x, y) (0, 1) - (((1 - α) * e * B * x : ℝ) : ℂ) * ψ x y :=
  kineticY_apply_of_hasDerivAt (hasDerivAt_sliceY (hasFDerivAt_uncurry hψ (x, y)))

end Ladder

section Smooth

variable {α e B : ℝ} {ψ φ : ℝ → ℝ → ℂ}

lemma landauLadder_contDiff_two (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ 2 (Function.uncurry ψ) :=
  hψ.of_le (WithTop.coe_le_coe.2 le_top)

/-- **`a` preserves smoothness.** -/
theorem contDiff_ladderLower (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (ladderLower α e B ψ)) :=
  sorry

/-- **`a†` preserves smoothness.** -/
theorem contDiff_ladderRaise (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (ladderRaise α e B ψ)) :=
  sorry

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
  sorry

lemma ladderRaise_add (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) :
    ladderRaise α e B (ψ + φ) = ladderRaise α e B ψ + ladderRaise α e B φ := by
  funext x y
  simp only [ladderRaise, kineticX_add hψ hφ, kineticY_add hψ hφ, Pi.add_apply]
  ring

lemma ladderLower_smul (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    ladderLower α e B (c • ψ) = c • ladderLower α e B ψ := by
  sorry

lemma ladderRaise_smul (c : ℂ) (ψ : ℝ → ℝ → ℂ) :
    ladderRaise α e B (c • ψ) = c • ladderRaise α e B ψ := by
  funext x y
  simp only [ladderRaise, kineticX_smul, kineticY_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Proof auxiliary · Horizontal kinetic momentum preserves smoothness. -/
theorem contDiff_kineticX (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (kineticX α e B ψ)) := by
  sorry

/-- Proof auxiliary · Vertical kinetic momentum preserves smoothness. -/
theorem contDiff_kineticY (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    ContDiff ℝ ∞ (Function.uncurry (kineticY α e B ψ)) := by
  sorry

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

/-- **`a` is a linear operator on `C^∞` wave functions.** -/
theorem exists_ladderLower_linearMap (α e B : ℝ) :
    ∃ L : smoothWave →ₗ[ℂ] smoothWave, ∀ ψ, (L ψ : ℝ → ℝ → ℂ) = ladderLower α e B ψ :=
  sorry

/-- **`a†` is a linear operator on `C^∞` wave functions.** -/
theorem exists_ladderRaise_linearMap (α e B : ℝ) :
    ∃ L : smoothWave →ₗ[ℂ] smoothWave, ∀ ψ, (L ψ : ℝ → ℝ → ℂ) = ladderRaise α e B ψ :=
  sorry

/-! ## Smooth Landau eigenspaces -/

/-- The `n`-th smooth Landau eigenspace
`𝓛ₙ = {ψ ∈ C^∞(ℝ²) | H ψ = ħω_c(n + 1/2) ψ}` in the gauge `A = (−α B y, (1 − α) B x)`, written as
the span of that set; `mem_landauLevelSpace` shows the set is already a subspace. -/
noncomputable def landauLevelSpace (α m e B : ℝ) (n : ℕ) : Submodule ℂ (ℝ → ℝ → ℂ) :=
  Submodule.span ℂ {ψ | ContDiff ℝ ∞ (Function.uncurry ψ) ∧
    magneticHamiltonian α m e B ψ = (landauLevel m e B n : ℂ) • ψ}

variable {α m e B : ℝ}

/-- **The smooth eigenspace.** `𝓛ₙ` consists exactly of the `C^∞` solutions of
`H ψ = ħω_c(n + 1/2) ψ`. -/
theorem mem_landauLevelSpace {n : ℕ} {ψ : ℝ → ℝ → ℂ} :
    ψ ∈ landauLevelSpace α m e B n ↔ ContDiff ℝ ∞ (Function.uncurry ψ) ∧
      magneticHamiltonian α m e B ψ = (landauLevel m e B n : ℂ) • ψ := by
  sorry

/-- Membership in `𝓛ₙ` through the number operator. -/
theorem mem_landauLevelSpace_iff_number (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) {ψ : ℝ → ℝ → ℂ} :
    ψ ∈ landauLevelSpace α m e B n ↔ ContDiff ℝ ∞ (Function.uncurry ψ) ∧
      ladderRaise α e B (ladderLower α e B ψ) = (n : ℂ) • ψ := by
  sorry

/-- **`a a† = n + 1` on level `n`.** -/
theorem ladderLower_ladderRaise_of_mem (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {n : ℕ} {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ landauLevelSpace α m e B n) :
    ladderLower α e B (ladderRaise α e B ψ) = ((n + 1 : ℕ) : ℂ) • ψ := by
  sorry

/-- **`a† a = n` on level `n`.** -/
theorem ladderRaise_ladderLower_of_mem (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {n : ℕ} {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ landauLevelSpace α m e B n) :
    ladderRaise α e B (ladderLower α e B ψ) = (n : ℂ) • ψ :=
  sorry

/-- **Raising.** `a†` maps level `n` into level `n + 1`. -/
theorem ladderRaise_mem_landauLevelSpace (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {n : ℕ} {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ landauLevelSpace α m e B n) :
    ladderRaise α e B ψ ∈ landauLevelSpace α m e B (n + 1) := by
  sorry

/-- **Lowering.** `a` maps level `n + 1` into level `n`. -/
theorem ladderLower_mem_landauLevelSpace (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {n : ℕ} {ψ : ℝ → ℝ → ℂ} (hψ : ψ ∈ landauLevelSpace α m e B (n + 1)) :
    ladderLower α e B ψ ∈ landauLevelSpace α m e B n := by
  sorry

/-- **All smooth Landau eigenspaces are isomorphic.** For every gauge `α`, `e, B, m > 0` and every
`n`, the level-`n` eigenspace is linearly isomorphic to the lowest one, via `(a†)ⁿ`. -/
theorem landauLevelSpace_equiv_lowest (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) : ∃ T : landauLevelSpace α m e B 0 ≃ₗ[ℂ] landauLevelSpace α m e B n,
      ∀ ψ, (T ψ : ℝ → ℝ → ℂ) = (ladderRaise α e B)^[n] ψ :=
  sorry

/-- **Equal multiplicity of all levels.** Every smooth Landau eigenspace has the dimension of the
lowest one. -/
theorem rank_landauLevelSpace (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B) (n : ℕ) :
    Module.rank ℂ (landauLevelSpace α m e B n) = Module.rank ℂ (landauLevelSpace α m e B 0) :=
  sorry

/-- The symmetric-gauge states `z^j e^{−|z|²/(4ℓ²)}` lie in the lowest smooth eigenspace. -/
theorem lowestLevelState_mem_landauLevelSpace (hCharge : 0 < e) (hField : 0 < B) (j : ℕ) :
    lowestLevelState e B j ∈ landauLevelSpace (1 / 2) m e B 0 := by
  sorry

/-- **Infinite degeneracy of every level (symmetric gauge).** Each smooth Landau eigenspace
`𝓛ₙ` has infinite dimension. -/
theorem aleph0_le_rank_landauLevelSpace (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) : Cardinal.aleph0 ≤ Module.rank ℂ (landauLevelSpace (1 / 2) m e B n) := by
  sorry

/-- Smooth Landau Hamiltonian eigenstates and oscillator number eigenstates coincide. -/
theorem magneticHamiltonian_eq_iff_number (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    {ψ : ℝ → ℝ → ℂ} (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) (n : ℕ) :
    magneticHamiltonian α m e B ψ = (landauLevel m e B n : ℂ) • ψ ↔
      ladderRaise α e B (ladderLower α e B ψ) = (n : ℂ) • ψ := by
  sorry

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

/-- Formalization result · The lowest-to-level Landau isomorphism acts by iterated raising. -/
theorem landauLevelEquivLowest_apply (hMass : 0 < m) (hCharge : 0 < e) (hField : 0 < B)
    (n : ℕ) (ψ : landauLevelSpace α m e B 0) :
    (landauLevelEquivLowest hMass hCharge hField n ψ : ℝ → ℝ → ℂ) =
      (ladderRaise α e B)^[n] ψ := by
  sorry

end Coelestis.AdvancedQuantum
