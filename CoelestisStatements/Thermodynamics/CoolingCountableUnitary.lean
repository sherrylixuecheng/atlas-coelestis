import CoelestisStatements.Thermodynamics.CoolingCountableWeight
/-!
# TH-35 · Unitarity of `U = ∫ A_t ⊗ T_t dν(t)` on `ℓ²(system × countable bath) ⊗ L²(ℝ)`

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
The protocol of the paper is `U = ∫ dx A_x ⊗ e^{ixΠ}` on system ⊗ bath ⊗ weight, commuting with
weight translations (arXiv v4 eq. (6), Suppl. eq. (68)), with momentum blocks `u_k` (Suppl. eqs.
(72)–(73)); the bath may be infinite-dimensional with finitely many levels below each energy
(Suppl. §I.2, eq. (26)). Round 18 proved `U unitary ⇔ u_ξ unitary for every ξ` for a finite index
set; round 21 used "every `u_ξ` is unitary on `ℓ²(σ × ι)`" as the hypothesis for a countable bath.

**Setting.** A countable index set `Y` (system × bath levels); the Hilbert space
`ℓ²(Y; L²(ℝ)) = lp (fun _ : Y => MoWeightL2) 2` (`= ℓ²(Y) ⊗ L²(ℝ)`); a displacement measure `ν`
(s-finite) and a matrix family `A_t` on `Y` with `ν`-integrable entries. An operator `U` on
`ℓ²(Y; L²(ℝ))` *is the protocol* `∫ A_t ⊗ T_t dν(t)` when on every elementary tensor
`U(e_x ⊗ ψ)_y = ∫ A_t(y,x) T_t ψ dν(t)` (`hU`). A bounded operator is fixed by these values, since
the finitely supported vectors are dense.

**Results.**
* `mo_meas_symbol_hasSum_ae`: if `φ ↦ (∫ a_y(t) T_t φ dν)_y` multiplies `Σ_y ‖·‖²` by `C`, then
  `Σ_y |â_y(ξ)|² = C` for almost every `ξ` (test with `𝓕φ = 1_s` for every set `s` of finite
  measure; monotone convergence; uniqueness of densities).
* `mo_meas_lp_isometry_orthonormal_ae`: `U` isometric ⇒ the columns of `u_ξ` are orthonormal in
  `ℓ²(Y)` for almost every `ξ` (norms from the lemma above; cross terms by polarisation with
  `e_x ⊗ φ + c e_{x'} ⊗ φ`, `c ∈ {1, i}`).
* `mo_meas_lp_adjoint_single`: for unitary `U`, `U†(e_y ⊗ φ)_x = ∫ conj(A_{−s}(y,x)) T_s φ d(ν∘neg)`,
  so the rows of `u_ξ` are orthonormal for almost every `ξ` (`mo_meas_lp_unitary_symbol_ae`).
* `mo_meas_lp_unitary_symbol_unitary_ae`: `U` unitary ⇒ for almost every `ξ`, `u_ξ` is the matrix of
  a unitary operator on `ℓ²(Y)`.
* `mo_meas_lp_unitary_of_symbol_ae`: conversely, if `u_ξ` is the matrix of a unitary on `ℓ²(Y)` for
  almost every `ξ`, then there is a unitary `U` on `ℓ²(Y; L²(ℝ))` that is the protocol.
* `mo_meas_lp_unitary_iff`: the equivalence (`U` unitary ⇔ `u_ξ` unitary for a.e. `ξ`).
* The floor, the `T'` bound and the eq. (14) time law of round 21 with unitarity stated on `U`
  itself (`mo_meas_lp_countable_excited_population_floor`, `…_final_temperature_lower_bound`,
  `…_power_entropy_eventual_time_bound`, `…_radiation_eventual_time_bound`).
* **Coherent initial system states** (round 8's argument for the countable bath). For a system
  matrix `M`, `moMeasCohPop` is the population of `y` after `U` and the partial trace over the
  weight for the input `M ⊗ |b⟩⟨b| ⊗ |ψ⟩⟨ψ|`, and `moMeasFinalExcitedCohI` sums it against the bath
  Gibbs weights and the weight mixture: the final excited population of `U (ρ_S ⊗ γ_B ⊗ ρ_W) U†`
  with the partial trace over `ℓ²(bath)` and `L²(ℝ)`. For diagonal `M` it is round 20/21's
  `moFinalExcitedI` (`mo_meas_coh_final_diagonal`). With `λ_min • 1 ≤ ρ_S` (Loewner) the floor,
  the `T'` bound and the eq. (14) time law hold (`mo_meas_lp_coherent_excited_population_floor`,
  `mo_meas_lp_coherent_final_temperature_lower_bound`,
  `mo_meas_lp_coherent_radiation_eventual_time_bound`). Proof: Gram positivity
  `Re Σ R_{ss'} ⟨w_{s'}, w_s⟩ ≥ 0` for `R = ρ_S − λ_min 1 ⪰ 0` (`mo_coh_gram_nonneg`), the bound
  `≤ (Σ|ρ_{ss'}|) Σ_s ‖w_s‖²` for summability (`mo_coh_gram_le`), and monotone comparison of the
  three sums (weight, bath, final level) with round 20's diagonal output for populations `λ_min`.

**Almost every ξ, not every ξ.** For a finite index set `ξ ↦ u_ξ` is continuous, so round 18 gets
every `ξ`. For an infinite index set the column norm `Σ_y |u_ξ(y,x)|²` is only lower
semicontinuous; it can equal `1` off a null set and be smaller on it while `U` is unitary (see
the round-22 report). So the countable-bath equivalence is stated almost everywhere.

**Proof sketch for the converse.** For each `x`, `ψ ↦ (∫ A_t(y,x) T_t ψ dν)_y` is a linear isometry
`L²(ℝ) → ℓ²(Y; L²(ℝ))` (Fourier side: `Σ_y ∫ conj(𝓕ψ) 𝓕φ conj(u(y,x)) u(y,x') dξ`, dominated
convergence, orthonormal columns), and different `x` have orthogonal ranges; Mathlib's
`OrthogonalFamily.linearIsometry` assembles them into an isometry `T`. The same construction for
the reflected adjoint protocol gives `S`, and `⟨T e_x ⊗ a, e_y ⊗ b⟩ = ⟨e_x ⊗ a, S e_y ⊗ b⟩` on
elementary tensors extends by density, so `T S = 1` and `T` is onto
(`mo_lp_surjective_of_adjoint`).

Retained (as in round 21): finite system, bath with summable Gibbs weights, support-form work cap,
infinite-rank weight state, bath bridges and access laws as premises. The system state may now be
coherent (`λ_min • 1 ≤ ρ_S`). Catalogue: TH-35 (proposals TH-35.51–TH-35.57 in
`B-TH35/catalog-draft.toml`). The proofs are our own.
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped ENNReal FourierTransform
namespace Coelestis.Thermodynamics

section CountableUnitary

/-! ### Real sums from `ℝ≥0∞` sums, and an almost-everywhere probability average -/

/-- `if x = x then a else b = a` (stated once to avoid the deprecated `if_pos`). -/
theorem mo_ite_self {Y : Type*} [DecidableEq Y] (x : Y) (a b : ℂ) :
    (if x = x then a else b) = a := by simp

theorem mo_hasSum_of_ennreal_tsum {Y : Type*} (f : Y → ℝ) (c : ℝ) (hf : ∀ y, 0 ≤ f y)
    (hc : 0 ≤ c) (h : ∑' y, ENNReal.ofReal (f y) = ENNReal.ofReal c) : HasSum f c := by
  sorry

/-- `Σ_y ∫ f g_y = C ∫ f` when `Σ_y g_y = C` almost everywhere (monotone convergence). -/
theorem mo_hasSum_integral_of_ae_hasSum {Y : Type*} [Countable Y] (f : ℝ → ℝ) (g : Y → ℝ → ℝ)
    (C : ℝ) (hf : Integrable f) (hf0 : ∀ ξ, 0 ≤ f ξ) (hg0 : ∀ y ξ, 0 ≤ g y ξ) (hC : 0 ≤ C)
    (hgc : ∀ y, Continuous (g y)) (hg : ∀ᵐ ξ, HasSum (fun y => g y ξ) C) :
    HasSum (fun y => ∫ ξ, f ξ * g y ξ) (C * ∫ ξ, f ξ) := by
  sorry

/-! ### From an isometric family of coefficients to its symbols -/

/-- **Symbols of an isometric family, almost everywhere.** If the map
`φ ↦ (∫ a_y(t) T_t φ dν(t))_y` multiplies `Σ_y ‖·‖²` by `C ≥ 0` for every `φ ∈ L²(ℝ)`, then
`Σ_y |â_y(ξ)|² = C` for almost every `ξ`. -/
theorem mo_meas_symbol_hasSum_ae {Y : Type*} [Countable Y] (ν : Measure ℝ) [SFinite ν]
    (a : Y → ℝ → ℂ) (ha : ∀ y, Integrable (a y) ν) {C : ℝ} (hC : 0 ≤ C)
    (hIso : ∀ φ : MoWeightL2, HasSum (fun y => ‖moMeasApply ν (a y) φ‖ ^ 2) (C * ‖φ‖ ^ 2)) :
    ∀ᵐ ξ, HasSum (fun y => ‖moMeasSymbol ν (a y) ξ‖ ^ 2) C := by
  sorry

/-! ### Linearity of the protocol entries -/

theorem mo_meas_apply_add_smul (ν : Measure ℝ) (a b : ℝ → ℂ) (ha : Integrable a ν)
    (hb : Integrable b ν) (c : ℂ) (φ : MoWeightL2) :
    moMeasApply ν (fun t => a t + c * b t) φ = moMeasApply ν a φ + c • moMeasApply ν b φ := by
  sorry

theorem mo_meas_symbol_add_smul (ν : Measure ℝ) (a b : ℝ → ℂ) (ha : Integrable a ν)
    (hb : Integrable b ν) (c : ℂ) (ξ : ℝ) :
    moMeasSymbol ν (fun t => a t + c * b t) ξ = moMeasSymbol ν a ξ + c * moMeasSymbol ν b ξ := by
  sorry

theorem mo_meas_apply_add_state (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν)
    (ψ φ : MoWeightL2) : moMeasApply ν a (ψ + φ) = moMeasApply ν a ψ + moMeasApply ν a φ := by
  sorry

theorem mo_meas_apply_smul_state (ν : Measure ℝ) (a : ℝ → ℂ) (c : ℂ) (ψ : MoWeightL2) :
    moMeasApply ν a (c • ψ) = c • moMeasApply ν a ψ := by
  sorry

/-! ### `ℓ²` helpers -/

theorem mo_lp_hasSum_norm_sq {Y E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : Y => E) 2) : HasSum (fun y => ‖f y‖ ^ 2) (‖f‖ ^ 2) := by
  sorry

theorem mo_hasSum_norm_sq_of_star {Y : Type*} (f : Y → ℂ)
    (h : HasSum (fun y => star (f y) * f y) 1) : HasSum (fun y => ‖f y‖ ^ 2) 1 := by
  sorry

theorem mo_hasSum_star_of_norm_sq {Y : Type*} (f : Y → ℂ)
    (h : HasSum (fun y => ‖f y‖ ^ 2) 1) : HasSum (fun y => star (f y) * f y) 1 := by
  sorry

/-- Polarisation for square-summable sequences: unit norms and `‖u + v‖² = ‖u + i v‖² = 2` give
`Σ_y conj(u_y) v_y = 0`. -/
theorem mo_hasSum_inner_of_polar {Y : Type*} (u v : Y → ℂ)
    (hu : HasSum (fun y => ‖u y‖ ^ 2) 1) (hv : HasSum (fun y => ‖v y‖ ^ 2) 1)
    (h1 : HasSum (fun y => ‖u y + 1 * v y‖ ^ 2) 2)
    (hI : HasSum (fun y => ‖u y + Complex.I * v y‖ ^ 2) 2) :
    HasSum (fun y => star (u y) * v y) 0 := by
  sorry

/-- Two continuous linear functionals on `ℓ²(Y; G)` that agree on every `e_y ⊗ g` are equal. -/
theorem mo_lp_clm_ext {Y G : Type*} [DecidableEq Y] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f₁ f₂ : lp (fun _ : Y => G) 2 →L[ℂ] ℂ)
    (h : ∀ y g, f₁ (lp.single 2 y g) = f₂ (lp.single 2 y g)) : f₁ = f₂ := by
  sorry

/-- **Onto from an isometric adjoint.** If two isometries `T, S` of `ℓ²(Y; G)` satisfy
`⟨T(e_x ⊗ a), e_y ⊗ b⟩ = ⟨e_x ⊗ a, S(e_y ⊗ b)⟩` on elementary tensors, then `T S = 1`, so `T` is onto. -/
theorem mo_lp_surjective_of_adjoint {Y G : Type*} [DecidableEq Y] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] (T S : lp (fun _ : Y => G) 2 →ₗᵢ[ℂ] lp (fun _ : Y => G) 2)
    (h : ∀ x y (a b : G), inner ℂ (T (lp.single 2 x a)) (lp.single 2 y b) =
      inner ℂ (lp.single 2 x a) (S (lp.single 2 y b))) :
    Function.Surjective T := by
  sorry

/-- Pythagoras for two elementary tensors on different sites. -/
theorem mo_lp_single_add_norm_sq {Y G : Type*} [DecidableEq Y] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] {x x' : Y} (hxx : x ≠ x') (φ : G) (c : ℂ) (hc : ‖c‖ = 1) :
    ‖(lp.single 2 x φ + c • lp.single 2 x' φ : lp (fun _ : Y => G) 2)‖ ^ 2 = 2 * ‖φ‖ ^ 2 := by
  sorry

/-! ### `U` isometric or unitary ⇒ the symbols -/

variable {Y : Type*} [Countable Y] [DecidableEq Y]

/-- **`U` isometric ⇒ orthonormal columns of `u_ξ` for almost every `ξ`.** If an isometry `U` of
`ℓ²(Y; L²(ℝ))` is the protocol `∫ A_t ⊗ T_t dν(t)` on elementary tensors, then for almost every
`ξ` and all `x, x'`: `Σ_y conj(u_ξ(y,x)) u_ξ(y,x') = δ_{xx'}`. -/
theorem mo_meas_lp_isometry_orthonormal_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 →ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) :
    ∀ᵐ ξ, ∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0) := by
  sorry

omit [Countable Y] in
/-- **Adjoint on elementary tensors.** For a unitary `U` that is the protocol,
`U†(e_y ⊗ φ)_x = ∫ conj(A_{−s}(y,x)) T_s φ d(ν∘neg)(s)` (round 18's adjoint protocol). -/
theorem mo_meas_lp_adjoint_single (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ)
    (y : Y) (φ : MoWeightL2) (x : Y) :
    U.symm (lp.single 2 y φ) x = moMeasApply (moMeasRefl ν) (fun s => moMeasAdjMat A s x y) φ := by
  sorry

omit [Countable Y] [DecidableEq Y] in
/-- The reflected adjoint protocol has symbol `conj(u_ξ(y,x))` at `(x, y)`. -/
theorem mo_meas_adj_symbol (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ) (ξ : ℝ) (x y : Y) :
    moMeasSymbol (moMeasRefl ν) (fun s => moMeasAdjMat A s x y) ξ =
      star (moMeasSymbol ν (fun t => A t y x) ξ) := by
  sorry

/-- **`U` unitary ⇒ orthonormal columns and rows of `u_ξ` for almost every `ξ`.** -/
theorem mo_meas_lp_unitary_orthonormal_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) :
    ∀ᵐ ξ, (∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0)) ∧
      (∀ y y', HasSum (fun x => moMeasSymbol ν (fun t => A t y x) ξ *
        star (moMeasSymbol ν (fun t => A t y' x) ξ)) (if y = y' then 1 else 0)) := by
  sorry

/-- **`U` unitary ⇒ `|u_ξ|²` doubly stochastic for almost every `ξ`.** -/
theorem mo_meas_lp_unitary_symbol_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) :
    ∀ᵐ ξ, (∀ x, HasSum (fun y => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1) ∧
      (∀ y, HasSum (fun x => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1) := by
  sorry

/-! ### Matrices with orthonormal columns and rows are unitaries of `ℓ²(Y)` -/

omit [Countable Y] in
/-- A matrix `m` on a countable set whose columns and rows are orthonormal is the matrix of a
unitary operator on `ℓ²(Y)`. -/
theorem mo_lp_unitary_of_orthonormal (m : Y → Y → ℂ)
    (hcol : ∀ x x', HasSum (fun y => star (m y x) * m y x') (if x = x' then 1 else 0))
    (hrow : ∀ y y', HasSum (fun x => m y x * star (m y' x)) (if y = y' then 1 else 0)) :
    ∃ v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = m y x := by
  sorry

omit [Countable Y] in
/-- The matrix of a unitary on `ℓ²(Y)` has orthonormal columns and rows. -/
theorem mo_lp_orthonormal_of_unitary (v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2) :
    (∀ x x', HasSum (fun y => star (v (lp.single 2 x 1) y) * v (lp.single 2 x' 1) y)
      (if x = x' then 1 else 0)) ∧
    (∀ y y', HasSum (fun x => v (lp.single 2 x 1) y * star (v (lp.single 2 x 1) y'))
      (if y = y' then 1 else 0)) := by
  sorry

/-- **`U` unitary ⇒ `u_ξ` unitary on `ℓ²(Y)` for almost every `ξ`.** -/
theorem mo_meas_lp_unitary_symbol_unitary_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2)
    (hU : ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) :
    ∀ᵐ ξ, ∃ v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol ν (fun t => A t y x) ξ := by
  sorry

/-! ### The converse: unitary symbols ⇒ a unitary protocol on `ℓ²(Y; L²(ℝ))` -/

/-- Fourier-side cross terms: with orthonormal columns of `u_ξ` for almost every `ξ`,
`Σ_y ⟨(U(e_x ⊗ ψ))_y, (U(e_{x'} ⊗ φ))_y⟩ = δ_{xx'} ⟨ψ, φ⟩`. -/
theorem mo_meas_cross_hasSum (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hON : ∀ᵐ ξ, ∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0))
    (x x' : Y) (ψ φ : MoWeightL2) :
    HasSum (fun y => inner ℂ (moMeasApply ν (fun t => A t y x) ψ)
      (moMeasApply ν (fun t => A t y x') φ)) ((if x = x' then 1 else 0) * inner ℂ ψ φ) := by
  sorry

/-- **Isometry from orthonormal symbol columns.** If the columns of `u_ξ` are orthonormal for
almost every `ξ`, there is an isometry of `ℓ²(Y; L²(ℝ))` that is the protocol. -/
theorem mo_meas_lp_isometry_of_orthonormal_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hON : ∀ᵐ ξ, ∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0)) :
    ∃ U : lp (fun _ : Y => MoWeightL2) 2 →ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2,
      ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ := by
  sorry

/-- **Converse: unitary symbols ⇒ unitary protocol.** If for almost every `ξ` the symbol `u_ξ` is
the matrix of a unitary on `ℓ²(Y)`, then there is a unitary of `ℓ²(Y; L²(ℝ))` that is the
protocol `∫ A_t ⊗ T_t dν(t)`. -/
theorem mo_meas_lp_unitary_of_symbol_ae (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hv : ∀ᵐ ξ, ∃ v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol ν (fun t => A t y x) ξ) :
    ∃ U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2,
      ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ := by
  sorry

/-- **The `ℓ²` version of `mo_meas_unitary_iff`** (countable index set): the protocol `∫ A_t ⊗ T_t dν(t)` is
realised by a unitary of `ℓ²(Y; L²(ℝ))` exactly when `u_ξ` is the matrix of a unitary on `ℓ²(Y)`
for almost every `ξ`. -/
theorem mo_meas_lp_unitary_iff (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) :
    (∃ U : lp (fun _ : Y => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2,
      ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) ↔
    ∀ᵐ ξ, ∃ v : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2,
      ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol ν (fun t => A t y x) ξ := by
  sorry

/-- **Isometric version**: the protocol is realised by an isometry of `ℓ²(Y; L²(ℝ))` exactly when
the columns of `u_ξ` are orthonormal for almost every `ξ`. -/
theorem mo_meas_lp_isometry_iff (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) :
    (∃ U : lp (fun _ : Y => MoWeightL2) 2 →ₗᵢ[ℂ] lp (fun _ : Y => MoWeightL2) 2,
      ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) ↔
    ∀ᵐ ξ, ∀ x x', HasSum (fun y => star (moMeasSymbol ν (fun t => A t y x) ξ) *
      moMeasSymbol ν (fun t => A t y x') ξ) (if x = x' then 1 else 0) := by
  sorry

end CountableUnitary

/-! ### Round 21's floor and time law with unitarity stated on `U` -/

section CountableUnitaryTimeLaw

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ]

/-- The weight-averaged transition is doubly stochastic when `|u_ξ|²` is for almost every `ξ`. -/
theorem mo_meas_transition_doubly_stochastic_ae {Y K : Type*} [Countable Y] [Countable K]
    (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hsym : ∀ᵐ ξ, (∀ x, HasSum (fun y => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1) ∧
      (∀ y, HasSum (fun x => ‖moMeasSymbol ν (fun t => A t y x) ξ‖ ^ 2) 1))
    (p : K → ℝ) (ψ : K → MoWeightL2) (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1)
    (hψ : ∀ j, ‖ψ j‖ = 1) :
    (∀ y x, 0 ≤ moMeasTransitionI ν A p ψ y x) ∧
      (∀ y, HasSum (fun x => moMeasTransitionI ν A p ψ y x) 1) ∧
      (∀ x, HasSum (fun y => moMeasTransitionI ν A p ψ y x) 1) := by
  sorry

/-- **Counting floor with unitarity on `U` itself**: countable bath (finite `Z_B`), real-line weight
in an infinite-rank state, `U` a unitary of `ℓ²(σ × ι; L²(ℝ))` that is the protocol
`∫ A_t ⊗ T_t dν(t)`, work cap in support form, diagonal system state `lam ≥ lamMin`. -/
theorem mo_meas_lp_countable_excited_population_floor [Nonempty ι] [DecidableEq ι] {K : Type*}
    [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ) (lam : σ → ℝ)
    (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) {β J w X lamMin : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hlam : ∀ s, lamMin ≤ lam s) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloorI β E G lamMin J w X ≤
      moFinalExcitedI β lam E G (moMeasTransitionI ν A p ψ) := by
  sorry

/-- Final-temperature bound `T' ≥ Δ / log(d/(g L))` with unitarity on `U` itself. -/
theorem mo_meas_lp_countable_final_temperature_lower_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ)
    (lam : σ → ℝ) (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) {β Δ J w X lamMin T' : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T')
    (hlamMin : 0 ≤ lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moFinalExcitedI β lam E G (moMeasTransitionI ν A p ψ) = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloorI β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloorI β E G lamMin J w X)) ≤ T' := by
  sorry

/-- Eventual time law (general `ν`) with unitarity on `U` itself:
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^p) · t^{-(D+p)}`, `p = 1/(1-ν)`, for `t ≥ t₀`. -/
theorem mo_meas_lp_countable_power_entropy_eventual_time_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ)
    (lam : σ → ℝ) (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u' c V₀ u₀ : ℝ} (D : ℕ)
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν' (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν', A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moFinalExcitedI β lam E G (moMeasTransitionI ν' A p ψ) = moGibbsExcited ε G T')
    (hα : 0 < α) (hν0 : 0 < ν) (hν1 : ν < 1) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u')
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u' * t) (hJTime : J ≤ u' * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u' / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ (1 / (1 - ν))) *
      t ^ (-((D : ℝ) + 1 / (1 - ν))) ≤ T' := by
  sorry

/-- **Masanes–Oppenheim time law (arXiv v4 eq. (14) form) with unitarity on `U` itself**: radiation
bath `ν = D/(D+1)` with countably many levels and finite `Z_B`, weight `L²(ℝ)` in an infinite-rank
state, `U` a unitary of `ℓ²(σ × ι) ⊗ L²(ℝ)` that is the protocol `∫ A_t ⊗ T_t dν'(t)`, work cap `w`:
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}` for `t ≥ t₀`. -/
theorem mo_meas_lp_countable_radiation_eventual_time_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ)
    (lam : σ → ℝ) (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2)
    {β Δ J w lamMin T' α V ν κ E₀ t v u' c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin) (hlam : ∀ s, lamMin ≤ lam s)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν' (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν', A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moFinalExcitedI β lam E G (moMeasTransitionI ν' A p ψ) = moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u')
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u' * t) (hJTime : J ≤ u' * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u' / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  sorry

end CountableUnitaryTimeLaw

/-! ### Coherent initial system states with the countable bath (item (c), round-8 analogue) -/

section CountableCoherent

open scoped MatrixOrder ComplexOrder

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ]

/-- Population of `y` after `U` and the partial trace over the weight, for the input
`M ⊗ |b⟩⟨b| ⊗ |ψ⟩⟨ψ|` with a (possibly non-diagonal) system matrix `M`:
`Tr_W ⟨y| U (M ⊗ |b⟩⟨b| ⊗ |ψ⟩⟨ψ|) U† |y⟩ = Σ_{s,s'} M_{ss'} ⟨(U(e_{s'b} ⊗ ψ))_y, (U(e_{sb} ⊗ ψ))_y⟩`
with `(U(e_x ⊗ ψ))_y = ∫ A_t(y,x) T_t ψ dν(t)` (real part; it is real for Hermitian `M`). -/
noncomputable def moMeasCohPop (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (M : Matrix σ σ ℂ) (ψ : MoWeightL2) (b : ι) (y : σ × ι) : ℝ :=
  (∑ s, ∑ s', M s s' * inner ℂ (moMeasApply ν (fun t => A t y (s', b)) ψ)
    (moMeasApply ν (fun t => A t y (s, b)) ψ)).re

/-- Final system population outside `G` for the coherent input `ρ_S ⊗ γ_B ⊗ ρ_W`,
`γ_B = Σ_b e^{-βE_b}/Z_B |b⟩⟨b|`, `ρ_W = Σ_j p_j |ψ_j⟩⟨ψ_j|`: the partial trace over the bath
`ℓ²(ι)` and the weight `L²(ℝ)` of `U (ρ_S ⊗ γ_B ⊗ ρ_W) U†`, summed over excited `y`. -/
noncomputable def moMeasFinalExcitedCohI {K : Type*} (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    (M : Matrix σ σ ℂ) : ℝ :=
  ∑' y : σ × ι, if y.1 ∉ G then ∑' b, Real.exp (-β * E b) / moBathPartitionI β E *
    ∑' j, p j * moMeasCohPop ν A M (ψ j) b y else 0

omit [DecidableEq σ] in
/-- Gram positivity: `Re Σ_{s,s'} R_{ss'} ⟨w_{s'}, w_s⟩ ≥ 0` for positive semidefinite `R` and
vectors `w_s` of any complex inner product space. -/
theorem mo_coh_gram_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : Matrix σ σ ℂ} (hR : R.PosSemidef) (w : σ → H) :
    0 ≤ (∑ s, ∑ s', R s s' * inner ℂ (w s') (w s)).re := by
  sorry

omit [DecidableEq σ] in
/-- `Re Σ_{s,s'} M_{ss'} ⟨w_{s'}, w_s⟩ ≤ (Σ_{s,s'} |M_{ss'}|) Σ_s ‖w_s‖²`. -/
theorem mo_coh_gram_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Matrix σ σ ℂ) (w : σ → H) :
    (∑ s, ∑ s', M s s' * inner ℂ (w s') (w s)).re ≤
      (∑ s, ∑ s', ‖M s s'‖) * ∑ s, ‖w s‖ ^ 2 := by
  sorry

omit [DecidableEq σ] in
/-- The coherent population is linear in the system matrix. -/
theorem mo_coh_pop_sub (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (M N : Matrix σ σ ℂ) (ψ : MoWeightL2) (b : ι) (y : σ × ι) :
    moMeasCohPop ν A M ψ b y - moMeasCohPop ν A N ψ b y = moMeasCohPop ν A (M - N) ψ b y := by
  sorry

/-- **Consistency for a diagonal system matrix**: `M = diag(lam)` gives the incoherent populations
`Σ_s lam_s ‖(U(e_{sb} ⊗ ψ))_y‖²` of round 21. -/
theorem mo_coh_pop_diagonal (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (lam : σ → ℝ) (ψ : MoWeightL2) (b : ι) (y : σ × ι) :
    moMeasCohPop ν A (Matrix.diagonal fun s => (lam s : ℂ)) ψ b y =
      ∑ s, lam s * ‖moMeasApply ν (fun t => A t y (s, b)) ψ‖ ^ 2 := by
  sorry

/-- Fibre decomposition of a sum over `σ × ι` with `σ` finite. -/
theorem mo_hasSum_slices (F : σ × ι → ℝ) (hF : ∀ s, Summable fun b => F (s, b)) :
    HasSum F (∑ s, ∑' b, F (s, b)) := by
  sorry

/-- A probability-type distribution pushed through a column-stochastic kernel is summable. -/
theorem mo_summable_final_dist {Y : Type*} (q : Y → ℝ) (P : Y → Y → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hqS : Summable q) (hn : ∀ y x, 0 ≤ P y x) (hP1 : ∀ y x, P y x ≤ 1)
    (hcol : ∀ x, HasSum (fun y => P y x) 1) : Summable fun y => ∑' x, q x * P y x := by
  sorry

/-- The bath sum of the diagonal populations is round 20's final distribution:
`Σ_b g_b Σ_s lam_s P_{y,(s,b)} = Σ_x moInitialI(lam) x · P_{yx}`. -/
theorem mo_coh_bath_sum_eq (β : ℝ) (E : ι → ℝ) (P : σ × ι → σ × ι → ℝ) (lam : σ → ℝ)
    (y : σ × ι) (hSum : Summable fun b => Real.exp (-β * E b)) (hn : ∀ y x, 0 ≤ P y x)
    (hP1 : ∀ y x, P y x ≤ 1) :
    ∑' b, Real.exp (-β * E b) / moBathPartitionI β E * ∑ s, lam s * P y (s, b) =
      ∑' x, moInitialI β lam E x * P y x := by
  sorry

/-- **Consistency with round 21**: for a diagonal system matrix `diag(lam)` the coherent final
population is round 20/21's `moFinalExcitedI` with the weight-averaged transition `P`. -/
theorem mo_meas_coh_final_diagonal {K : Type*} (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    (P : σ × ι → σ × ι → ℝ) (lam : σ → ℝ) (hSum : Summable fun b => Real.exp (-β * E b))
    (hT : ∀ y x, HasSum (fun j => p j * ‖moMeasApply ν (fun t => A t y x) (ψ j)‖ ^ 2) (P y x))
    (hn : ∀ y x, 0 ≤ P y x) (hP1 : ∀ y x, P y x ≤ 1) :
    moMeasFinalExcitedCohI β E G ν A p ψ (Matrix.diagonal fun s => (lam s : ℂ)) =
      moFinalExcitedI β lam E G P := by
  sorry

/-- **Coherent states: the output dominates `λ_min` times the incoherent output.** If
`λ_min • 1 ≤ ρ_S` (Loewner) and the weight-averaged transition `P` is doubly stochastic with the
momentum-average form of `mo_meas_transition_hasSum`, then round 20's final excited population for the populations
`λ_min` is at most the coherent final excited population `Tr(P_exc U (ρ_S ⊗ γ_B ⊗ ρ_W) U†)`. -/
theorem mo_meas_coh_final_ge [Nonempty ι] {K : Type*} (β : ℝ) (E : ι → ℝ) (G : Finset σ)
    (ν : Measure ℝ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ) (p : K → ℝ) (ψ : K → MoWeightL2)
    (ρS : Matrix σ σ ℂ) (P : σ × ι → σ × ι → ℝ) {lamMin : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS) (hp : ∀ j, 0 ≤ p j)
    (hT : ∀ y x, HasSum (fun j => p j * ‖moMeasApply ν (fun t => A t y x) (ψ j)‖ ^ 2) (P y x))
    (hn : ∀ y x, 0 ≤ P y x) (hP1 : ∀ y x, P y x ≤ 1) (hcol : ∀ x, HasSum (fun y => P y x) 1) :
    moFinalExcitedI β (fun _ => lamMin) E G P ≤ moMeasFinalExcitedCohI β E G ν A p ψ ρS := by
  sorry

/-- **Counting floor for a coherent initial system state** (countable bath, real-line weight,
unitarity on `U`): with `λ_min • 1 ≤ ρ_S` in the Loewner order, the final excited population of
`U (ρ_S ⊗ γ_B ⊗ ρ_W) U†` is at least `λ_min e^{-βX}/Z_B (d I(X) − g I(X + J + w))`. -/
theorem mo_meas_lp_coherent_excited_population_floor [Nonempty ι] [DecidableEq ι] {K : Type*}
    [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) (ρS : Matrix σ σ ℂ) {β J w X lamMin : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J) :
    moExcitedFloorI β E G lamMin J w X ≤ moMeasFinalExcitedCohI β E G ν A p ψ ρS := by
  sorry

/-- Final-temperature bound `T' ≥ Δ / log(d/(g L))` for a coherent initial system state. -/
theorem mo_meas_lp_coherent_final_temperature_lower_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν : Measure ℝ) [SFinite ν] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) (ρS : Matrix σ σ ℂ) {β Δ J w X lamMin T' : ℝ}
    (hSum : Summable fun b => Real.exp (-β * E b)) (hβ : 0 ≤ β) (hΔ : 0 < Δ) (hT' : 0 < T')
    (hlamMin : 0 ≤ lamMin) (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν, A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moMeasFinalExcitedCohI β E G ν A p ψ ρS = moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloorI β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloorI β E G lamMin J w X)) ≤ T' := by
  sorry

/-- **Masanes–Oppenheim time law (arXiv v4 eq. (14) form) for a coherent initial system state**
with a countable bath, the real-line weight register and `U` unitary on `ℓ²(σ × ι) ⊗ L²(ℝ)`:
`T' ≥ Δ/(2 β v^D (2 α u/ℓ)^{D+1}) · t^{-(2D+1)}` for `t ≥ t₀`. -/
theorem mo_meas_lp_coherent_radiation_eventual_time_bound [Nonempty ι] [DecidableEq ι]
    {K : Type*} [Countable K] (ν' : Measure ℝ) [SFinite ν'] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (A : ℝ → Matrix (σ × ι) (σ × ι) ℂ)
    (U : lp (fun _ : σ × ι => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : σ × ι => MoWeightL2) 2)
    (p : K → ℝ) (ψ : K → MoWeightL2) (ρS : Matrix σ σ ℂ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u' c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hSum : Summable fun b => Real.exp (-β * E b))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν')
    (hU : ∀ x φ y, U (lp.single 2 x φ) y = moMeasApply ν' (fun t => A t y x) φ)
    (hCap : ∀ y x, w < ε y.1 + E y.2 - (ε x.1 + E x.2) → ∀ᵐ t ∂ν', A t y x = 0)
    (hp : ∀ j, 0 ≤ p j) (hp1 : HasSum p 1) (hψ : ∀ j, ‖ψ j‖ = 1)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hFinal : moMeasFinalExcitedCohI β E G ν' A p ψ ρS = moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCountI E E₀)
    (hUp : (moBathCountI E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u')
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u' * t) (hJTime : J ≤ u' * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartitionI β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u' / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  sorry

end CountableCoherent

end Coelestis.Thermodynamics
