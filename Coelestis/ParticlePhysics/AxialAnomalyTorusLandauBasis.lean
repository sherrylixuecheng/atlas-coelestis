import Coelestis.ParticlePhysics.AxialAnomalyTorusESA
import Coelestis.ParticlePhysics.AxialAnomalyTorusUnfold
import Coelestis.ParticlePhysics.AxialAnomalyHermiteMoments
import CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space

/-!
# An orthonormal Landau-level basis of `L²` spinors on the magnetic torus (PP-10)

Theory: on the magnetic torus with `N` flux quanta, the Landau levels give an explicit
orthonormal family of smooth spinors, total in the `L²` completion. The scalar states are
`e_{ℓ,j} ∝ (a†)^ℓ θ_j`, where `θ_0, …, θ_{N−1}` is an orthonormal frame of the lowest Landau
level `ker a`. The spinors are `(e_{ℓ,j}, 0)` and `(0, e_{ℓ,j})`. The Dirac operator
`D̸ = [[0, i a†], [−i a, 0]]` maps `(e_{ℓ,j}, 0)` into the span of `(0, e_{ℓ−1,j})` and
`(0, e_{ℓ,j})` into the span of `(e_{ℓ+1,j}, 0)`, so it preserves the two-dimensional blocks
indexed by `torusLandauBlock`. Chirality is `+1` on the first family and `−1` on the second.
This is the input that `torus_l2_zero_modes` needs, up to diagonalizing `D̸` inside each block.

Setting and assumptions. Units `ħ = c = 1`, `K = eB > 0`, Landau gauge. Torus periods
`Lₓ, L_y > 0` (as `Fact` instances) and flux quantization `K Lₓ L_y = 2πN` with `N > 0`.
Spinors are pairs of smooth magnetic-torus functions with the cell inner product
(`TorusL2`); the completion is `UniformSpace.Completion (TorusL2 K Lₓ L_y)`.

Results.
* `exists_torusLLLFrame`, `torusLLLFrame`: an orthonormal frame of `ker a`.
* `torusLandauState`, `torusLandauSpinor`: the normalized Landau states and spinors.
* `torusLandauSpinor_orthonormal`: the spinors are orthonormal.
* `torusLandauSpinor_total`: their span is dense in the completion.
* `torusLandauSpinor_dirac_mem`: `D̸` preserves the blocks.
* `torusLandauSpinor_chirality`: chirality `±1`.

Proof sketch.
* Ladder: `[a, a†] = 2K` gives `a (a†)^{ℓ+1} θ = 2K(ℓ+1) (a†)^ℓ θ` for `θ ∈ ker a`. With the
  adjointness `⟪a† u, v⟫ = ⟪u, a v⟫`, this gives
  `⟪(a†)^ℓ θ, (a†)^m θ'⟫ = δ_{ℓm} (2K)^ℓ ℓ! ⟪θ, θ'⟫`, hence orthonormality.
* Modes: the Fourier coefficient of `a†ψ` is `−c_n' + (Kx − k_n) c_n`, so for `θ ∈ ker a` the
  coefficient of `(a†)^ℓ θ` is `c_n(θ)(0) p_ℓ(x) e^{k_n x − Kx²/2}` with the raising
  polynomials `p_ℓ`.
* Totality: the unfolding identity makes `ψ ↦ (L_y^{−1/2} c_r(ψ_±))_{±, r<N}` an isometry into
  `L²(ℝ)^{2N}`. It extends to the completion. A vector orthogonal to the family maps to a
  vector whose components are orthogonal to every `p_ℓ e^{k_r x − Kx²/2}`, using states of
  `ker a` with `c_{r'}(0) = δ_{r'r}`. Hermite completeness makes them vanish.

Not covered: the diagonalization of `D̸` inside each two-dimensional block (eigenvalues
`±√(2Kℓ)`), which turns this family into the Hilbert eigenbasis assumed by
`torus_l2_zero_modes`.

Shared code: the declarations that contract definitions of PP-10 embed, with their proof closure,
live in `CoelestisShared.ParticlePhysics.AxialAnomalyTorusL2Space` and are imported here, so both
trees use one copy (names, statements and definitions unchanged): `torusL2Inl`,
`exists_torusLLLFrame`.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory ComplexConjugate
open scoped InnerProductSpace

noncomputable section

variable {K Lx Ly : ℝ} [Fact (0 < Lx)] [Fact (0 < Ly)]

/-! ## Embedding scalar functions as spinors -/

/-- `ψ ↦ (0, ψ)`. -/
def torusL2Inr (K Lx Ly : ℝ) : torusSmooth K Lx Ly →ₗ[ℂ] TorusL2 K Lx Ly :=
  LinearMap.inr ℂ (torusSmooth K Lx Ly) (torusSmooth K Lx Ly)

private lemma inner_inl_inl (u v : torusSmooth K Lx Ly) :
    inner ℂ (torusL2Inl K Lx Ly u) (torusL2Inl K Lx Ly v) =
      ∫ p in torusCell Lx Ly, conj ((u : ℝ → ℝ → ℂ) p.1 p.2) * (v : ℝ → ℝ → ℂ) p.1 p.2 := by
  rw [torusL2_inner_def]
  show ∫ p in torusCell Lx Ly, (conj ((u : ℝ → ℝ → ℂ) p.1 p.2) * (v : ℝ → ℝ → ℂ) p.1 p.2 +
    conj (((0 : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2) * (((0 : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2)) = _
  simp

private lemma inner_inr_inr (u v : torusSmooth K Lx Ly) :
    inner ℂ (torusL2Inr K Lx Ly u) (torusL2Inr K Lx Ly v) =
      inner ℂ (torusL2Inl K Lx Ly u) (torusL2Inl K Lx Ly v) := by
  rw [inner_inl_inl, torusL2_inner_def]
  show ∫ p in torusCell Lx Ly, (conj (((0 : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2) * (((0 : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2) +
    conj ((u : ℝ → ℝ → ℂ) p.1 p.2) * (v : ℝ → ℝ → ℂ) p.1 p.2) = _
  simp

private lemma inner_inl_inr (u v : torusSmooth K Lx Ly) :
    inner ℂ (torusL2Inl K Lx Ly u) (torusL2Inr K Lx Ly v) = 0 := by
  rw [torusL2_inner_def]
  show ∫ p in torusCell Lx Ly, (conj ((u : ℝ → ℝ → ℂ) p.1 p.2) * (((0 : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2) +
    conj (((0 : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2) * (v : ℝ → ℝ → ℂ) p.1 p.2) = _
  simp

private lemma inner_inr_inl (u v : torusSmooth K Lx Ly) :
    inner ℂ (torusL2Inr K Lx Ly u) (torusL2Inl K Lx Ly v) = 0 := by
  rw [torusL2_inner_def]
  show ∫ p in torusCell Lx Ly, (conj (((0 : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2) * (v : ℝ → ℝ → ℂ) p.1 p.2 +
    conj ((u : ℝ → ℝ → ℂ) p.1 p.2) * (((0 : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2)) = _
  simp

/-- `⟪(a† u, 0), (v, 0)⟫ = ⟪(u, 0), (a v, 0)⟫`. -/
private lemma inner_inl_raise (u v : torusSmooth K Lx Ly) :
    inner ℂ (torusL2Inl K Lx Ly (smoothRaise K Lx Ly u)) (torusL2Inl K Lx Ly v) =
      inner ℂ (torusL2Inl K Lx Ly u) (torusL2Inl K Lx Ly (smoothLower K Lx Ly v)) := by
  have hLx : 0 < Lx := Fact.out
  have hLy : 0 < Ly := Fact.out
  rw [inner_inl_inl, inner_inl_inl]
  exact cell_raise_adjoint hLx.le hLy.le (torusSmooth_le u.2) (torusSmooth_le v.2)

/-! ## The ladder -/

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in
private lemma raise_pow_succ (ℓ : ℕ) (ψ : torusSmooth K Lx Ly) :
    (smoothRaise K Lx Ly ^ (ℓ + 1)) ψ = smoothRaise K Lx Ly ((smoothRaise K Lx Ly ^ ℓ) ψ) := by
  rw [pow_succ']; rfl

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in
/-- `[a, a†] = 2K` on smooth torus functions. -/
private lemma lower_raise (ψ : torusSmooth K Lx Ly) :
    smoothLower K Lx Ly (smoothRaise K Lx Ly ψ) =
      smoothRaise K Lx Ly (smoothLower K Lx Ly ψ) + (2 * K : ℂ) • ψ := by
  apply Subtype.ext
  funext x y
  have h2 : ContDiff ℝ 2 (Function.uncurry (ψ : ℝ → ℝ → ℂ)) :=
    ψ.2.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have h := landau_commutator (K := K) h2 x y
  show landauLower K (landauRaise K ψ.1) x y =
    landauRaise K (landauLower K ψ.1) x y + (2 * K : ℂ) * ψ.1 x y
  linear_combination h

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in
/-- `a (a†)^{ℓ+1} θ = 2K(ℓ+1) (a†)^ℓ θ` for `θ ∈ ker a`. -/
private lemma lower_raise_pow {θ : torusSmooth K Lx Ly} (hθ : smoothLower K Lx Ly θ = 0)
    (ℓ : ℕ) :
    smoothLower K Lx Ly ((smoothRaise K Lx Ly ^ (ℓ + 1)) θ) =
      (2 * K * (ℓ + 1) : ℂ) • (smoothRaise K Lx Ly ^ ℓ) θ := by
  induction ℓ with
  | zero =>
    rw [raise_pow_succ, lower_raise, pow_zero, one_apply_eq_self, hθ, map_zero, zero_add]
    norm_num
  | succ ℓ ih =>
    rw [raise_pow_succ, lower_raise, ih, map_smul, ← raise_pow_succ, ← add_smul]
    congr 1
    push_cast
    ring

/-- `⟪(a†)^ℓ θ, (a†)^m θ'⟫ = δ_{ℓm} (2K)^ℓ ℓ! ⟪θ, θ'⟫` for `θ, θ' ∈ ker a`. -/
private lemma inner_raise_pow {θ θ' : torusSmooth K Lx Ly} (hθ : smoothLower K Lx Ly θ = 0)
    (hθ' : smoothLower K Lx Ly θ' = 0) (ℓ m : ℕ) :
    inner ℂ (torusL2Inl K Lx Ly ((smoothRaise K Lx Ly ^ ℓ) θ))
        (torusL2Inl K Lx Ly ((smoothRaise K Lx Ly ^ m) θ')) =
      if ℓ = m then ((2 * K) ^ ℓ * ℓ.factorial : ℂ) *
        inner ℂ (torusL2Inl K Lx Ly θ) (torusL2Inl K Lx Ly θ') else 0 := by
  induction ℓ generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      rw [raise_pow_succ, pow_zero, one_apply_eq_self, ← inner_conj_symm, inner_inl_raise, hθ,
        map_zero, inner_zero_right, map_zero]
      simp
  | succ ℓ ih =>
    cases m with
    | zero =>
      rw [raise_pow_succ, pow_zero, one_apply_eq_self, inner_inl_raise, hθ', map_zero,
        inner_zero_right]
      simp
    | succ m =>
      rw [raise_pow_succ, inner_inl_raise, lower_raise_pow hθ' m, map_smul, inner_smul_right,
        ih m]
      by_cases h : ℓ = m
      · subst h
        simp only [↓reduceIte, Nat.factorial_succ]
        push_cast
        ring
      · simp [h]

/-! ## Fourier modes of the raised states -/

omit [Fact (0 < Ly)] in
private lemma modeCoeff_landauRaise (hLy : 0 < Ly) {ψ : ℝ → ℝ → ℂ}
    (hC : ContDiff ℝ 1 (Function.uncurry ψ)) (hper : ∀ x y, ψ x (y + Ly) = ψ x y) (n : ℤ)
    (x : ℝ) :
    modeCoeff Ly (landauRaise K ψ) n x =
      -(∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * partialX ψ x t) +
        (↑(K * x) - ↑(kMode Ly n)) * modeCoeff Ly ψ n x := by
  have hPx := continuous_partialX hC
  have hPy := continuous_partialY hC
  have he : Continuous (phase (kMode Ly n)) := continuous_phase _
  have cX : Continuous fun t => phase (kMode Ly n) t * partialX ψ x t :=
    he.mul (Continuous.uncurry_left x hPx)
  have cY : Continuous fun t => phase (kMode Ly n) t * partialY ψ x t :=
    he.mul (Continuous.uncurry_left x hPy)
  have c0 : Continuous fun t => phase (kMode Ly n) t * ψ x t := he.mul (continuous_slice hC x)
  have hIBP := mode_ibp hLy hC hper n x
  have e : ∀ t, phase (kMode Ly n) t * landauRaise K ψ x t =
      (-(phase (kMode Ly n) t * partialX ψ x t) + I * (phase (kMode Ly n) t * partialY ψ x t)) +
        ↑(K * x) * (phase (kMode Ly n) t * ψ x t) := by
    intro t; simp only [landauRaise]; ring
  show ∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * landauRaise K ψ x t = _
  simp_rw [e]
  have i1 : IntervalIntegrable (fun t => -(phase (kMode Ly n) t * partialX ψ x t) +
      I * (phase (kMode Ly n) t * partialY ψ x t)) volume 0 Ly :=
    (cX.neg.add (continuous_const.mul cY)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ↑(K * x) * (phase (kMode Ly n) t * ψ x t)) volume 0 Ly :=
    (continuous_const.mul c0).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun t => -(phase (kMode Ly n) t * partialX ψ x t)) volume 0 Ly :=
    cX.neg.intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun t => I * (phase (kMode Ly n) t * partialY ψ x t)) volume 0 Ly :=
    (continuous_const.mul cY).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i3 i4,
    intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hIBP]
  rw [show (∫ t in (0 : ℝ)..Ly, phase (kMode Ly n) t * ψ x t) = modeCoeff Ly ψ n x from rfl]
  linear_combination (↑(kMode Ly n) * modeCoeff Ly ψ n x) * I_mul_I

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in
/-- For `ψ ∈ ker a`, the `n`-th coefficient of `(a†)^ℓ ψ` is
`c_n(ψ)(0) p_ℓ(x) e^{k_n x − Kx²/2}`. -/
private lemma modeCoeff_raise_pow (hLy : 0 < Ly) {ψ : torusSmooth K Lx Ly}
    (hψ : smoothLower K Lx Ly ψ = 0) (n : ℤ) (ℓ : ℕ) (x : ℝ) :
    modeCoeff Ly ((smoothRaise K Lx Ly ^ ℓ) ψ : ℝ → ℝ → ℂ) n x =
      modeCoeff Ly (ψ : ℝ → ℝ → ℂ) n 0 *
        ((raisePoly K (kMode Ly n) ℓ).eval (x : ℂ) * cexp (gaussExponent (kMode Ly n) K x : ℂ)) := by
  induction ℓ generalizing x with
  | zero =>
    have hker : ∀ x y, landauLower K (ψ : ℝ → ℝ → ℂ) x y = 0 := fun x y =>
      congrFun (congrFun (congrArg Subtype.val hψ) x) y
    simp only [pow_zero, one_apply_eq_self, raisePoly, Polynomial.eval_one, one_mul]
    exact modeCoeff_gaussian hLy (torusSmooth_le ψ.2) hker n x
  | succ ℓ ih =>
    have hS := torusSmooth_le ((smoothRaise K Lx Ly ^ ℓ) ψ).2
    have hfun : modeCoeff Ly ((smoothRaise K Lx Ly ^ ℓ) ψ : ℝ → ℝ → ℂ) n = fun x : ℝ =>
        modeCoeff Ly (ψ : ℝ → ℝ → ℂ) n 0 *
          ((raisePoly K (kMode Ly n) ℓ).eval (x : ℂ) *
            cexp (gaussExponent (kMode Ly n) K x : ℂ)) := funext ih
    have hD := modeCoeff_hasDerivAt_partialX hLy hS.1 n x
    rw [hfun] at hD
    have hD2 := (polyGauss_hasDerivAt K (kMode Ly n) (raisePoly K (kMode Ly n) ℓ) x).const_mul
      (modeCoeff Ly (ψ : ℝ → ℝ → ℂ) n 0)
    have huniq := hD.unique hD2
    rw [raise_pow_succ]
    show modeCoeff Ly (landauRaise K ((smoothRaise K Lx Ly ^ ℓ) ψ : ℝ → ℝ → ℂ)) n x = _
    rw [modeCoeff_landauRaise hLy hS.1 hS.2.1 n x, huniq, ih x]
    simp only [raisePoly, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub]
    push_cast
    ring

omit [Fact (0 < Lx)] in
/-- States of `ker a` with prescribed coefficients `c_{r'}(0) = δ_{r'r}`. -/
private lemma exists_delta (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (r : Fin N) :
    ∃ ψ : torusSmooth K Lx Ly, smoothLower K Lx Ly ψ = 0 ∧
      ∀ r' : Fin N, modeCoeff Ly (ψ : ℝ → ℝ → ℂ) (r' : ℤ) 0 = if r' = r then 1 else 0 := by
  have hLy : 0 < Ly := Fact.out
  obtain ⟨hfin, hdim⟩ := smoothLower_ker_finrank hK hLy N hN hFlux
  let C := (lllCoeffMap K Lx Ly N).comp (smoothKerToLLL K Lx Ly)
  have hinj : Function.Injective C :=
    (lllCoeffMap_injective hLy N hN hFlux).comp smoothKerToLLL_injective
  have hr : LinearMap.range C = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, hdim, Module.finrank_fin_fun]
  have hmem : (Pi.single r 1 : Fin N → ℂ) ∈ LinearMap.range C := by
    rw [hr]; exact Submodule.mem_top
  obtain ⟨ψ, hψ⟩ := hmem
  refine ⟨ψ.1, LinearMap.mem_ker.mp ψ.2, fun r' => ?_⟩
  have h := congrFun hψ r'
  simp only [C, LinearMap.comp_apply, lllCoeffMap, smoothKerToLLL, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.codRestrict_apply, Submodule.coe_inclusion, Submodule.subtype_apply,
    Pi.single_apply] at h
  exact h

/-! ## The orthonormal frame of the lowest Landau level and the Landau states -/

/-- An orthonormal frame of the smooth lowest Landau level. -/
def torusLLLFrame (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : Fin N → torusSmooth K Lx Ly :=
  Classical.choose (exists_torusLLLFrame hK N hN hFlux)

/-- Smooth scalar Landau states `e_{ℓ,j}` (level ℓ, residue j), normalized so that the spinor
`(e_{ℓ,j}, 0)` has norm one. -/
def torusLandauState (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (i : ℕ × Fin N) : torusSmooth K Lx Ly :=
  ((‖torusL2Inl K Lx Ly ((smoothRaise K Lx Ly ^ i.1) (torusLLLFrame hK N hN hFlux i.2))‖⁻¹ : ℝ) :
    ℂ) • (smoothRaise K Lx Ly ^ i.1) (torusLLLFrame hK N hN hFlux i.2)

/-- The spinor family: `(true, i) ↦ (e_i, 0)`, `(false, i) ↦ (0, e_i)`. -/
def torusLandauSpinor (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) : Bool × (ℕ × Fin N) → TorusL2 K Lx Ly
  | (true, i) => torusL2Inl K Lx Ly (torusLandauState hK N hN hFlux i)
  | (false, i) => torusL2Inr K Lx Ly (torusLandauState hK N hN hFlux i)

/-- Block index pairing `(e_{ℓ,j}, 0)` with `(0, e_{ℓ−1,j})`. -/
def torusLandauBlock (N : ℕ) : Bool × (ℕ × Fin N) → ℕ × Fin N
  | (true, (l, j)) => (l, j)
  | (false, (l, j)) => (l + 1, j)

section States

variable (hK : 0 < K) (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = 2 * Real.pi * N)

private lemma frame_spec :
    (∀ j, smoothLower K Lx Ly (torusLLLFrame hK N hN hFlux j) = 0) ∧
      (∀ j j', inner ℂ (torusL2Inl K Lx Ly (torusLLLFrame hK N hN hFlux j))
        (torusL2Inl K Lx Ly (torusLLLFrame hK N hN hFlux j')) = if j = j' then 1 else 0) ∧
      LinearMap.ker (smoothLower K Lx Ly) ≤
        Submodule.span ℂ (Set.range (torusLLLFrame hK N hN hFlux)) :=
  Classical.choose_spec (exists_torusLLLFrame hK N hN hFlux)

/-- The unnormalized states `(a†)^ℓ θ_j`. -/
private def rawState (i : ℕ × Fin N) : torusSmooth K Lx Ly :=
  (smoothRaise K Lx Ly ^ i.1) (torusLLLFrame hK N hN hFlux i.2)

private lemma inner_rawState (i i' : ℕ × Fin N) :
    inner ℂ (torusL2Inl K Lx Ly (rawState hK N hN hFlux i))
        (torusL2Inl K Lx Ly (rawState hK N hN hFlux i')) =
      if i.1 = i'.1 then ((2 * K) ^ i.1 * i.1.factorial : ℂ) * (if i.2 = i'.2 then 1 else 0)
        else 0 := by
  rw [rawState, rawState, inner_raise_pow ((frame_spec hK N hN hFlux).1 _)
    ((frame_spec hK N hN hFlux).1 _), (frame_spec hK N hN hFlux).2.1]

private lemma norm_rawState_sq (i : ℕ × Fin N) :
    ‖torusL2Inl K Lx Ly (rawState hK N hN hFlux i)‖ ^ 2 = (2 * K) ^ i.1 * i.1.factorial := by
  rw [@norm_sq_eq_re_inner ℂ, inner_rawState]
  have h : ((2 * K) ^ i.1 * i.1.factorial : ℂ) = (((2 * K) ^ i.1 * i.1.factorial : ℝ) : ℂ) := by
    push_cast; ring
  simp only [↓reduceIte, mul_one, h]
  exact Complex.ofReal_re _

private lemma norm_rawState_ne (i : ℕ × Fin N) :
    ‖torusL2Inl K Lx Ly (rawState hK N hN hFlux i)‖ ≠ 0 := by
  intro h
  have h2 := norm_rawState_sq hK N hN hFlux i
  rw [h, zero_pow two_ne_zero] at h2
  have hpos : (0 : ℝ) < (2 * K) ^ i.1 * i.1.factorial := by
    have := Nat.factorial_pos i.1
    positivity
  exact hpos.ne' h2.symm

private lemma state_eq (i : ℕ × Fin N) :
    torusLandauState hK N hN hFlux i =
      ((‖torusL2Inl K Lx Ly (rawState hK N hN hFlux i)‖⁻¹ : ℝ) : ℂ) •
        rawState hK N hN hFlux i := rfl

private lemma rawState_eq (i : ℕ × Fin N) :
    rawState hK N hN hFlux i =
      ((‖torusL2Inl K Lx Ly (rawState hK N hN hFlux i)‖ : ℝ) : ℂ) •
        torusLandauState hK N hN hFlux i := by
  rw [state_eq, smul_smul, ← ofReal_mul, mul_inv_cancel₀ (norm_rawState_ne hK N hN hFlux i),
    ofReal_one, one_smul]

private lemma inner_state (i i' : ℕ × Fin N) :
    inner ℂ (torusL2Inl K Lx Ly (torusLandauState hK N hN hFlux i))
        (torusL2Inl K Lx Ly (torusLandauState hK N hN hFlux i')) = if i = i' then 1 else 0 := by
  rw [state_eq, state_eq, map_smul, map_smul, inner_smul_left, inner_smul_right, inner_rawState]
  obtain ⟨ℓ, j⟩ := i
  obtain ⟨m, j'⟩ := i'
  by_cases hℓ : ℓ = m
  · subst hℓ
    by_cases hj : j = j'
    · subst hj
      have hn : ((2 * K) ^ ℓ * ℓ.factorial : ℂ) =
          ((‖torusL2Inl K Lx Ly (rawState hK N hN hFlux (ℓ, j))‖ : ℝ) : ℂ) ^ 2 := by
        exact_mod_cast (norm_rawState_sq hK N hN hFlux (ℓ, j)).symm
      have hne : ((‖torusL2Inl K Lx Ly (rawState hK N hN hFlux (ℓ, j))‖ : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (norm_rawState_ne hK N hN hFlux (ℓ, j))
      simp only [↓reduceIte, mul_one, conj_ofReal]
      rw [hn]
      push_cast
      field_simp
    · simp [hj]
  · simp [hℓ]

private lemma lower_state_zero (j : Fin N) :
    smoothLower K Lx Ly (torusLandauState hK N hN hFlux (0, j)) = 0 := by
  rw [state_eq, map_smul]
  simp only [rawState, pow_zero, one_apply_eq_self]
  rw [(frame_spec hK N hN hFlux).1 j, smul_zero]

private lemma lower_state_succ (ℓ : ℕ) (j : Fin N) :
    ∃ c : ℂ, smoothLower K Lx Ly (torusLandauState hK N hN hFlux (ℓ + 1, j)) =
      c • torusLandauState hK N hN hFlux (ℓ, j) := by
  rw [state_eq, map_smul,
    show rawState hK N hN hFlux (ℓ + 1, j) =
      (smoothRaise K Lx Ly ^ (ℓ + 1)) (torusLLLFrame hK N hN hFlux j) from rfl,
    lower_raise_pow ((frame_spec hK N hN hFlux).1 j) ℓ,
    show (smoothRaise K Lx Ly ^ ℓ) (torusLLLFrame hK N hN hFlux j) =
      rawState hK N hN hFlux (ℓ, j) from rfl, rawState_eq hK N hN hFlux (ℓ, j), smul_smul,
    smul_smul]
  exact ⟨_, rfl⟩

private lemma raise_state (ℓ : ℕ) (j : Fin N) :
    ∃ c : ℂ, smoothRaise K Lx Ly (torusLandauState hK N hN hFlux (ℓ, j)) =
      c • torusLandauState hK N hN hFlux (ℓ + 1, j) := by
  rw [state_eq, map_smul,
    show smoothRaise K Lx Ly (rawState hK N hN hFlux (ℓ, j)) =
      rawState hK N hN hFlux (ℓ + 1, j) from (raise_pow_succ ℓ _).symm,
    rawState_eq hK N hN hFlux (ℓ + 1, j), smul_smul]
  exact ⟨_, rfl⟩

/-- Every raised state of `ker a` lies in the span of the spinor family. -/
private lemma raise_mem_span (s : Bool) (ℓ : ℕ) {ψ : torusSmooth K Lx Ly}
    (hψ : smoothLower K Lx Ly ψ = 0) :
    (if s then torusL2Inl K Lx Ly else torusL2Inr K Lx Ly) ((smoothRaise K Lx Ly ^ ℓ) ψ) ∈
      Submodule.span ℂ (Set.range (torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hN hFlux)) := by
  have hspan := (frame_spec hK N hN hFlux).2.2 (LinearMap.mem_ker.mpr hψ)
  clear hψ
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [show (smoothRaise K Lx Ly ^ ℓ) (torusLLLFrame hK N hN hFlux j) =
      rawState hK N hN hFlux (ℓ, j) from rfl, rawState_eq hK N hN hFlux (ℓ, j), map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(s, (ℓ, j)), ?_⟩)
    cases s <;> rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx

end States

/-! ## Orthonormality, chirality and the block structure -/

/-- **Orthonormality.** The Landau spinors `(e_{ℓ,j}, 0)` and `(0, e_{ℓ,j})` are orthonormal in
the cell `L²` inner product. -/
theorem torusLandauSpinor_orthonormal (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    Orthonormal ℂ (torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hN hFlux) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨_ | _, i⟩ ⟨_ | _, i'⟩ <;>
    simp only [torusLandauSpinor, inner_inr_inr, inner_inl_inr, inner_inr_inl,
      inner_state hK N hN hFlux, Prod.mk.injEq] <;> simp

/-- **Chirality.** `γ⁵ = σ₃` is `+1` on `(e_{ℓ,j}, 0)` and `−1` on `(0, e_{ℓ,j})`. -/
theorem torusLandauSpinor_chirality (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (i : Bool × (ℕ × Fin N)) :
    l2Chirality K Lx Ly (torusLandauSpinor hK N hN hFlux i) =
      (if i.1 then (1 : ℂ) else -1) • torusLandauSpinor hK N hN hFlux i := by
  obtain ⟨_ | _, i⟩ := i
  · show ((0, -(torusLandauState hK N hN hFlux i)) : TorusSpinor K Lx Ly) =
      (-1 : ℂ) • ((0, torusLandauState hK N hN hFlux i) : TorusSpinor K Lx Ly)
    ext <;> simp
  · show ((torusLandauState hK N hN hFlux i, -0) : TorusSpinor K Lx Ly) =
      (1 : ℂ) • ((torusLandauState hK N hN hFlux i, 0) : TorusSpinor K Lx Ly)
    ext <;> simp

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in
private lemma l2Dirac_inl (u : torusSmooth K Lx Ly) :
    l2Dirac K Lx Ly (torusL2Inl K Lx Ly u) = torusL2Inr K Lx Ly ((-I) • smoothLower K Lx Ly u) := by
  show ((I • smoothRaise K Lx Ly 0, (-I) • smoothLower K Lx Ly u) : TorusSpinor K Lx Ly) =
    (0, (-I) • smoothLower K Lx Ly u)
  ext <;> simp

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in
private lemma l2Dirac_inr (u : torusSmooth K Lx Ly) :
    l2Dirac K Lx Ly (torusL2Inr K Lx Ly u) = torusL2Inl K Lx Ly (I • smoothRaise K Lx Ly u) := by
  show ((I • smoothRaise K Lx Ly u, (-I) • smoothLower K Lx Ly 0) : TorusSpinor K Lx Ly) =
    (I • smoothRaise K Lx Ly u, 0)
  ext <;> simp

/-- **Blocks.** `D̸` maps each Landau spinor into the span of the spinors with the same block
index: `D̸(e_{ℓ,j}, 0) ∈ span (0, e_{ℓ−1,j})` (zero for `ℓ = 0`) and
`D̸(0, e_{ℓ,j}) ∈ span (e_{ℓ+1,j}, 0)`. -/
theorem torusLandauSpinor_dirac_mem (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) (i : Bool × (ℕ × Fin N)) :
    l2Dirac K Lx Ly (torusLandauSpinor hK N hN hFlux i) ∈
      Submodule.span ℂ (torusLandauSpinor hK N hN hFlux ''
        (torusLandauBlock N ⁻¹' {torusLandauBlock N i})) := by
  obtain ⟨_ | _, ℓ, j⟩ := i
  · obtain ⟨c, hc⟩ := raise_state hK N hN hFlux ℓ j
    have h : l2Dirac K Lx Ly (torusLandauSpinor hK N hN hFlux (false, (ℓ, j))) =
        (I * c) • torusLandauSpinor hK N hN hFlux (true, (ℓ + 1, j)) := by
      simp only [torusLandauSpinor]
      rw [l2Dirac_inr, hc, smul_smul, map_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(true, (ℓ + 1, j)), rfl, rfl⟩)
  · cases ℓ with
    | zero =>
      have h : l2Dirac K Lx Ly (torusLandauSpinor hK N hN hFlux (true, (0, j))) = 0 := by
        simp only [torusLandauSpinor]
        rw [l2Dirac_inl, lower_state_zero hK N hN hFlux j, smul_zero, map_zero]
      rw [h]
      exact Submodule.zero_mem _
    | succ ℓ =>
      obtain ⟨c, hc⟩ := lower_state_succ hK N hN hFlux ℓ j
      have h : l2Dirac K Lx Ly (torusLandauSpinor hK N hN hFlux (true, (ℓ + 1, j))) =
          (-I * c) • torusLandauSpinor hK N hN hFlux (false, (ℓ, j)) := by
        simp only [torusLandauSpinor]
        rw [l2Dirac_inl, hc, smul_smul, map_smul]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(false, (ℓ, j)), rfl, rfl⟩)

/-! ## Totality: the unfolding isometry into `L²(ℝ)^{2N}` -/

section Total

variable (hK : 0 < K) (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = 2 * Real.pi * N)

omit [Fact (0 < Ly)] in
private lemma modeCoeff_add' {ψ φ : ℝ → ℝ → ℂ} (hψ : Continuous (Function.uncurry ψ))
    (hφ : Continuous (Function.uncurry φ)) (n : ℤ) :
    modeCoeff Ly (ψ + φ) n = modeCoeff Ly ψ n + modeCoeff Ly φ n := by
  funext x
  simp only [modeCoeff, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add
    (((continuous_phase _).mul (hψ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
      _ _)
    (((continuous_phase _).mul (hφ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
      _ _)

omit [Fact (0 < Ly)] in
private lemma modeCoeff_smul' (c : ℂ) (ψ : ℝ → ℝ → ℂ) (n : ℤ) :
    modeCoeff Ly (c • ψ) n = c • modeCoeff Ly ψ n := by
  funext x
  simp only [modeCoeff, Pi.smul_apply, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

/-- The `r`-th Fourier coefficient as an element of `L²(ℝ)`. -/
private def coeffLp (r : ℤ) : torusSmooth K Lx Ly →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun φ := (memLp_modeCoeff (Fact.out : 0 < Lx) (Fact.out : 0 < Ly) N hN hFlux
    (torusSmooth_le φ.2) r).toLp _
  map_add' φ χ := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Submodule.coe_add, modeCoeff_add' φ.2.1.continuous χ.2.1.continuous]
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Submodule.coe_smul, modeCoeff_smul']

private lemma inner_toLp {f : ℝ → ℂ} (hf : MemLp f 2 volume) (Y : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (hf.toLp f) Y = ∫ x, conj (f x) * Y x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

private lemma norm_toLp_sq {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_toLp]
  have h2 : ∫ x, conj (f x) * (hf.toLp f) x = ∫ x, conj (f x) * f x :=
    integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])
  have h3 : ∫ x, conj (f x) * f x = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext x
    rw [Complex.conj_mul']
    push_cast
    ring
  rw [h2, h3]
  simp

/-- The two components of a spinor. -/
private def comp : Bool → (TorusL2 K Lx Ly →ₗ[ℂ] torusSmooth K Lx Ly)
  | true => LinearMap.fst ℂ (torusSmooth K Lx Ly) (torusSmooth K Lx Ly)
  | false => LinearMap.snd ℂ (torusSmooth K Lx Ly) (torusSmooth K Lx Ly)

/-- The unfolding map `ψ ↦ (L_y^{−1/2} c_r(ψ_s))_{s, r}`. -/
private def unfoldMap :
    TorusL2 K Lx Ly →ₗ[ℂ] PiLp 2 (fun _ : Bool × Fin N => Lp ℂ 2 (volume : Measure ℝ)) :=
  (WithLp.linearEquiv 2 ℂ (Bool × Fin N → Lp ℂ 2 (volume : Measure ℝ))).symm.toLinearMap.comp
    (LinearMap.pi fun sr => ((Real.sqrt Ly)⁻¹ : ℂ) •
      ((coeffLp N hN hFlux (sr.2 : ℤ)).comp (comp sr.1)))

private lemma unfoldMap_apply (ψ : TorusL2 K Lx Ly) (sr : Bool × Fin N) :
    (unfoldMap N hN hFlux ψ).ofLp sr =
      ((Real.sqrt Ly)⁻¹ : ℂ) • coeffLp N hN hFlux (sr.2 : ℤ) (comp sr.1 ψ) := rfl

private lemma norm_coeffLp_sq (r : ℤ) (φ : torusSmooth K Lx Ly) :
    ‖coeffLp N hN hFlux r φ‖ ^ 2 = ∫ x, ‖modeCoeff Ly (φ : ℝ → ℝ → ℂ) r x‖ ^ 2 :=
  norm_toLp_sq (memLp_modeCoeff (Fact.out : 0 < Lx) (Fact.out : 0 < Ly) N hN hFlux
    (torusSmooth_le φ.2) r)

private lemma inner_coeffLp (r : ℤ) (φ : torusSmooth K Lx Ly) (Y : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (coeffLp N hN hFlux r φ) Y = ∫ x, conj (modeCoeff Ly (φ : ℝ → ℝ → ℂ) r x) * Y x :=
  inner_toLp (memLp_modeCoeff (Fact.out : 0 < Lx) (Fact.out : 0 < Ly) N hN hFlux
    (torusSmooth_le φ.2) r) Y

private lemma norm_unfoldMap (ψ : TorusL2 K Lx Ly) : ‖unfoldMap N hN hFlux ψ‖ = ‖ψ‖ := by
  have hLx : 0 < Lx := Fact.out
  have hLy : 0 < Ly := Fact.out
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [unfoldMap_apply, norm_smul, mul_pow, norm_coeffLp_sq]
  have hs : ‖((Real.sqrt Ly)⁻¹ : ℂ)‖ ^ 2 = Ly⁻¹ := by
    rw [← ofReal_inv, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hLy.le]
  simp only [hs, ← Finset.mul_sum]
  have hsi : spinorInner (K := K) (Lx := Lx) (Ly := Ly) ψ ψ = ((∫ p in torusCell Lx Ly,
      (‖((comp true ψ : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2 +
        ‖((comp false ψ : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2) : ℝ) : ℂ) :=
    spinorInner_self (K := K) ψ
  have hn' : ‖ψ‖ ^ 2 = ∫ p in torusCell Lx Ly,
      (‖((comp true ψ : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2 +
        ‖((comp false ψ : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2) := by
    rw [@norm_sq_eq_re_inner ℂ, torusL2_inner_def, hsi]
    simp
  have c1 : Continuous fun p : ℝ × ℝ =>
      ‖((comp true ψ : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2 :=
    (continuous_torusSmooth (comp true ψ)).norm.pow 2
  have c2 : Continuous fun p : ℝ × ℝ =>
      ‖((comp false ψ : torusSmooth K Lx Ly) : ℝ → ℝ → ℂ) p.1 p.2‖ ^ 2 :=
    (continuous_torusSmooth (comp false ψ)).norm.pow 2
  rw [hn', integral_add (integrableOn_cell c1) (integrableOn_cell c2),
    cell_integral_norm_sq_unfold hLx hLy N hN hFlux (torusSmooth_le (comp true ψ).2),
    cell_integral_norm_sq_unfold hLx hLy N hN hFlux (torusSmooth_le (comp false ψ).2)]

/-- The unfolding map as a linear isometry. -/
private def unfoldIso :
    TorusL2 K Lx Ly →ₗᵢ[ℂ] PiLp 2 (fun _ : Bool × Fin N => Lp ℂ 2 (volume : Measure ℝ)) :=
  ⟨unfoldMap N hN hFlux, norm_unfoldMap N hN hFlux⟩

/-- Its extension to the completion. -/
private def unfoldExt :
    UniformSpace.Completion (TorusL2 K Lx Ly) →L[ℂ]
      PiLp 2 (fun _ : Bool × Fin N => Lp ℂ 2 (volume : Measure ℝ)) :=
  (unfoldIso N hN hFlux).toContinuousLinearMap.fromCompletion

private lemma norm_unfoldExt (z : UniformSpace.Completion (TorusL2 K Lx Ly)) :
    ‖unfoldExt N hN hFlux z‖ = ‖z‖ := by
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_norm.comp (unfoldExt N hN hFlux).continuous) continuous_norm)
    fun a => ?_
  rw [unfoldExt, ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
  exact (unfoldIso N hN hFlux).norm_map a

private def unfoldExtIso :
    UniformSpace.Completion (TorusL2 K Lx Ly) →ₗᵢ[ℂ]
      PiLp 2 (fun _ : Bool × Fin N => Lp ℂ 2 (volume : Measure ℝ)) :=
  ⟨(unfoldExt N hN hFlux).toLinearMap, norm_unfoldExt N hN hFlux⟩

private lemma unfoldExtIso_coe (a : TorusL2 K Lx Ly) :
    unfoldExtIso N hN hFlux (a : UniformSpace.Completion (TorusL2 K Lx Ly)) =
      unfoldMap N hN hFlux a := by
  show unfoldExt N hN hFlux a = _
  rw [unfoldExt, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

omit [Fact (0 < Lx)] [Fact (0 < Ly)] in
private lemma comp_slot (s s' : Bool) (φ : torusSmooth K Lx Ly) :
    comp s' ((if s then torusL2Inl K Lx Ly else torusL2Inr K Lx Ly) φ) =
      if s' = s then φ else 0 := by
  cases s <;> cases s' <;> rfl

end Total

/-- **Totality.** The Landau spinors span a dense subspace of the `L²` completion of the smooth
magnetic-torus spinors. -/
theorem torusLandauSpinor_total (hK : 0 < K) (N : ℕ) (hN : 0 < N)
    (hFlux : K * Lx * Ly = 2 * Real.pi * N) :
    (Submodule.span ℂ (Set.range fun i =>
      (torusLandauSpinor (Lx := Lx) (Ly := Ly) hK N hN hFlux i :
        UniformSpace.Completion (TorusL2 K Lx Ly)))).topologicalClosure = ⊤ := by
  have hLy : 0 < Ly := Fact.out
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro x hx
  -- `x` is orthogonal to the image of the span of the family
  have horth : ∀ v ∈ Submodule.span ℂ (Set.range (torusLandauSpinor (Lx := Lx) (Ly := Ly)
      hK N hN hFlux)), inner ℂ (v : UniformSpace.Completion (TorusL2 K Lx Ly)) x = 0 := by
    intro v hv
    refine Submodule.inner_right_of_mem_orthogonal ?_ hx
    have h1 := Submodule.mem_map_of_mem
      (f := (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := TorusL2 K Lx Ly)).toLinearMap) hv
    rw [Submodule.map_span, ← Set.range_comp] at h1
    exact h1
  set y := unfoldExtIso N hN hFlux x with hy
  have hcomp : ∀ sr : Bool × Fin N, y.ofLp sr = 0 := by
    rintro ⟨s, r⟩
    rw [Lp.eq_zero_iff_ae_eq_zero]
    refine ae_zero_of_orthogonal_raisePoly hK (kMode Ly r) (Lp.memLp _) fun ℓ => ?_
    obtain ⟨ψ, hψ0, hψc⟩ := exists_delta hK N hN hFlux r
    let w := (if s then torusL2Inl K Lx Ly else torusL2Inr K Lx Ly)
      ((smoothRaise K Lx Ly ^ ℓ) ψ)
    have h0 := horth w (raise_mem_span hK N hN hFlux s ℓ hψ0)
    rw [← (unfoldExtIso N hN hFlux).inner_map_map, unfoldExtIso_coe, ← hy, PiLp.inner_apply,
      Finset.sum_eq_single (s, r)] at h0
    · rw [unfoldMap_apply, comp_slot] at h0
      simp only [↓reduceIte] at h0
      rw [inner_smul_left] at h0
      have hne : conj ((Real.sqrt Ly)⁻¹ : ℂ) ≠ 0 := by
        rw [map_ne_zero, ← ofReal_inv, ofReal_ne_zero]
        exact inv_ne_zero (Real.sqrt_pos.mpr hLy).ne'
      have h1 := (mul_eq_zero.mp h0).resolve_left hne
      rw [inner_coeffLp] at h1
      rw [← h1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [modeCoeff_raise_pow hLy hψ0, hψc r, ↓reduceIte, one_mul]
    · rintro ⟨s', r'⟩ _ hne
      rw [unfoldMap_apply, comp_slot, inner_smul_left]
      by_cases hs : s' = s
      · subst hs
        have hr : r' ≠ r := fun h => hne (by rw [h])
        simp only [↓reduceIte]
        rw [inner_coeffLp]
        have : ∀ x, conj (modeCoeff Ly ((smoothRaise K Lx Ly ^ ℓ) ψ : ℝ → ℝ → ℂ) (r' : ℤ) x) *
            (y.ofLp (s', r')) x = 0 := fun x => by
          rw [modeCoeff_raise_pow hLy hψ0, hψc r']
          simp [hr]
        simp [this]
      · simp only [hs, ↓reduceIte]
        rw [map_zero, inner_zero_left, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hy0 : y = 0 := PiLp.ext fun sr => by rw [hcomp sr]; rfl
  have hx0 : ‖x‖ = 0 := by
    rw [← (unfoldExtIso N hN hFlux).norm_map, ← hy, hy0, norm_zero]
  exact norm_eq_zero.mp hx0

end

end Coelestis.ParticlePhysics
