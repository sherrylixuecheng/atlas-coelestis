import Coelestis.ParticlePhysics.AxialAnomalyTorusL2Index
import Coelestis.QuantumFieldTheory.SchwingerProperTimeContour
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.MeasureTheory.Integral.ExpDecay
import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Spectral
import LeanCondensedMatter.Math.OperatorTheory.Diagonal

/-!
# Spectral origin of the spinor Schwinger proper-time factor

On each positive-flux magnetic torus the actual smooth two-component
Dirac operator squares to the two supersymmetric Landau ladders
with squared energies `2Kℓ` and `2K(ℓ+1)`. On the product of two
such tori, the four-component Dirac square adds their energies.
The existing product Landau basis is orthonormal and complete, so
its Boltzmann weights define a trace-class heat operator. Dividing
its canonical trace by the four-volume gives the two-plane spinor
heat density. Taking one field to zero supplies the pure magnetic
normalization.

Dunne, arXiv:hep-th/0406216, Eqs. (1.2), (1.18), and (1.23),
describes the magnetic and electric proper-time prescriptions.
The magnetic spectral factor continues clockwise to the electric
cotangent factor. Positive-real proper-time poles approach the axis
from below on this continuation, agreeing with the upper indentation
in the causal contour. The continuum in–out determinant and its
identification with this continuation are outside the spectral result.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter Set Coelestis.ParticlePhysics ContinuousLinearMap
open scoped Topology BigOperators InnerProductSpace TensorProduct

namespace Coelestis.QuantumFieldTheory

/-- The squared eigenvalue of the smooth magnetic torus Dirac operator
in its actual flux-indexed spinor basis. -/
theorem schwinger_torus_dirac_square_eigen {K Lx Ly : ℝ}
    [Fact (0 < Lx)] [Fact (0 < Ly)] (hK : 0 < K)
    (N : ℕ) (hN : 0 < N) (hFlux : K * Lx * Ly = 2 * Real.pi * N)
    (i : Bool × (ℕ × Fin N)) :
    (l2Dirac K Lx Ly * l2Dirac K Lx Ly) (torusLandauSpinor hK N hN hFlux i) =
      ((2 * K * ((torusLandauBlock N i).1 : ℝ) : ℝ) : ℂ) • torusLandauSpinor hK N hN hFlux i := by
  let R := smoothRaise K Lx Ly
  let A := smoothLower K Lx Ly
  have hComm (f : torusSmooth K Lx Ly) : A (R f) = R (A f) + (2 * K : ℂ) • f := by
    apply Subtype.ext
    funext x y
    have hC : ContDiff ℝ 2 (Function.uncurry (f : ℝ → ℝ → ℂ)) :=
      f.2.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have h := landau_commutator (K := K) hC x y
    change landauLower K (landauRaise K f.1) x y =
      landauRaise K (landauLower K f.1) x y + (2 * K : ℂ) * f.1 x y
    linear_combination h
  have hNumber (j : ℕ × Fin N) : R (A (torusLandauState hK N hN hFlux j)) =
      (2 * K * j.1 : ℂ) • torusLandauState hK N hN hFlux j := by
    let θ := torusLLLFrame hK N hN hFlux j.2
    have hθ : A θ = 0 := (Classical.choose_spec (exists_torusLLLFrame hK N hN hFlux)).1 j.2
    have hPow (n : ℕ) : R ((R ^ n) θ) = (R ^ (n + 1)) θ := by rw [pow_succ']; rfl
    have hRaw (n : ℕ) : R (A ((R ^ n) θ)) = (2 * K * n : ℂ) • ((R ^ n) θ) := by
      induction n with
      | zero => simp [hθ]
      | succ n ih =>
        rw [← hPow, hComm, map_add, ih, map_smul, map_smul, ← add_smul]
        congr 1
        push_cast
        ring
    unfold torusLandauState
    rw [map_smul, map_smul]
    change _ • R (A ((R ^ j.1) θ)) = _
    rw [hRaw, smul_smul, smul_smul, mul_comm]
  have hShift (j : ℕ × Fin N) : A (R (torusLandauState hK N hN hFlux j)) =
      (2 * K * (j.1 + 1) : ℂ) • torusLandauState hK N hN hFlux j := by
    rw [hComm, hNumber, ← add_smul]
    congr 1
    ring
  have hInl (f : torusSmooth K Lx Ly) :
      l2Dirac K Lx Ly (torusL2Inl K Lx Ly f) = torusL2Inr K Lx Ly ((-I) • A f) := by
    show ((I • R 0, (-I) • A f) : TorusSpinor K Lx Ly) = (0, (-I) • A f)
    ext <;> simp
  have hInr (f : torusSmooth K Lx Ly) :
      l2Dirac K Lx Ly (torusL2Inr K Lx Ly f) = torusL2Inl K Lx Ly (I • R f) := by
    show ((I • R f, (-I) • A 0) : TorusSpinor K Lx Ly) = (I • R f, 0)
    ext <;> simp
  have hI (z : ℂ) : -(I * (I * z)) = z := by
    rw [← mul_assoc, I_mul_I, neg_one_mul, neg_neg]
  obtain ⟨_ | _, j⟩ := i
  · change l2Dirac K Lx Ly (l2Dirac K Lx Ly
      (torusL2Inr K Lx Ly (torusLandauState hK N hN hFlux j))) = _
    rw [hInr, (torusL2Inl K Lx Ly).map_smul, (l2Dirac K Lx Ly).map_smul, hInl, hShift]
    simp only [map_smul, smul_smul, mul_neg, neg_mul, I_mul_I, neg_neg, one_smul,
      torusLandauSpinor, torusLandauBlock] <;>
      push_cast <;> rw [hI]
  · change l2Dirac K Lx Ly (l2Dirac K Lx Ly
      (torusL2Inl K Lx Ly (torusLandauState hK N hN hFlux j))) = _
    rw [hInl, (torusL2Inr K Lx Ly).map_smul, (l2Dirac K Lx Ly).map_smul, hInr, hNumber]
    simp only [map_smul, smul_smul, mul_neg, neg_mul, I_mul_I, neg_neg, one_smul,
      torusLandauSpinor, torusLandauBlock] <;>
      push_cast <;> rw [hI]

private theorem schwinger_hasSum_nonnegative_product {ι κ : Type*}
    {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    HasSum (fun ij : ι × κ => f ij.1 * g ij.2) (a * b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf0 hg0)

private theorem schwinger_hasSum_bool (f : Bool → ℝ) :
    HasSum f (f true + f false) := by
  have hs : HasSum f (∑ i, f i) := hasSum_fintype f
  rwa [Fintype.sum_bool] at hs

private theorem schwinger_hasSum_fin_one (N : ℕ) :
    HasSum (fun _ : Fin N => (1 : ℝ)) (N : ℝ) := by
  have hs : HasSum (fun _ : Fin N => (1 : ℝ)) (∑ _ : Fin N, (1 : ℝ)) :=
    hasSum_fintype _
  have hsum : (∑ _ : Fin N, (1 : ℝ)) = (N : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rwa [hsum] at hs

private theorem schwinger_hasSum_finite_geometric (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (N : ℕ) :
    HasSum (fun i : ℕ × Fin N => q ^ i.1 * 1) ((1 - q)⁻¹ * (N : ℝ)) :=
  schwinger_hasSum_nonnegative_product (hasSum_geometric_of_lt_one hq0 hq1)
    (schwinger_hasSum_fin_one N) (fun n => pow_nonneg hq0 n) (fun _ => zero_le_one)

private def schwingerSpinWeight (q : ℝ) : Bool → ℝ
  | false => q
  | true => 1

private theorem schwinger_hasSum_spin_weight (q : ℝ) :
    HasSum (schwingerSpinWeight q) (1 + q) := by
  have h := schwinger_hasSum_bool (schwingerSpinWeight q)
  simpa only [schwingerSpinWeight] using h

private theorem schwinger_spin_weight_nonnegative (q : ℝ) (hq0 : 0 ≤ q) :
    ∀ i, 0 ≤ schwingerSpinWeight q i
  | false => hq0
  | true => zero_le_one

private theorem schwinger_geometric_spin_weights (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (N : ℕ) :
    HasSum (fun i : Bool × (ℕ × Fin N) =>
        schwingerSpinWeight q i.1 * (q ^ i.2.1 * 1))
      ((1 + q) * ((1 - q)⁻¹ * (N : ℝ))) :=
  schwinger_hasSum_nonnegative_product
    (f := schwingerSpinWeight q) (g := fun i : ℕ × Fin N => q ^ i.1 * 1)
    (schwinger_hasSum_spin_weight q)
    (schwinger_hasSum_finite_geometric q hq0 hq1 N)
    (schwinger_spin_weight_nonnegative q hq0)
    (fun i => mul_nonneg (pow_nonneg hq0 i.1) zero_le_one)

set_option maxHeartbeats 400000 in
private theorem schwinger_plane_spectral_sum (K s : ℝ) (N : ℕ) (hK : 0 < K) (hs : 0 < s) :
    HasSum (fun i : Bool × (ℕ × Fin N) => Real.exp (-s * (2 * K *
      ((torusLandauBlock N i).1 : ℝ)))) ((N : ℝ) * (Real.cosh (K * s) / Real.sinh (K * s))) := by
  let x := K * s
  let q := Real.exp (-2 * x)
  have hx : 0 < x := mul_pos hK hs
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) hx)
  have hAll := schwinger_geometric_spin_weights q hq0.le hq1 N
  have hInv : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hExp : Real.exp x * q = Real.exp (-x) := by
    dsimp only [q]
    rw [← Real.exp_add]
    congr 1
    ring
  have hSin : Real.exp x - Real.exp (-x) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith only [hx])).ne'
  have hRatio : (1 + q) * (1 - q)⁻¹ = Real.cosh x / Real.sinh x := by
    rw [Real.cosh_eq, Real.sinh_eq, ← hExp]
    have hSin' : Real.exp x - Real.exp x * q ≠ 0 := by rw [hExp]; exact hSin
    field_simp [hInv, hSin'] <;> ring
  have hVal : (1 + q) * ((1 - q)⁻¹ * (N : ℝ)) =
      (N : ℝ) * (Real.cosh x / Real.sinh x) := by
    rw [← mul_assoc, hRatio, mul_comm]
  rw [← hVal]
  refine hAll.congr_fun ?_
  rintro ⟨_ | _, l, j⟩
  · simp only [schwingerSpinWeight, mul_one, torusLandauBlock, Nat.cast_add, Nat.cast_one]
    dsimp only [q, x]
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    ring
  · simp only [schwingerSpinWeight, mul_one, one_mul, torusLandauBlock]
    dsimp only [q, x]
    rw [← Real.exp_natCast_mul]
    congr 1
    ring


/-- The spectral heat operator on the actual complete two-plane Dirac
square eigenbasis has the canonical trace with the two flux
multiplicities. The heat trace is specified through a basis of
eigenvectors of the smooth operator. -/
theorem schwinger_two_plane_euclidean_heat_trace
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) (s : ℝ) (hs : 0 < s) :
    let I := (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂))
    let V := (TorusL2 K₁ L₀ L₁) ⊗[ℂ] (TorusL2 K₂ L₂ L₃)
    let H := UniformSpace.Completion V
    let D := dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)
    let w := fun i : I => torusLandauSpinor hK₁ N₁ hN₁ hFlux₁ i.1 ⊗ₜ[ℂ]
      torusLandauSpinor hK₂ N₂ hN₂ hFlux₂ i.2
    let E := fun i : I =>
      2 * K₁ * ((torusLandauBlock N₁ i.1).1 : ℝ) + 2 * K₂ * ((torusLandauBlock N₂ i.2).1 : ℝ)
    (∀ i, (D * D) (w i) = (E i : ℂ) • w i) ∧
    ∃ (basis : HilbertBasis I ℂ H) (T : H →L[ℂ] H),
      (∀ i, basis i = ((w i : V) : H)) ∧
      (∀ i, T (basis i) = (Real.exp (-s * E i) : ℂ) • basis i) ∧
      ∃ hTrace : IsTraceClass T,
        hTrace.trace / ((L₀ * L₁ * L₂ * L₃ : ℝ) : ℂ) =
          ((K₁ * K₂ / (4 * Real.pi ^ 2) *
            (Real.cosh (K₁ * s) / Real.sinh (K₁ * s)) *
            (Real.cosh (K₂ * s) / Real.sinh (K₂ * s)) : ℝ) : ℂ) := by
  dsimp only
  let I := (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂))
  let V := (TorusL2 K₁ L₀ L₁) ⊗[ℂ] (TorusL2 K₂ L₂ L₃)
  let H := UniformSpace.Completion V
  let w₁ := torusLandauSpinor hK₁ N₁ hN₁ hFlux₁
  let w₂ := torusLandauSpinor hK₂ N₂ hN₂ hFlux₂
  let w (i : I) : V := w₁ i.1 ⊗ₜ[ℂ] w₂ i.2
  let D₁ := l2Dirac K₁ L₀ L₁
  let D₂ := l2Dirac K₂ L₂ L₃
  let Γ₁ := l2Chirality K₁ L₀ L₁
  let E₁ (i : Bool × (ℕ × Fin N₁)) : ℝ := 2 * K₁ * ((torusLandauBlock N₁ i).1 : ℝ)
  let E₂ (i : Bool × (ℕ × Fin N₂)) : ℝ := 2 * K₂ * ((torusLandauBlock N₂ i).1 : ℝ)
  let E (i : I) := E₁ i.1 + E₂ i.2
  have hD (i : I) : (dirac4 D₁ Γ₁ D₂ * dirac4 D₁ Γ₁ D₂) (w i) = (E i : ℂ) • w i := by
    have hSq : Γ₁ * Γ₁ = 1 := smoothChirality_sq
    have hAnti : Γ₁ * D₁ = -(D₁ * Γ₁) := smoothChirality_anticomm
    rw [dirac4_sq _ _ _ hSq hAnti]
    have h₁ : (D₁ * D₁) (w₁ i.1) = (E₁ i.1 : ℂ) • w₁ i.1 :=
      schwinger_torus_dirac_square_eigen hK₁ N₁ hN₁ hFlux₁ i.1
    have h₂ : (D₂ * D₂) (w₂ i.2) = (E₂ i.2 : ℂ) • w₂ i.2 :=
      schwinger_torus_dirac_square_eigen hK₂ N₂ hN₂ hFlux₂ i.2
    dsimp only [w, E]
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_eq_id, LinearMap.id_apply, h₁, h₂,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← add_smul, Complex.ofReal_add]
  refine ⟨hD, ?_⟩
  obtain ⟨hOrtho, hTotal⟩ := tensor_orthonormal_total w₁ w₂
    (torusLandauSpinor_orthonormal hK₁ N₁ hN₁ hFlux₁)
    (torusLandauSpinor_orthonormal hK₂ N₂ hN₂ hFlux₂)
    (torusLandauSpinor_total hK₁ N₁ hN₁ hFlux₁)
    (torusLandauSpinor_total hK₂ N₂ hN₂ hFlux₂)
  let wH (i : I) : H := (w i : H)
  have hOrthoH : Orthonormal ℂ wH :=
    Orthonormal.comp_linearIsometry hOrtho (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := V))
  let basis : HilbertBasis I ℂ H := HilbertBasis.mk hOrthoH hTotal.ge
  have hBasis (i : I) : basis i = wH i := by simp only [basis, HilbertBasis.coe_mk]
  let f (i : I) := Real.exp (-s * E i)
  let f₁ := fun i => Real.exp (-s * E₁ i)
  let f₂ := fun i => Real.exp (-s * E₂ i)
  let Z₁ := (N₁ : ℝ) * (Real.cosh (K₁ * s) / Real.sinh (K₁ * s))
  let Z₂ := (N₂ : ℝ) * (Real.cosh (K₂ * s) / Real.sinh (K₂ * s))
  have hS₁ : HasSum f₁ Z₁ := schwinger_plane_spectral_sum K₁ s N₁ hK₁ hs
  have hS₂ : HasSum f₂ Z₂ := schwinger_plane_spectral_sum K₂ s N₂ hK₂ hs
  have hSum : HasSum f (Z₁ * Z₂) := by
    refine (hS₁.mul hS₂ (hS₁.summable.mul_of_nonneg hS₂.summable
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le))).congr_fun ?_
    intro i
    dsimp only [f, f₁, f₂, E]
    rw [← Real.exp_add]
    congr 1
    ring
  let T := HilbertBasis.diagonalOp basis (fun i => (f i : ℂ))
  have hSummable : Summable (fun i => ‖(f i : ℂ)‖) := by
    have hNorm (i : I) : ‖(f i : ℂ)‖ = f i := Complex.norm_of_nonneg (Real.exp_pos _).le
    simpa only [hNorm] using hSum.summable
  have hApply (i : I) : T (basis i) = (f i : ℂ) • basis i :=
    basis.diagonalOp_apply_basis _ hSummable i
  have hTrace : IsTraceClass T :=
    (isTraceClass_iff_summable_diagonal_weights basis _ hApply).mpr hSummable
  refine ⟨basis, T, hBasis, hApply, hTrace, ?_⟩
  have hTraceValue : hTrace.trace = ((Z₁ * Z₂ : ℝ) : ℂ) :=
    (hTrace.hasSum_complex_diagonal_weights basis _ hApply).unique (Complex.hasSum_ofReal.mpr hSum)
  have hL₀ : 0 < L₀ := Fact.out
  have hL₁ : 0 < L₁ := Fact.out
  have hL₂ : 0 < L₂ := Fact.out
  have hL₃ : 0 < L₃ := Fact.out
  have hN₁' : (N₁ : ℝ) = K₁ * L₀ * L₁ / (2 * Real.pi) := by
    apply (eq_div_iff (by positivity : (2 : ℝ) * Real.pi ≠ 0)).mpr
    nlinarith only [hFlux₁]
  have hN₂' : (N₂ : ℝ) = K₂ * L₂ * L₃ / (2 * Real.pi) := by
    apply (eq_div_iff (by positivity : (2 : ℝ) * Real.pi ≠ 0)).mpr
    nlinarith only [hFlux₂]
  rw [hTraceValue, ← Complex.ofReal_div, Complex.ofReal_inj]
  dsimp only [Z₁, Z₂]
  rw [hN₁', hN₂']
  field_simp [hL₀.ne', hL₁.ne', hL₂.ne', hL₃.ne', Real.pi_ne_zero] <;> ring


/-- Sending the second field to zero in the trace density yields the
pure magnetic heat factor, with four free spinor components. -/
theorem schwinger_pure_magnetic_heat_trace_limit (K s : ℝ) (hK : 0 < K) (hs : 0 < s) :
    Tendsto (fun k : ℝ => K * k / (4 * Real.pi ^ 2) *
      (Real.cosh (K * s) / Real.sinh (K * s)) * (Real.cosh (k * s) / Real.sinh (k * s)))
      (𝓝[>] 0) (𝓝 (4 / (4 * Real.pi * s) ^ 2 *
        (K * s * Real.cosh (K * s) / Real.sinh (K * s)))) := by
  have hDeriv : HasDerivAt (fun k : ℝ => Real.sinh (k * s)) s 0 := by
    simpa only [zero_mul, Real.cosh_zero, one_mul, mul_one] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const s).sinh
  have hSlope : Tendsto (fun k : ℝ => Real.sinh (k * s) / k) (𝓝[>] 0) (𝓝 s) := by
    simpa only [zero_add, zero_mul, mul_zero, Real.sinh_zero, sub_zero, smul_eq_mul, div_eq_mul_inv,
      mul_comm] using hDeriv.tendsto_slope_zero_right
  have hCosh : Tendsto (fun k : ℝ => Real.cosh (k * s)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun k : ℝ => Real.cosh (k * s)) :=
      Real.continuous_cosh.comp (continuous_id.mul continuous_const)
    simpa only [zero_mul, Real.cosh_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  let B := K / (4 * Real.pi ^ 2) * (Real.cosh (K * s) / Real.sinh (K * s))
  have hLim := (hCosh.div hSlope hs.ne').const_mul B
  have hEq : B * (1 / s) = 4 / (4 * Real.pi * s) ^ 2 *
      (K * s * Real.cosh (K * s) / Real.sinh (K * s)) := by
    dsimp only [B]
    field_simp [hs.ne', Real.pi_ne_zero] <;> ring
  rw [← hEq]
  apply hLim.congr
  intro k
  change B * (Real.cosh (k * s) / (Real.sinh (k * s) / k)) = _
  dsimp only [B]
  rw [div_div_eq_mul_div]
  ring


/-- The vacuum and charge terms are the constant and quadratic terms
of the normalized spectral heat factor. The first retained term is
`-x⁴/45`, yielding a locally integrable magnetic proper-time density
after the subtraction. -/
theorem schwinger_magnetic_heat_subtraction_limit :
    Tendsto (fun x : ℝ => (x * Real.cosh x / Real.sinh x - 1 - x ^ 2 / 3) / x ^ 4)
      (𝓝[>] 0) (𝓝 (-1 / 45)) := by
  let U (x : ℝ) := x * Real.cosh x - Real.sinh x
  let V (x : ℝ) := U x - (x ^ 2 / 3) * Real.sinh x
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hSinh : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add, Real.sinh_zero, Real.cosh_zero, sub_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero_right
  have hU (x : ℝ) : HasDerivAt U (x * Real.sinh x) x := by
    refine (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x)).congr_deriv ?_
    ring
  have hV (x : ℝ) : HasDerivAt V (-(x / 3) * U x) x := by
    refine ((hU x).sub ((((hasDerivAt_id' x).pow 2).div_const 3).mul
      (Real.hasDerivAt_sinh x))).congr_deriv ?_
    simp only [U, Pi.pow_apply]
    ring
  have hUzero : Tendsto U (𝓝[>] 0) (𝓝 0) := by
    have h := ((hU 0).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [U, zero_mul, Real.sinh_zero, sub_zero] using h
  have hVzero : Tendsto V (𝓝[>] 0) (𝓝 0) := by
    have h := ((hV 0).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [V, U] using h
  have hUquot : Tendsto (fun x => U x / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => x * Real.sinh x)
      (g' := fun x => 3 * x ^ 2)
    · exact Eventually.of_forall hU
    · exact Eventually.of_forall fun x => by
        convert ((hasDerivAt_id' x).pow 3) using 1 <;> norm_num [Pi.pow_apply]
    · exact hPos.mono fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ hx.ne')
    · exact hUzero
    · have hc : Continuous (fun x : ℝ => x ^ 3) := continuous_id.pow 3
      simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0)] using
        (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · have h := hSinh.div_const 3
      refine h.congr' (hPos.mono fun x hx => ?_)
      field_simp [hx.ne'] <;> ring
  have hVquot : Tendsto (fun x => V x / x ^ 5) (𝓝[>] 0) (𝓝 (-1 / 45)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => -(x / 3) * U x)
      (g' := fun x => 5 * x ^ 4)
    · exact Eventually.of_forall hV
    · exact Eventually.of_forall fun x => by
        convert ((hasDerivAt_id' x).pow 5) using 1 <;> norm_num [Pi.pow_apply]
    · exact hPos.mono fun x hx => mul_ne_zero (by norm_num) (pow_ne_zero _ hx.ne')
    · exact hVzero
    · have hc : Continuous (fun x : ℝ => x ^ 5) := continuous_id.pow 5
      simpa only [zero_pow (by decide : (5 : ℕ) ≠ 0)] using
        (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    · have h := hUquot.const_mul (-1 / 15 : ℝ)
      rw [show (-1 / 15 : ℝ) * (1 / 3) = -1 / 45 by norm_num] at h
      refine h.congr' (hPos.mono fun x hx => ?_)
      field_simp [hx.ne'] <;> ring
  have h := hVquot.div hSinh one_ne_zero
  simp only [div_one] at h
  refine h.congr' (hPos.mono fun x hx => ?_)
  change (V x / x ^ 5) / (Real.sinh x / x) = _
  dsimp only [V, U]
  field_simp [hx.ne', (Real.sinh_pos_iff.mpr hx).ne'] <;> ring


/-- The real proper-time mass factor and the vacuum and charge
subtractions applied to the pure magnetic spinor heat density. -/
noncomputable def schwingerMagneticProperTimeKernel (K : ℂ) (m : ℝ) (z : ℂ) : ℂ :=
  -(Complex.exp (-(m : ℂ) ^ 2 * z) / (8 * (Real.pi : ℂ) ^ 2 * z ^ 3)) *
    (K * z * Complex.cosh (K * z) / Complex.sinh (K * z) - 1 - (K * z) ^ 2 / 3)

/-- The real magnetic kernel is minus one half the mass-damped
spectral heat density divided by proper time, with the vacuum
density and quadratic charge term removed. -/
theorem schwinger_magnetic_kernel_from_heat_density (K m s : ℝ) (hs : 0 < s) :
    (schwingerMagneticProperTimeKernel (K : ℂ) m (s : ℂ)).re =
      -(Real.exp (-m ^ 2 * s) / (2 * s)) *
        (4 / (4 * Real.pi * s) ^ 2 * (K * s * Real.cosh (K * s) / Real.sinh (K * s)) -
          4 / (4 * Real.pi * s) ^ 2 - K ^ 2 / (12 * Real.pi ^ 2)) := by
  have hReal : schwingerMagneticProperTimeKernel (K : ℂ) m (s : ℂ) =
      ((-(Real.exp (-m ^ 2 * s) / (8 * Real.pi ^ 2 * s ^ 3)) *
        (K * s * Real.cosh (K * s) / Real.sinh (K * s) - 1 - (K * s) ^ 2 / 3) : ℝ) : ℂ) := by
    unfold schwingerMagneticProperTimeKernel
    push_cast <;> rfl
  rw [hReal, Complex.ofReal_re]
  by_cases hSinh : Real.sinh (K * s) = 0
  · simp only [hSinh, div_zero, mul_zero]
    field_simp [hs.ne', Real.pi_ne_zero] <;> ring
  · field_simp [hs.ne', Real.pi_ne_zero, hSinh] <;> ring

/-- The clockwise field rotation replaces the hyperbolic kernel by the
electric cotangent kernel and reverses the sign of the quadratic
subtraction. -/
theorem schwinger_magnetic_proper_time_rotate (b m : ℝ) (z : ℂ) :
    schwingerMagneticProperTimeKernel (-(b : ℂ) * Complex.I) m z =
      schwingerProperTimeKernel b m z := by
  unfold schwingerMagneticProperTimeKernel schwingerProperTimeKernel
  let x : ℂ := (b : ℂ) * z
  have hAngle : -(b : ℂ) * I * z = -(x * I) := by dsimp only [x]; ring
  have hRatio : (-(x * I)) * Complex.cosh (-(x * I)) / Complex.sinh (-(x * I)) =
      x * Complex.cos x / Complex.sin x := by
    rw [Complex.cosh_neg, Complex.sinh_neg, Complex.cosh_mul_I, Complex.sinh_mul_I]
    rw [neg_mul, neg_div_neg_eq]
    rw [mul_right_comm x I (Complex.cos x), mul_div_mul_right _ _ I_ne_zero]
  have hSquare : (-(x * I)) ^ 2 = -x ^ 2 := by
    rw [neg_sq, mul_pow, I_sq, mul_neg_one]
  change _ * ((-(b : ℂ) * I * z) * Complex.cosh (-(b : ℂ) * I * z) /
    Complex.sinh (-(b : ℂ) * I * z) - 1 - (-(b : ℂ) * I * z) ^ 2 / 3) =
      _ * (x * Complex.cos x / Complex.sin x - 1 + x ^ 2 / 3)
  rw [hAngle, hRatio, hSquare]
  ring


/-- The magnetic integrand has a clockwise boundary value at every
proper-time point off the electric poles. -/
theorem schwinger_electric_kernel_clockwise_boundary (b m : ℝ) (z : ℂ)
    (hz : Complex.sin ((b : ℂ) * z) ≠ 0) :
    Tendsto (fun ε : ℝ => schwingerMagneticProperTimeKernel
      ((ε : ℂ) - (b : ℂ) * Complex.I) m z) (𝓝[>] 0) (𝓝 (schwingerProperTimeKernel b m z)) := by
  let K : ℂ := -(b : ℂ) * I
  have hArg : Continuous (fun k : ℂ => k * z) := continuous_id.mul continuous_const
  have hNum : Continuous (fun k : ℂ => k * z * Complex.cosh (k * z)) :=
    hArg.mul (Complex.continuous_cosh.comp hArg)
  have hDen : Continuous (fun k : ℂ => Complex.sinh (k * z)) := Complex.continuous_sinh.comp hArg
  have hS : Complex.sinh (K * z) ≠ 0 := by
    rw [show K * z = -(((b : ℂ) * z) * I) by dsimp only [K]; ring,
      Complex.sinh_neg, Complex.sinh_mul_I]
    exact neg_ne_zero.mpr (mul_ne_zero hz I_ne_zero)
  have hPoly : Continuous (fun k : ℂ => (k * z) ^ 2 / 3) := (hArg.pow 2).div_const 3
  have hCont : ContinuousAt (fun k => schwingerMagneticProperTimeKernel k m z) K := by
    unfold schwingerMagneticProperTimeKernel
    exact continuousAt_const.mul (((hNum.continuousAt.div hDen.continuousAt hS).sub
      continuousAt_const).sub hPoly.continuousAt)
  have hPath : Tendsto (fun ε : ℝ => (ε : ℂ) - (b : ℂ) * I) (𝓝[>] 0) (𝓝 K) := by
    have hc : Continuous (fun ε : ℝ => (ε : ℂ) - (b : ℂ) * I) :=
      Complex.continuous_ofReal.sub continuous_const
    simpa only [K, Complex.ofReal_zero, zero_sub, neg_mul] using
      (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa only [Function.comp_def, K, schwinger_magnetic_proper_time_rotate] using hCont.tendsto.comp hPath

/-- The `n`-th positive-real pole of the continued heat factor moves
below the real axis when the field approaches (-i b) clockwise
from the positive real half-plane. -/
theorem schwinger_rotated_proper_time_pole_below (b ε : ℝ) (hb : 0 < b)
    (hε : 0 < ε) (n : ℕ) :
    let K := (ε : ℂ) - (b : ℂ) * Complex.I
    let z := -(((n + 1 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I / K
    Complex.sinh (K * z) = 0 ∧ 0 < z.re ∧ z.im < 0 := by
  dsimp only
  let a := (n + 1 : ℝ) * Real.pi
  let K : ℂ := (ε : ℂ) - (b : ℂ) * I
  let w : ℂ := -(a : ℂ) * I
  have ha : 0 < a := by dsimp only [a]; positivity
  have hKr : K.re = ε := by simp [K, Complex.mul_re]
  have hKi : K.im = -b := by simp [K, Complex.mul_im]
  have hwR : w.re = 0 := by simp [w, Complex.mul_re]
  have hwI : w.im = -a := by simp [w, Complex.mul_im]
  have hK : K ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hKr, Complex.zero_re] at h'
    exact hε.ne' h'
  have hSin : Complex.sin (a : ℂ) = 0 := by
    rw [← Complex.ofReal_sin]
    simpa only [a, Nat.cast_add, Nat.cast_one, Complex.ofReal_zero] using
      congrArg Complex.ofReal (Real.sin_nat_mul_pi (n + 1))
  change Complex.sinh (K * (w / K)) = 0 ∧ 0 < (w / K).re ∧ (w / K).im < 0
  refine ⟨?_, ?_, ?_⟩
  · have hKz : K * (w / K) = w := by field_simp [hK]
    rw [hKz, show w = -((a : ℂ) * I) by simp [w],
      Complex.sinh_neg, Complex.sinh_mul_I, hSin, zero_mul, neg_zero]
  · rw [Complex.div_re, hwR, hKr, hwI, hKi, zero_mul, zero_div, zero_add, neg_mul_neg]
    exact div_pos (mul_pos ha hb) (Complex.normSq_pos.mpr hK)
  · rw [Complex.div_im, hwR, hKr, hwI, hKi, zero_mul, zero_div, sub_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hε)
      (Complex.normSq_pos.mpr hK)

/-- On the clockwise approach the continued kernel has no proper-time
poles in the closed upper half-plane to the right of the origin. -/
theorem schwinger_clockwise_heat_denominator_ne_zero (b ε : ℝ) (hb : 0 < b)
    (hε : 0 < ε) (z : ℂ) (hz : 0 < z.re) (hzi : 0 ≤ z.im) :
    Complex.sinh (((ε : ℂ) - (b : ℂ) * Complex.I) * z) ≠ 0 := by
  let w := ((ε : ℂ) - (b : ℂ) * I) * z
  have hw : 0 < w.re := by
    dsimp only [w]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, mul_one, add_zero, zero_sub, neg_mul, sub_neg_eq_add]
    exact add_pos_of_pos_of_nonneg (mul_pos hε hz) (mul_nonneg hb.le hzi)
  intro h
  have he : Complex.exp w = Complex.exp (-w) := by
    change (Complex.exp w - Complex.exp (-w)) / 2 = 0 at h
    have he := (div_eq_zero_iff.mp h).resolve_right (by norm_num)
    exact sub_eq_zero.mp he
  have hNorm := congrArg (fun v : ℂ => ‖v‖) he
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at hNorm
  have := Real.exp_injective hNorm
  linarith only [this, hw]


open MeasureTheory

/-- Heat-regularized logarithm of a positive eigenvalue, with a lower
proper-time cutoff. Taking a difference cancels the common spectral
normalization. -/
noncomputable def schwingerEuclideanHeatLog (cutoff eigenvalue : ℝ) : ℝ :=
  -(∫ s in Set.Ioi cutoff, Real.exp (-s * eigenvalue) / s)

/-- The heat-regularized log of the mass-shifted actual two-plane Dirac
square is a trace-class diagonal operator. Its trace density is the
proper-time integral of the previously derived spectral heat density. -/
theorem schwinger_two_plane_euclidean_heat_log_trace
    {K₁ K₂ L₀ L₁ L₂ L₃ : ℝ} [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁)
    (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) (m cutoff : ℝ) (hm : 0 < m) (hCutoff : 0 < cutoff) :
    let I := (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂))
    let V := (TorusL2 K₁ L₀ L₁) ⊗[ℂ] (TorusL2 K₂ L₂ L₃)
    let H := UniformSpace.Completion V
    let w := fun i : I => torusLandauSpinor hK₁ N₁ hN₁ hFlux₁ i.1 ⊗ₜ[ℂ]
      torusLandauSpinor hK₂ N₂ hN₂ hFlux₂ i.2
    let E := fun i : I =>
      2 * K₁ * ((torusLandauBlock N₁ i.1).1 : ℝ) + 2 * K₂ * ((torusLandauBlock N₂ i.2).1 : ℝ)
    ∃ (basis : HilbertBasis I ℂ H) (T : H →L[ℂ] H),
      (∀ i, basis i = ((w i : V) : H)) ∧
      (∀ i, T (basis i) = (schwingerEuclideanHeatLog cutoff (m ^ 2 + E i) : ℂ) • basis i) ∧
      ∃ hTrace : IsTraceClass T,
        hTrace.trace / ((L₀ * L₁ * L₂ * L₃ : ℝ) : ℂ) =
          ((-(∫ s in Set.Ioi cutoff, Real.exp (-s * m ^ 2) / s *
            (K₁ * K₂ / (4 * Real.pi ^ 2) *
              (Real.cosh (K₁ * s) / Real.sinh (K₁ * s)) *
              (Real.cosh (K₂ * s) / Real.sinh (K₂ * s)))) : ℝ) : ℂ) := by

  dsimp only
  let I := (Bool × (ℕ × Fin N₁)) × (Bool × (ℕ × Fin N₂))
  let E₁ (i : Bool × (ℕ × Fin N₁)) : ℝ := 2 * K₁ * ((torusLandauBlock N₁ i).1 : ℝ)
  let E₂ (i : Bool × (ℕ × Fin N₂)) : ℝ := 2 * K₂ * ((torusLandauBlock N₂ i).1 : ℝ)
  let E (i : I) := E₁ i.1 + E₂ i.2
  let Z (s : ℝ) := (N₁ : ℝ) * (Real.cosh (K₁ * s) / Real.sinh (K₁ * s)) *
    ((N₂ : ℝ) * (Real.cosh (K₂ * s) / Real.sinh (K₂ * s)))
  have hSum (s : ℝ) (hs : 0 < s) : HasSum (fun i : I => Real.exp (-s * E i)) (Z s) := by
    have h₁ := schwinger_plane_spectral_sum K₁ s N₁ hK₁ hs
    have h₂ := schwinger_plane_spectral_sum K₂ s N₂ hK₂ hs
    refine (h₁.mul h₂ (h₁.summable.mul_of_nonneg h₂.summable
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le))).congr_fun ?_
    intro i
    dsimp only [E, E₁, E₂]
    rw [← Real.exp_add]
    congr 1
    ring
  have hE (i : I) : 0 ≤ E i := by dsimp only [E, E₁, E₂]; positivity
  obtain ⟨_, basis, _, hBasis, _, _, _⟩ :=
    schwinger_two_plane_euclidean_heat_trace hK₁ hK₂ N₁ N₂ hN₁ hN₂ hFlux₁ hFlux₂ cutoff hCutoff
  let μ := volume.restrict (Set.Ioi cutoff)
  let F (i : I) (s : ℝ) := Real.exp (-s * (m ^ 2 + E i)) / s
  let G (s : ℝ) := cutoff⁻¹ * Real.exp (-(m ^ 2) * s)
  let c (i : I) := Real.exp (-cutoff * E i)
  have hG : Integrable G μ := (exp_neg_integrableOn_Ioi cutoff (pow_pos hm 2)).const_mul cutoff⁻¹
  have hDom (i : I) (s : ℝ) (hs : s ∈ Set.Ioi cutoff) :
      0 ≤ F i s ∧ F i s ≤ c i * G s := by
    have hs' : cutoff < s := hs
    have hs₀ := hCutoff.trans hs'
    have hExp : Real.exp (-s * E i) ≤ c i := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg hs'.le) (hE i)
    have hInv : s⁻¹ ≤ cutoff⁻¹ := inv_anti₀ hCutoff hs'.le
    refine ⟨div_nonneg (Real.exp_pos _).le hs₀.le, ?_⟩
    have hSplit : Real.exp (-s * (m ^ 2 + E i)) =
        Real.exp (-s * E i) * Real.exp (-(m ^ 2) * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [F, G]
    rw [hSplit, div_eq_mul_inv]
    calc
      _ = (Real.exp (-s * E i) * s⁻¹) * Real.exp (-(m ^ 2) * s) := by ring
      _ ≤ (c i * cutoff⁻¹) * Real.exp (-(m ^ 2) * s) := by
        gcongr
      _ = _ := by ring
  have hFi (i : I) : Integrable (F i) μ := by
    apply (hG.const_mul (c i)).mono'
    · exact (show Measurable (F i) by unfold F; fun_prop).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
      simpa only [Real.norm_of_nonneg (hDom i s hs).1] using (hDom i s hs).2
  have hNorm (i : I) : (∫ s, ‖F i s‖ ∂μ) ≤ c i * (∫ s, G s ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hFi i).norm (hG.const_mul (c i))
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
    simpa only [Real.norm_of_nonneg (hDom i s hs).1] using (hDom i s hs).2
  have hSN : Summable (fun i : I => ∫ s, ‖F i s‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun s => norm_nonneg (F i s)))
      hNorm
    exact (hSum cutoff hCutoff).summable.mul_right _
  let d (i : I) := schwingerEuclideanHeatLog cutoff (m ^ 2 + E i)
  have hSN' : Summable (fun i : I => ‖(d i : ℂ)‖) := by
    apply Summable.of_nonneg_of_le (fun i => norm_nonneg (d i : ℂ)) _ hSN
    intro i
    rw [Complex.norm_real, show d i = -(∫ s, F i s ∂μ) from rfl, norm_neg]
    exact norm_integral_le_integral_norm _
  let T := HilbertBasis.diagonalOp basis (fun i => (d i : ℂ))
  have hT (i : I) : T (basis i) = (d i : ℂ) • basis i :=
    basis.diagonalOp_apply_basis _ hSN' i
  have hTrace : IsTraceClass T :=
    (isTraceClass_iff_summable_diagonal_weights basis _ hT).mpr hSN'
  refine ⟨basis, T, hBasis, hT, hTrace, ?_⟩
  have hTraceValue : hTrace.trace = ((-(∫ s, ∑' i : I, F i s ∂μ) : ℝ) : ℂ) := by
    calc
      _ = ∑' i, (d i : ℂ) :=
        (hTrace.hasSum_complex_diagonal_weights basis _ hT).tsum_eq.symm
      _ = ((∑' i, d i : ℝ) : ℂ) := (Complex.ofReal_tsum d).symm
      _ = _ := by
        change ((∑' i, -(∫ s, F i s ∂μ) : ℝ) : ℂ) = _
        rw [tsum_neg, integral_tsum_of_summable_integral_norm hFi hSN]
  have hIntegrands : (fun s => ∑' i : I, F i s) =ᵐ[μ]
      fun s => (Real.exp (-s * m ^ 2) / s) * Z s := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
    have hSplit (i : I) : F i s = (Real.exp (-s * m ^ 2) / s) * Real.exp (-s * E i) := by
      dsimp only [F]
      rw [show -s * (m ^ 2 + E i) = -s * m ^ 2 + -s * E i by ring, Real.exp_add]
      rw [div_mul_eq_mul_div]
    simp_rw [hSplit]
    rw [tsum_mul_left, (hSum s (hCutoff.trans hs)).tsum_eq]
  rw [hTraceValue, integral_congr_ae hIntegrands, ← Complex.ofReal_div, Complex.ofReal_inj]
  let vol : ℝ := L₀ * L₁ * L₂ * L₃
  have h₀ : 0 < L₀ := Fact.out
  have h₁ : 0 < L₁ := Fact.out
  have h₂ : 0 < L₂ := Fact.out
  have h₃ : 0 < L₃ := Fact.out
  change -(∫ s, (Real.exp (-s * m ^ 2) / s) * Z s ∂μ) / vol = _
  rw [neg_div, ← integral_div]
  apply congrArg Neg.neg
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  have hN₁' : (N₁ : ℝ) = K₁ * L₀ * L₁ / (2 * Real.pi) := by
    apply (eq_div_iff (by positivity : (2 : ℝ) * Real.pi ≠ 0)).mpr
    nlinarith only [hFlux₁]
  have hN₂' : (N₂ : ℝ) = K₂ * L₂ * L₃ / (2 * Real.pi) := by
    apply (eq_div_iff (by positivity : (2 : ℝ) * Real.pi ≠ 0)).mpr
    nlinarith only [hFlux₂]
  dsimp only [Z, vol]
  rw [hN₁', hN₂']
  field_simp [h₀.ne', h₁.ne', h₂.ne', h₃.ne', Real.pi_ne_zero] <;> ring

/-- The spinor heat density per four-volume, using either positive
flux in each plane before taking the weak-field limits. -/
noncomputable def schwingerEuclideanHeatDensity (K₁ K₂ s : ℝ) : ℝ :=
  (K₁ * Real.cosh (K₁ * s) / Real.sinh (K₁ * s)) *
    (K₂ * Real.cosh (K₂ * s) / Real.sinh (K₂ * s)) / (4 * Real.pi ^ 2)

/-- At fixed positive proper-time cutoff, first subtract the weak-field
vacuum trace density from the magnetic trace density. Sending the
spectator and reference fields to zero after the explicit charge
subtraction gives the magnetic proper-time integral. The two heat
densities are those of the regulated Dirac-square trace logarithms. -/
theorem schwinger_euclidean_relative_heat_log_limit (K m cutoff : ℝ)
    (hK : 0 < K) (hm : 0 < m) (hCutoff : 0 < cutoff) :
    Tendsto (fun k : ℝ => ∫ s in Set.Ioi cutoff,
      -(Real.exp (-s * m ^ 2) / (2 * s)) *
        (schwingerEuclideanHeatDensity K k s - schwingerEuclideanHeatDensity k k s -
          K ^ 2 / (12 * Real.pi ^ 2))) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in Set.Ioi cutoff, (schwingerMagneticProperTimeKernel (K : ℂ) m (s : ℂ)).re)) := by

  let μ := volume.restrict (Set.Ioi cutoff)
  let X (k s : ℝ) := k * Real.cosh (k * s) / Real.sinh (k * s)
  let w (s : ℝ) := -(Real.exp (-s * m ^ 2) / (2 * s))
  let c := K ^ 2 / (12 * Real.pi ^ 2)
  let C := (((K + cutoff⁻¹) * (1 + cutoff⁻¹) + (1 + cutoff⁻¹) ^ 2) /
    (4 * Real.pi ^ 2) + c) / (2 * cutoff)
  have hX (k s : ℝ) (hk : 0 < k) (hs : 0 < s) :
      0 ≤ X k s ∧ X k s ≤ k + s⁻¹ := by
    have hy := mul_pos hk hs
    have hSinh := Real.sinh_pos_iff.mpr hy
    have hCosh : Real.cosh (k * s) ≤ Real.sinh (k * s) + 1 := by
      have h := Real.cosh_sub_sinh (x := k * s)
      have h' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)
      linarith only [h, h']
    refine ⟨div_nonneg (mul_nonneg hk.le (Real.cosh_pos _).le) hSinh.le, ?_⟩
    have hLower := Real.self_le_sinh_iff.mpr hy.le
    calc
      X k s ≤ (k * (Real.sinh (k * s) + 1)) / Real.sinh (k * s) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCosh hk.le) hSinh.le
      _ = k + k / Real.sinh (k * s) := by field_simp [hSinh.ne'] <;> ring
      _ ≤ k + k / (k * s) := add_le_add_right (div_le_div_of_nonneg_left hk.le hy hLower) k
      _ = k + s⁻¹ := by field_simp [hk.ne', hs.ne'] <;> ring
  have hXT (s : ℝ) (hs : 0 < s) :
      Tendsto (fun k : ℝ => X k s) (𝓝[>] 0) (𝓝 s⁻¹) := by
    have hDeriv : HasDerivAt (fun k : ℝ => Real.sinh (k * s)) s 0 := by
      simpa only [zero_mul, Real.cosh_zero, one_mul, mul_one] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const s).sinh
    have hSlope : Tendsto (fun k : ℝ => Real.sinh (k * s) / k) (𝓝[>] 0) (𝓝 s) := by
      simpa only [zero_add, zero_mul, mul_zero, Real.sinh_zero, sub_zero, smul_eq_mul,
        div_eq_mul_inv, mul_comm] using hDeriv.tendsto_slope_zero_right
    have hCosh : Tendsto (fun k : ℝ => Real.cosh (k * s)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun k : ℝ => Real.cosh (k * s)) :=
        Real.continuous_cosh.comp (continuous_id.mul continuous_const)
      simpa only [zero_mul, Real.cosh_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have ht := hCosh.div hSlope hs.ne'
    rw [one_div] at ht
    refine ht.congr fun k => ?_
    dsimp only [X]
    change Real.cosh (k * s) / (Real.sinh (k * s) / k) =
      k * Real.cosh (k * s) / Real.sinh (k * s)
    rw [div_div_eq_mul_div, mul_comm]
  have hMeas (k : ℝ) : Measurable (fun s : ℝ => w s *
      (schwingerEuclideanHeatDensity K k s - schwingerEuclideanHeatDensity k k s - c)) := by
    unfold w c schwingerEuclideanHeatDensity
    fun_prop
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun s => C * Real.exp (-(m ^ 2) * s))
  · exact Eventually.of_forall fun k => (hMeas k).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      (gt_mem_nhds Real.zero_lt_one).filter_mono nhdsWithin_le_nhds] with k hk hk₁
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
    have hk' : 0 < k := hk
    have hs' := hCutoff.trans (show cutoff < s from hs)
    have hInv := inv_anti₀ hCutoff (show cutoff < s from hs).le
    have hXK := hX K s hK hs'
    have hXk := hX k s hk' hs'
    have hKcutoff : X K s ≤ K + cutoff⁻¹ := hXK.2.trans (add_le_add_right hInv K)
    have hkcutoff : X k s ≤ 1 + cutoff⁻¹ := hXk.2.trans (add_le_add hk₁.le hInv)
    have h₁ : schwingerEuclideanHeatDensity K k s ≤
        (K + cutoff⁻¹) * (1 + cutoff⁻¹) / (4 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right (mul_le_mul hKcutoff hkcutoff hXk.1 (by positivity)) (by positivity)
    have h₂ : schwingerEuclideanHeatDensity k k s ≤
        (1 + cutoff⁻¹) ^ 2 / (4 * Real.pi ^ 2) := by
      rw [pow_two]
      exact div_le_div_of_nonneg_right (mul_le_mul hkcutoff hkcutoff hXk.1 (by positivity)) (by positivity)
    have h0₁ : 0 ≤ schwingerEuclideanHeatDensity K k s :=
      div_nonneg (mul_nonneg hXK.1 hXk.1) (by positivity)
    have h0₂ : 0 ≤ schwingerEuclideanHeatDensity k k s :=
      div_nonneg (mul_nonneg hXk.1 hXk.1) (by positivity)
    have h0c : 0 ≤ c := by dsimp only [c]; positivity
    have hw : ‖w s‖ ≤ Real.exp (-(m ^ 2) * s) / (2 * cutoff) := by
      dsimp only [w]
      rw [norm_neg, Real.norm_of_nonneg (by positivity),
        show -s * m ^ 2 = -(m ^ 2) * s by ring]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos two_pos hCutoff)
        (mul_le_mul_of_nonneg_left (show cutoff < s from hs).le two_pos.le)
    have hDiff : ‖schwingerEuclideanHeatDensity K k s -
        schwingerEuclideanHeatDensity k k s - c‖ ≤
        ((K + cutoff⁻¹) * (1 + cutoff⁻¹) + (1 + cutoff⁻¹) ^ 2) / (4 * Real.pi ^ 2) + c := by
      refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
      rw [Real.norm_of_nonneg h0₁, Real.norm_of_nonneg h0₂, Real.norm_of_nonneg h0c, add_div]
      exact add_le_add_left (add_le_add h₁ h₂) c
    change ‖w s * (schwingerEuclideanHeatDensity K k s -
      schwingerEuclideanHeatDensity k k s - c)‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul hw hDiff (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [C]
    ring
  · exact (exp_neg_integrableOn_Ioi cutoff (pow_pos hm 2)).const_mul C
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs => ?_)
    have hs' := hCutoff.trans (show cutoff < s from hs)
    have h1 := ((hXT s hs').const_mul (X K s)).div_const (4 * Real.pi ^ 2)
    have h2 := ((hXT s hs').mul (hXT s hs')).div_const (4 * Real.pi ^ 2)
    have h := ((h1.sub h2).sub_const c).const_mul (w s)
    have hValue : w s * (X K s * s⁻¹ / (4 * Real.pi ^ 2) -
        s⁻¹ * s⁻¹ / (4 * Real.pi ^ 2) - c) =
          (schwingerMagneticProperTimeKernel (K : ℂ) m (s : ℂ)).re := by
      rw [schwinger_magnetic_kernel_from_heat_density K m s hs']
      dsimp only [X, w, c]
      rw [show -s * m ^ 2 = -m ^ 2 * s by ring]
      field_simp [hs'.ne', Real.pi_ne_zero, (Real.sinh_pos_iff.mpr (mul_pos hK hs')).ne'] <;> ring
    rw [← hValue]
    exact h

end Coelestis.QuantumFieldTheory
