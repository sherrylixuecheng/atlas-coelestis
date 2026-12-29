import Coelestis.GeneralRelativity.NullCutRaychaudhuriArea

/-!
# GR-27 · Screen metric as the pullback of `g` along the generator flow

The cuts of the horizon are carried along the null generators. A tangent vector to the first cut,
dragged by the generator flow, obeys the linearized flow equation `E′ = ∂k · E`. For a `C²` family
`F(y, s)` of generators these vectors are `∂_y F`
(`screen_transport_of_generator_family`, symmetry of second derivatives). The screen metric of
the cut at affine time `s` is then the pullback `h = Eᵀ g E`.

For a null geodesic field `k` this module proves `½ tr(h⁻¹ h′) = ∇ₐ kᵃ` between the cuts. It is the
coordinate form of `θ = ½ q^{ab} ℒ_k q_ab`. The steps are:

* `lowered_covD_add_transpose`: `g∇k + (g∇k)ᵀ = g∂k + (g∂k)ᵀ + k(g)`, metric compatibility of
  the Christoffel symbols;
* `screen_pairing_hasDerivAt`: `d/ds g(u, w) = g(u, ∇_w k) + g(w, ∇_u k)` for transported `u, w`;
  hence `h′ = Eᵀ L E + (Eᵀ L E)ᵀ` with `L = g∇k`;
* `screen_null_orthogonal`: transported vectors that start orthogonal to `k` stay orthogonal,
  because `k` is null and geodesic;
* `trace_eq_screen_trace`: with `∇k` annihilating `k` on both sides, an auxiliary vector `N` with
  `g(k, N) = -1` and `g(N, E) = 0` completes `(k, N, E)` to a basis, and
  `tr ∇k = tr(h⁻¹ Eᵀ L E)`. Here `card ι + 2 = n`, and `N` is derived from the Lorentzian frame;
* `expansion_eq_pullback_screenExpansion`: the pointwise identity.

`null_cut_area_le_of_null_generators_pullback` removes the inputs `hScreenExpansion`,
`hMetricContinuous` and `hMetricDeriv` of `null_cut_area_le_of_null_generators_screen_metric`.
`null_cut_area_le_of_generator_family` states the result for a `C²` family of generators. Its
remaining hypotheses are these:

* Lorentzian coordinate metric with a smooth null geodesic field on one chart;
* the generators stay in the chart for all `s ≥ 0`;
* `k` is nonvanishing and rotation-free, with `R(k, k) ≥ 0`;
* the first cut is orthogonal to the generators;
* `det h > 0` between the cuts;
* integrability of the areas.

The host theorems are unchanged. Rotation-freeness is used only for the Raychaudhuri step. The
identification of `θ` does not need it.

Not covered: the event horizon from asymptotic predictability, future completeness across charts,
and cuts with new or joining generators.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- Trace of a linear map that annihilates a null vector `k` on both sides, computed on a screen
spanned by the columns of `E`. -/
theorem trace_eq_screen_trace {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hDim : Fintype.card ι + 2 = n) {G M : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G)
    {k N : Fin n → ℝ} (E : Matrix (Fin n) ι ℝ)
    (hMk : M *ᵥ k = 0) (hkM : (G *ᵥ k) ᵥ* M = 0)
    (hkk : k ⬝ᵥ (G *ᵥ k) = 0) (hkN : k ⬝ᵥ (G *ᵥ N) = -1)
    (hkE : Eᵀ *ᵥ (G *ᵥ k) = 0) (hNE : Eᵀ *ᵥ (G *ᵥ N) = 0)
    (hh : IsUnit (Eᵀ * G * E).det) :
    M.trace = ((Eᵀ * G * E)⁻¹ * (Eᵀ * (G * M) * E)).trace := by
  set K : Matrix (Fin n) (Fin 2) ℝ := (Matrix.of ![k, N])ᵀ with hK
  set F : Matrix (Fin n) (Fin 2 ⊕ ι) ℝ := fromCols K E with hF
  set c : ℝ := N ⬝ᵥ (G *ᵥ N) with hc
  have hGs (a b : Fin n) : G b a = G a b := by rw [← transpose_apply G a b, hG]
  have hGv (a b : Fin n → ℝ) : a ⬝ᵥ (G *ᵥ b) = b ⬝ᵥ (G *ᵥ a) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hGs]; ring
  have hNk : N ⬝ᵥ (G *ᵥ k) = -1 := by rw [hGv]; exact hkN
  have hRow (i : Fin 2) : Kᵀ i = ![k, N] i := rfl
  -- the four blocks of `Fᵀ G F`
  have hKGE : Kᵀ * G * E = 0 := by
    ext i A
    rw [mul_mul_apply, hRow, hGv]
    fin_cases i
    · exact congrFun hkE A
    · exact congrFun hNE A
  have hEGK : Eᵀ * G * K = 0 := by
    have : Eᵀ * G * K = (Kᵀ * G * E)ᵀ := by
      simp only [transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]
    rw [this, hKGE, transpose_zero]
  set A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, c] with hA
  have hKGK : Kᵀ * G * K = A := by
    ext i j
    rw [mul_mul_apply, hRow]
    rw [hRow]
    fin_cases i <;> fin_cases j
    · exact hkk
    · exact hkN
    · exact hNk
    · rfl
  set h := Eᵀ * G * E with hhdef
  have hQ : Fᵀ * G * F = fromBlocks A 0 0 h := by
    rw [hF, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, hKGK, hKGE, hEGK]
  set Ainv : Matrix (Fin 2) (Fin 2) ℝ := !![-c, -1; -1, 0] with hAinv
  have hAinvA : Ainv * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA, hAinv]
  have hAunit : IsUnit A := (isUnit_iff_isUnit_det A).mpr (by simp [hA, det_fin_two_of])
  have hAinv' : A⁻¹ = Ainv := inv_eq_left_inv hAinvA
  have hhunit : IsUnit h := (isUnit_iff_isUnit_det h).mpr hh
  have hQinv : (Fᵀ * G * F)⁻¹ = fromBlocks A⁻¹ 0 0 h⁻¹ := by
    rw [hQ, inv_fromBlocks_zero₂₁_of_isUnit_iff A 0 h ⟨fun _ => hhunit, fun _ => hAunit⟩]
    simp
  have hLeft : (Fᵀ * G * F)⁻¹ * (Fᵀ * G * F) = 1 := by
    rw [hQinv, hQ, fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hAunit),
      Matrix.nonsing_inv_mul _ hh]
  have hCard : Fintype.card (Fin 2 ⊕ ι) = Fintype.card (Fin n) := by
    simp [Fintype.card_sum, ← hDim, add_comm]
  have hRight : F * ((Fᵀ * G * F)⁻¹ * Fᵀ * G) = 1 := by
    rw [← mul_eq_one_comm_of_card_eq _ _ _ hCard]
    rw [← hLeft]; simp only [Matrix.mul_assoc]
  have hTr : M.trace = ((Fᵀ * G * F)⁻¹ * (Fᵀ * (G * M) * F)).trace := by
    calc M.trace = (F * ((Fᵀ * G * F)⁻¹ * Fᵀ * G) * M).trace := by rw [hRight, Matrix.one_mul]
      _ = (F * ((Fᵀ * G * F)⁻¹ * Fᵀ * G * M)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Fᵀ * G * F)⁻¹ * Fᵀ * G * M * F).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hTr, hQinv, hF, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols, fromBlocks_multiply,
    trace_fromBlocks]
  simp only [Matrix.zero_mul, add_zero, zero_add]
  have hC : (A⁻¹ * (Kᵀ * (G * M) * K)).trace = 0 := by
    have hMk' : (G * M) *ᵥ k = 0 := by rw [← mulVec_mulVec, hMk, mulVec_zero]
    have hkM' : k ᵥ* (G * M) = 0 := by
      have hkG : k ᵥ* G = G *ᵥ k := by rw [← mulVec_transpose, hG]
      rw [← vecMul_vecMul, hkG, hkM]
    have hCi0 (i : Fin 2) : (Kᵀ * (G * M) * K) i 0 = 0 := by
      rw [mul_mul_apply, hRow]; rw [hRow]
      simp [hMk']
    have hC0j (j : Fin 2) : (Kᵀ * (G * M) * K) 0 j = 0 := by
      rw [mul_mul_apply, hRow, dotProduct_mulVec]
      simp [hkM']
    rw [hAinv']
    simp [Matrix.trace, Fin.sum_univ_two, vecMul, dotProduct, hCi0, hC0j, hAinv]
  rw [hC, zero_add]


/-- `g ∇k + (g ∇k)ᵀ = g ∂k + (g ∂k)ᵀ + k(g)`: the symmetrized lowered covariant derivative of a field
is the Lie derivative of the coordinate metric along it (metric compatibility of the Christoffel
symbols). -/
theorem lowered_covD_add_transpose {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (v : (Fin n → ℝ) → Fin n → ℝ) (hg : IsCoordMetric g U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    g y * covDMat g v y + (g y * covDMat g v y)ᵀ =
      g y * Matrix.of (fun a d => pd d (fun z => v z a) y) +
        (g y * Matrix.of (fun a d => pd d (fun z => v z a) y))ᵀ +
        Matrix.of (fun a b => ∑ c, v y c * pd c (fun z => g z a b) y) := by
  have hLow (a b : Fin n) :
      ∑ c, g y a c * ∑ d, christoffel g c b d y * v y d =
        ∑ d, v y d * christoffelFirst g a b d y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← hg.lower_christoffel hy a b d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  ext a b
  simp only [Matrix.add_apply, transpose_apply, Matrix.mul_apply, covDMat, of_apply, covD,
    mul_add, Finset.sum_add_distrib, hLow]
  have hPair (d : Fin n) : christoffelFirst g a b d y + christoffelFirst g b a d y =
      pd d (fun z => g z a b) y := by
    unfold christoffelFirst
    rw [hg.pd_symm hy d b a]
    ring
  have hSum : ∑ d, v y d * christoffelFirst g a b d y + ∑ d, v y d * christoffelFirst g b a d y =
      ∑ c, v y c * pd c (fun z => g z a b) y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by rw [← hPair d]; ring
  linear_combination hSum

/-- Pure algebra behind the pairing derivative. -/
theorem pairing_rate_algebra {n : ℕ} {G D G' L : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G)
    (hL : L + Lᵀ = G * D + (G * D)ᵀ + G') (u w : Fin n → ℝ) :
    (D *ᵥ u) ⬝ᵥ (G *ᵥ w) + u ⬝ᵥ (G' *ᵥ w) + u ⬝ᵥ (G *ᵥ (D *ᵥ w)) =
      u ⬝ᵥ (L *ᵥ w) + w ⬝ᵥ (L *ᵥ u) := by
  have e1 : w ⬝ᵥ (L *ᵥ u) = u ⬝ᵥ (Lᵀ *ᵥ w) := by
    rw [mulVec_transpose, dotProduct_comm u, dotProduct_mulVec]
  have e2 : (D *ᵥ u) ⬝ᵥ (G *ᵥ w) = u ⬝ᵥ ((G * D)ᵀ *ᵥ w) := by
    rw [transpose_mul, hG, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm u,
      ← dotProduct_mulVec]
    exact dotProduct_comm _ _
  have e3 : u ⬝ᵥ (L *ᵥ w) + u ⬝ᵥ (Lᵀ *ᵥ w) = u ⬝ᵥ ((L + Lᵀ) *ᵥ w) := by
    rw [add_mulVec, dotProduct_add]
  rw [e1, e2, e3, hL]
  simp only [add_mulVec, dotProduct_add, ← mulVec_mulVec]
  ring

/-- Along an integral curve `γ` of `k`, two vector fields `u`, `w` transported by the linearized
flow (`u′ = ∂k · u`) have `d/ds g(u, w) = g(u, ∇_w k) + g(w, ∇_u k)`. -/
theorem screen_pairing_hasDerivAt {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hg : IsCoordMetric g U)
    {γ : ℝ → Fin n → ℝ} {s : ℝ} (hγU : γ s ∈ U) (hγ : HasDerivAt γ (v (γ s)) s)
    {u w : ℝ → Fin n → ℝ}
    (hu : ∀ a, HasDerivAt (fun r => u r a) (∑ d, pd d (fun z => v z a) (γ s) * u s d) s)
    (hw : ∀ a, HasDerivAt (fun r => w r a) (∑ d, pd d (fun z => v z a) (γ s) * w s d) s) :
    HasDerivAt (fun r => u r ⬝ᵥ (g (γ r) *ᵥ w r))
      (u s ⬝ᵥ ((g (γ s) * covDMat g v (γ s)) *ᵥ w s) +
        w s ⬝ᵥ ((g (γ s) * covDMat g v (γ s)) *ᵥ u s)) s := by
  set y := γ s with hy
  set D : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun a d => pd d (fun z => v z a) y) with hD
  set G' : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of (fun a b => ∑ c, v y c * pd c (fun z => g z a b) y) with hG'
  have hgd (a b : Fin n) : HasDerivAt (fun r => g (γ r) a b) (G' a b) s :=
    ((differentiableAt_of_contDiffOn (hg.smooth a b) hg.isOpen hγU).hasFDerivAt.comp_hasDerivAt
      s hγ).congr_deriv (by rw [clm_apply_eq_sum]; rfl)
  have hu' (a : Fin n) : HasDerivAt (fun r => u r a) ((D *ᵥ u s) a) s := hu a
  have hw' (a : Fin n) : HasDerivAt (fun r => w r a) ((D *ᵥ w s) a) s := hw a
  have hF : (fun r => u r ⬝ᵥ (g (γ r) *ᵥ w r)) =
      fun r => ∑ a, ∑ b, u r a * (g (γ r) a b * w r b) := by
    funext r
    simp only [dotProduct, mulVec, Finset.mul_sum]
  have hSums (U' W' u₀ w₀ : Fin n → ℝ) (G₀ G₁ : Matrix (Fin n) (Fin n) ℝ) :
      ∑ a, ∑ b, (U' a * (G₀ a b * w₀ b) + u₀ a * (G₁ a b * w₀ b + G₀ a b * W' b)) =
        U' ⬝ᵥ (G₀ *ᵥ w₀) + u₀ ⬝ᵥ (G₁ *ᵥ w₀) + u₀ ⬝ᵥ (G₀ *ᵥ W') := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    ring
  have hTerm (a b : Fin n) : HasDerivAt (fun r => u r a * (g (γ r) a b * w r b))
      ((D *ᵥ u s) a * (g y a b * w s b) +
        u s a * (G' a b * w s b + g y a b * (D *ᵥ w s) b)) s :=
    (hu' a).mul ((hgd a b).mul (hw' b))
  rw [hF]
  refine (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => hTerm a b).congr_deriv ?_
  rw [hSums]
  exact pairing_rate_algebra (hg.symm y hγU) (lowered_covD_add_transpose v hg hγU) _ _

/-- Along an integral curve of `k`, the field `k` itself is transported by the linearized flow. -/
theorem generator_field_hasDerivAt {n : ℕ} {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ}
    (hU : IsOpen U) (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U) {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hγU : γ s ∈ U) (hγ : HasDerivAt γ (v (γ s)) s) (a : Fin n) :
    HasDerivAt (fun r => v (γ r) a) (∑ d, pd d (fun z => v z a) (γ s) * v (γ s) d) s :=
  ((differentiableAt_of_contDiffOn (hv a) hU hγU).hasFDerivAt.comp_hasDerivAt s hγ).congr_deriv
    (by rw [clm_apply_eq_sum]; exact Finset.sum_congr rfl fun d _ => mul_comm _ _)

/-- A transported vector that starts orthogonal to a null geodesic generator stays orthogonal. -/
theorem screen_null_orthogonal {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hg : IsCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0)
    {γ : ℝ → Fin n → ℝ} {u : ℝ → Fin n → ℝ}
    (hγU : ∀ s, 0 ≤ s → γ s ∈ U) (hγ : ∀ s, 0 ≤ s → HasDerivAt γ (v (γ s)) s)
    (hu : ∀ s, 0 ≤ s → ∀ a,
      HasDerivAt (fun r => u r a) (∑ d, pd d (fun z => v z a) (γ s) * u s d) s)
    (hStart : v (γ 0) ⬝ᵥ (g (γ 0) *ᵥ u 0) = 0) {T : ℝ} (hT : 0 ≤ T) :
    v (γ T) ⬝ᵥ (g (γ T) *ᵥ u T) = 0 := by
  have hDeriv (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun r => v (γ r) ⬝ᵥ (g (γ r) *ᵥ u r)) 0 s := by
    refine (screen_pairing_hasDerivAt hg (hγU s hs) (hγ s hs)
      (generator_field_hasDerivAt hg.isOpen hv (hγU s hs) (hγ s hs)) (hu s hs)).congr_deriv ?_
    obtain ⟨hMk, hkM⟩ := covDMat_null hg hv hgeo hnull (hγU s hs)
    have hkG : v (γ s) ᵥ* g (γ s) = g (γ s) *ᵥ v (γ s) := by
      rw [← mulVec_transpose, hg.symm _ (hγU s hs)]
    have t1 : v (γ s) ⬝ᵥ ((g (γ s) * covDMat g v (γ s)) *ᵥ u s) = 0 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, hkG, dotProduct_mulVec, hkM, zero_dotProduct]
    have t2 : u s ⬝ᵥ ((g (γ s) * covDMat g v (γ s)) *ᵥ v (γ s)) = 0 := by
      rw [← mulVec_mulVec, hMk, mulVec_zero, dotProduct_zero]
    rw [t1, t2, add_zero]
  have hConst := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (f := fun r => v (γ r) ⬝ᵥ (g (γ r) *ᵥ u r))
    (fun r hr => (hDeriv r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => (hDeriv r hr.1).hasDerivWithinAt) T ⟨hT, le_rfl⟩
  simpa [hStart] using hConst

/-- **Screen expansion of the pulled-back metric.** At a point where `k ≠ 0` is a null geodesic
field and the columns of `E` span a screen orthogonal to `k` with nondegenerate induced metric
`h = Eᵀ g E`, the expansion `∇ₐkᵃ` equals `½ tr(h⁻¹ h′)` for the rate
`h′ = Eᵀ (g∇k) E + (Eᵀ (g∇k) E)ᵀ` of `h` under the linearized flow. -/
theorem expansion_eq_pullback_screenExpansion {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    {y : Fin n → ℝ} (hy : y ∈ U) (hTangent : v y ≠ 0) (E : Matrix (Fin n) ι ℝ)
    (hScreenNull : Eᵀ *ᵥ (g y *ᵥ v y) = 0) (hNondeg : IsUnit (Eᵀ * g y * E).det) :
    expansion g v y = screenExpansion (Eᵀ * g y * E)
      (Eᵀ * (g y * covDMat g v y) * E + (Eᵀ * (g y * covDMat g v y) * E)ᵀ) := by
  have hG : (g y)ᵀ = g y := hgL.1.symm y hy
  obtain ⟨P, hP, hgy⟩ := hgL.2 y hy
  obtain ⟨N₀, -, hkN₀⟩ := exists_aux_null_of_lorentzian hP hgy hTangent (hnull y hy)
  obtain ⟨hMk, hkM⟩ := covDMat_null hgL.1 hv hgeo hnull hy
  set h := Eᵀ * g y * E with hh
  set N := N₀ - E *ᵥ (h⁻¹ *ᵥ (Eᵀ *ᵥ (g y *ᵥ N₀))) with hN
  have hkG : v y ᵥ* g y = g y *ᵥ v y := by rw [← mulVec_transpose, hG]
  have hhz (z : ι → ℝ) : Eᵀ *ᵥ (g y *ᵥ (E *ᵥ z)) = h *ᵥ z := by
    rw [hh, ← mulVec_mulVec, ← mulVec_mulVec]
  have hNE : Eᵀ *ᵥ (g y *ᵥ N) = 0 := by
    rw [hN, mulVec_sub, mulVec_sub, hhz]
    simp only [mulVec_mulVec]
    rw [← Matrix.mul_assoc, mul_nonsing_inv h hNondeg, Matrix.one_mul, sub_self]
  have hkN : v y ⬝ᵥ (g y *ᵥ N) = -1 := by
    have hZero (z : ι → ℝ) : v y ⬝ᵥ (g y *ᵥ (E *ᵥ z)) = 0 := by
      rw [dotProduct_mulVec, hkG, dotProduct_mulVec, ← mulVec_transpose, hScreenNull,
        zero_dotProduct]
    rw [hN, mulVec_sub, dotProduct_sub, hZero, sub_zero, hkN₀]
  have hTrace := trace_eq_screen_trace hDim hG E hMk hkM (hnull y hy) hkN hScreenNull hNE hNondeg
  have hExp : expansion g v y = (covDMat g v y).trace := by
    simp [expansion, Matrix.trace, covDMat]
  have hhT : hᵀ = h := by
    rw [hh, transpose_mul, transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]
  set X := Eᵀ * (g y * covDMat g v y) * E with hX
  have hSwap : (h⁻¹ * Xᵀ).trace = (h⁻¹ * X).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, transpose_nonsing_inv, hhT,
      trace_mul_comm]
  unfold screenExpansion
  rw [hExp, hTrace, Matrix.mul_add, trace_add, hSwap]
  ring

/-- **GR-27 area comparison with the screen metric pulled back along the generators.** The screen
metric of each cut is the pullback `h = Eᵀ g E` of the spacetime metric, where the columns `E` are
tangent vectors to the cuts dragged along the generator flow (`E′ = ∂k · E`, the linearized flow)
and orthogonal to the generators on the first cut. Compared with
`null_cut_area_le_of_null_generators_screen_metric`, the inputs `hScreenExpansion`,
`hMetricContinuous` and `hMetricDeriv` are removed: they follow from the transport, the initial
orthogonality and the null geodesic field. -/
theorem null_cut_area_le_of_null_generators_pullback {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0) (hn : 2 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (γ : X → ℝ → Fin n → ℝ) (E : X → ℝ → Matrix (Fin n) ι ℝ) (t : X → ℝ)
    (hLater : ∀ x, 0 ≤ t x)
    (hGeneratorU : ∀ x s, 0 ≤ s → γ x s ∈ U)
    (hGenerator : ∀ x s, 0 ≤ s → HasDerivAt (γ x) (v (γ x s)) s)
    (hTangent : ∀ x s, 0 ≤ s → v (γ x s) ≠ 0)
    (hRotationFree : ∀ x s, 0 ≤ s → rotation g v (γ x s) = 0)
    (hNullEnergy : ∀ x s, 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci g a b (γ x s) * v (γ x s) a * v (γ x s) b)
    (hScreenTransport : ∀ x s, 0 ≤ s → ∀ a A,
      HasDerivAt (fun r => E x r a A) (∑ d, pd d (fun z => v z a) (γ x s) * E x s d A) s)
    (hScreenNull : ∀ x A, v (γ x 0) ⬝ᵥ (g (γ x 0) *ᵥ fun a => E x 0 a A) = 0)
    (hPositive : ∀ x s, s ∈ Ioo 0 (t x) → 0 < ((E x s)ᵀ * g (γ x s) * E x s).det)
    (hFirstArea : Integrable (fun x => Real.sqrt ((E x 0)ᵀ * g (γ x 0) * E x 0).det) μ)
    (hLaterArea :
      Integrable (fun x => Real.sqrt ((E x (t x))ᵀ * g (γ x (t x)) * E x (t x)).det) μ) :
    (∫ x, Real.sqrt ((E x 0)ᵀ * g (γ x 0) * E x 0).det ∂μ) ≤
      ∫ x, Real.sqrt ((E x (t x))ᵀ * g (γ x (t x)) * E x (t x)).det ∂μ := by
  set L : X → ℝ → Matrix (Fin n) (Fin n) ℝ := fun x s => g (γ x s) * covDMat g v (γ x s) with hL
  have hEntry (x : X) (s : ℝ) (i j : ι) :
      ((E x s)ᵀ * g (γ x s) * E x s) i j = (E x s)ᵀ i ⬝ᵥ (g (γ x s) *ᵥ (E x s)ᵀ j) := by
    rw [mul_mul_apply]
  have hDeriv (x : X) (s : ℝ) (hs : 0 ≤ s) (i j : ι) :
      HasDerivAt (fun r => ((E x r)ᵀ * g (γ x r) * E x r) i j)
        (((E x s)ᵀ * L x s * E x s + ((E x s)ᵀ * L x s * E x s)ᵀ) i j) s := by
    simp only [hEntry]
    refine (screen_pairing_hasDerivAt hgL.1 (hGeneratorU x s hs) (hGenerator x s hs)
      (u := fun r => (E x r)ᵀ i) (w := fun r => (E x r)ᵀ j)
      (fun a => hScreenTransport x s hs a i) (fun a => hScreenTransport x s hs a j)).congr_deriv ?_
    rw [Matrix.add_apply, transpose_apply, mul_mul_apply, mul_mul_apply]
  refine null_cut_area_le_of_null_generators_screen_metric hgL hv hgeo hnull hn μ γ
    (fun x s => (E x s)ᵀ * g (γ x s) * E x s)
    (fun x s => (E x s)ᵀ * L x s * E x s + ((E x s)ᵀ * L x s * E x s)ᵀ) t hLater hGeneratorU
    hGenerator hTangent hRotationFree hNullEnergy ?_ ?_ hPositive ?_ hFirstArea hLaterArea
  · intro x i j r hr
    exact (hDeriv x r hr.1 i j).continuousAt.continuousWithinAt
  · intro x s hs i j
    exact hDeriv x s hs.1.le i j
  · intro x s hs
    refine expansion_eq_pullback_screenExpansion hgL hv hgeo hnull hDim (hGeneratorU x s hs.1.le)
      (hTangent x s hs.1.le) (E x s) ?_ (isUnit_iff_ne_zero.mpr (hPositive x s hs).ne')
    funext A
    have hOrth := screen_null_orthogonal hgL.1 hv hgeo hnull (γ := γ x)
      (u := fun r => (E x r)ᵀ A) (fun r hr => hGeneratorU x r hr) (fun r hr => hGenerator x r hr)
      (fun r hr a => hScreenTransport x r hr a A) (hScreenNull x A) hs.1.le
    have hSym : (E x s)ᵀ A ⬝ᵥ (g (γ x s) *ᵥ v (γ x s)) =
        v (γ x s) ⬝ᵥ (g (γ x s) *ᵥ (E x s)ᵀ A) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hgL.1.symm _ (hGeneratorU x s hs.1.le),
        dotProduct_comm]
    rw [Pi.zero_apply, ← hOrth, ← hSym]
    rfl

/-- Tangent vectors to the cuts of a `C²` family of generators `F(y, s)` (labels `y`, affine
parameter `s`) are transported by the linearized flow: `∂ₛ ∂_A F = ∂k · ∂_A F`. The proof uses the
symmetry of second derivatives. -/
theorem screen_transport_of_generator_family {n : ℕ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hU : IsOpen U) (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) × ℝ → Fin n → ℝ) (hF : ContDiff ℝ 2 F)
    (hFU : ∀ y s, 0 ≤ s → F (y, s) ∈ U)
    (hFlow : ∀ y s, 0 ≤ s → HasDerivAt (fun r => F (y, r)) (v (F (y, s))) s)
    (y₀ : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (a : Fin n) (A : ι) :
    HasDerivAt (fun r => fderiv ℝ F (y₀, r) (Pi.single A 1, 0) a)
      (∑ d, pd d (fun z => v z a) (F (y₀, s)) * fderiv ℝ F (y₀, s) (Pi.single A 1, 0) d) s := by
  set p : (ι → ℝ) × ℝ := (y₀, s) with hp
  set eA : (ι → ℝ) × ℝ := (Pi.single A 1, 0) with heA
  set e0 : (ι → ℝ) × ℝ := (0, 1) with he0
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hD2 : Differentiable ℝ (fderiv ℝ F) := hF1.differentiable (by norm_num)
  have hD1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hPath (y : ι → ℝ) (r : ℝ) : HasDerivAt (fun r : ℝ => ((y, r) : (ι → ℝ) × ℝ)) e0 r :=
    (hasDerivAt_const r y).prodMk (hasDerivAt_id r)
  -- the `s`-derivative of `F` is the generator field wherever `s ≥ 0`
  have hTime (q : (ι → ℝ) × ℝ) (hq : 0 ≤ q.2) : fderiv ℝ F q e0 = v (F q) := by
    have h1 : HasDerivAt (fun r => F (q.1, r)) (fderiv ℝ F q e0) q.2 :=
      (hD1 q).hasFDerivAt.comp_hasDerivAt q.2 (hPath q.1 q.2)
    exact h1.unique (hFlow q.1 q.2 hq)
  -- `r ↦ ∂_A F(y₀, r)` has derivative `∂ₛ∂_A F`
  have hStep1 : HasDerivAt (fun r => fderiv ℝ F (y₀, r) eA)
      (fderiv ℝ (fderiv ℝ F) p e0 eA) s := by
    have h := ((hD2 p).hasFDerivAt.comp_hasDerivAt s (hPath y₀ s)).clm_apply
      (hasDerivAt_const s eA)
    simpa using h
  have hSymm : IsSymmSndFDerivAt ℝ F p := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  -- `∂_A ∂ₛ F = ∂_A (k ∘ F) = ∂k · ∂_A F`
  have hLine (t : ℝ) : HasDerivAt (fun t : ℝ => p + t • eA) eA t := by
    simpa using ((hasDerivAt_id t).smul_const eA).const_add p
  have hStep2 : HasDerivAt (fun t : ℝ => fderiv ℝ F (p + t • eA) e0)
      (fderiv ℝ (fderiv ℝ F) p eA e0) 0 := by
    have h := ((hD2 _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hLine 0)).clm_apply
      (hasDerivAt_const (0 : ℝ) e0)
    simpa using h
  have hFp : F p ∈ U := hFU y₀ s hs
  have hStep3 : HasDerivAt (fun t : ℝ => v (F (p + t • eA)) a)
      (∑ d, pd d (fun z => v z a) (F p) * fderiv ℝ F p eA d) 0 := by
    have hFline : HasDerivAt (fun t : ℝ => F (p + t • eA)) (fderiv ℝ F p eA) 0 := by
      have h := (hD1 (p + (0 : ℝ) • eA)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hLine 0)
      rw [zero_smul, add_zero] at h
      exact h
    have hva : HasFDerivAt (fun z => v z a) (fderiv ℝ (fun z => v z a) (F p)) (F p) :=
      (differentiableAt_of_contDiffOn (hv a) hU hFp).hasFDerivAt
    have h := hva.comp_hasDerivAt_of_eq (0 : ℝ) hFline (by simp)
    refine h.congr_deriv ?_
    rw [clm_apply_eq_sum]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hEq : (fun t : ℝ => fderiv ℝ F (p + t • eA) e0 a) = fun t : ℝ => v (F (p + t • eA)) a := by
    funext t
    rw [hTime _ (by simp [hp, heA, hs])]
  have hStep2a := (hasDerivAt_pi.mp hStep2) a
  rw [hEq] at hStep2a
  have hMixed : fderiv ℝ (fderiv ℝ F) p eA e0 a =
      ∑ d, pd d (fun z => v z a) (F p) * fderiv ℝ F p eA d := hStep2a.unique hStep3
  have hStep1a := (hasDerivAt_pi.mp hStep1) a
  rw [hSymm e0 eA, hMixed] at hStep1a
  exact hStep1a

/-- **GR-27 area comparison for a `C²` family of null geodesic generators.** The generators are
`s ↦ F(y, s)`, labelled by `y ∈ ℝ^ι` with measure `μ`, integral curves of a smooth null geodesic
field `k` of a Lorentzian coordinate metric on one chart. The cut at time `t(y)` carries the pullback
metric `h = (∂_y F)ᵀ g (∂_y F)`. The first cut is orthogonal to the generators. With the null energy
condition and a rotation-free, nonvanishing `k`, the total cut area does not decrease. -/
theorem null_cut_area_le_of_generator_family {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0) (hn : 2 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    [MeasurableSpace (ι → ℝ)] (μ : Measure (ι → ℝ))
    (F : (ι → ℝ) × ℝ → Fin n → ℝ) (hF : ContDiff ℝ 2 F) (t : (ι → ℝ) → ℝ)
    (hLater : ∀ y, 0 ≤ t y)
    (hFU : ∀ y s, 0 ≤ s → F (y, s) ∈ U)
    (hFlow : ∀ y s, 0 ≤ s → HasDerivAt (fun r => F (y, r)) (v (F (y, s))) s)
    (hTangent : ∀ y s, 0 ≤ s → v (F (y, s)) ≠ 0)
    (hRotationFree : ∀ y s, 0 ≤ s → rotation g v (F (y, s)) = 0)
    (hNullEnergy : ∀ y s, 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci g a b (F (y, s)) * v (F (y, s)) a * v (F (y, s)) b)
    (hScreenNull : ∀ y A,
      v (F (y, 0)) ⬝ᵥ (g (F (y, 0)) *ᵥ fderiv ℝ F (y, 0) (Pi.single A 1, 0)) = 0)
    (hPositive : ∀ y s, s ∈ Ioo 0 (t y) →
      0 < ((Matrix.of fun a A => fderiv ℝ F (y, s) (Pi.single A 1, 0) a)ᵀ * g (F (y, s)) *
        Matrix.of fun a A => fderiv ℝ F (y, s) (Pi.single A 1, 0) a).det)
    (hFirstArea : Integrable (fun y => Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a)ᵀ * g (F (y, 0)) *
        Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a).det) μ)
    (hLaterArea : Integrable (fun y => Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ F (y, t y) (Pi.single A 1, 0) a)ᵀ * g (F (y, t y)) *
        Matrix.of fun a A => fderiv ℝ F (y, t y) (Pi.single A 1, 0) a).det) μ) :
    (∫ y, Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a)ᵀ * g (F (y, 0)) *
        Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a).det ∂μ) ≤
      ∫ y, Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ F (y, t y) (Pi.single A 1, 0) a)ᵀ * g (F (y, t y)) *
        Matrix.of fun a A => fderiv ℝ F (y, t y) (Pi.single A 1, 0) a).det ∂μ :=
  null_cut_area_le_of_null_generators_pullback hgL hv hgeo hnull hn hDim μ
    (fun y s => F (y, s)) (fun y s => Matrix.of fun a A => fderiv ℝ F (y, s) (Pi.single A 1, 0) a)
    t hLater hFU hFlow hTangent hRotationFree hNullEnergy
    (fun y _ hs a A => screen_transport_of_generator_family hgL.1.isOpen hv F hF hFU hFlow y hs a A)
    hScreenNull hPositive hFirstArea hLaterArea

end Coelestis.GeneralRelativity
