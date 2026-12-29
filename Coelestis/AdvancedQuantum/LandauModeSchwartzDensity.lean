import Coelestis.AdvancedQuantum.HermiteSchwartzDensity
import Coelestis.AdvancedQuantum.LandauGaugeCovariance
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# QA-19 · Density of the Landau modes in `𝓢(ℝ²)` and tempered Landau eigenfunctions

Spinless particle of charge `e > 0`, mass `m > 0` in the plane, uniform field `B > 0`, gauge
parameter `α` (vector potential `(−αBy, (1 − α)Bx)`). The Schwartz space `𝓢(ℝ × ℝ, ℂ)` carries
Mathlib's Schwartz topology. Proved here, with no hypotheses beyond those displayed:

1. `hermiteTensorSchwartz_expansion_tendsto`, `hermiteTensorSchwartz_coeff_decay`,
   `hermiteTensorSchwartz_span_dense`: for any two oscillators `Q`, `Q'` (Hermite functions `hₙ`,
   `h'ⱼ`), the coefficients `⟨hₙ ⊗ h'ⱼ, f⟩` of `f ∈ 𝓢(ℝ²)` decay faster than every power of
   `(n + 1)(j + 1)`, the square partial sums of the double Hermite series converge to `f` in `𝓢`, and
   the products span a dense subspace;
2. `schwartzTensor_span_dense`: if `span {aₙ}` and `span {bⱼ}` are dense in `𝓢(ℝ, ℂ)`, then
   `span {aₙ ⊗ bⱼ}` is dense in `𝓢(ℝ × ℝ, ℂ)`;
3. `landauModeSchwartz_span_dense`, `landauModeSchwartz_span_dense_map`: the planar Landau modes
   `Ψ_{n,j}` (`landauModeSchwartz`, real-tree `LandauSchwartzCore`) span a dense subspace of `𝓢(ℝ²)`,
   and so do their images under any topological automorphism of `𝓢(ℝ²)`;
4. `landauGauge_temperedEigenfunction`: with round 12's gauge automorphism `S_α s = e^{−iκxy} s`
   (`κ = αeB/ħ`), a continuous linear functional `T` on `𝓢(ℝ²)` with `T(H_α u) = E T(u)` for every
   Schwartz `u` vanishes on all modes `S_α Ψ_{n,j}` with `λ_n ≠ E`, and `T = 0` unless `E` is a
   Landau level `λ_n = ħω_c(n + 1/2)`.

**Proof sketch.** (1) `N₁ = x²/ξ² − ξ²∂ₓ²`, `N₂ = y²/ξ'² − ξ'²∂_y²` act on `𝓢(ℝ²)`, are symmetric
for the `L²` pairing (Mathlib's Schwartz integration by parts in a direction) and satisfy
`N₁(hₙ ⊗ g) = (2n + 1) hₙ ⊗ g`, `N₂(f ⊗ h'ⱼ) = (2j + 1) f ⊗ h'ⱼ` (Physlib's second-derivative
formula). Hence `((2n+1)(2j+1))^a ⟨hₙ ⊗ h'ⱼ, f⟩ = ⟨hₙ ⊗ h'ⱼ, (N₁N₂)^a f⟩`, and `‖hₙ ⊗ h'ⱼ‖₂ = 1`
(Fubini, Physlib orthonormality) gives the decay. The Leibniz bound for `f ⊗ g` and round 19's
polynomial seminorm bounds give `‖hₙ ⊗ h'ⱼ‖_{k,l} ≤ C((n+1)(j+1))^r`. The double series therefore
converges absolutely in every seminorm; Mathlib's `iteratedFDeriv_tsum` makes its sum `F` a Schwartz
function with tail bounds, so the square partial sums converge to `F` in `𝓢`. Continuity of the
coefficient functionals and orthonormality give `⟨hₙ ⊗ h'ⱼ, F⟩ = ⟨hₙ ⊗ h'ⱼ, f⟩`; completeness of the
products in `L²(ℝ²)` (`ae_zero_of_orthogonal_hermite_prod`) and continuity give `F = f`.
(2) `f ↦ f ⊗ g` and `g ↦ f ⊗ g` are continuous linear maps (`mkCLM` with the Leibniz bound); the
closure `V` of `span {aₙ ⊗ bⱼ}` contains `f ⊗ bⱼ` and then `f ⊗ g` for all `f`, `g`, hence the dense
span of Hermite products of (1). (3) `Ψ_{n,j} = M(𝓕hₙ ⊗ h'ⱼ)` with `M` the composite of the chirp
multiplier, `ℂ ≅ ℝ²` and the inverse Fourier transform, a surjective continuous linear map; `𝓕` is an
automorphism of `𝓢(ℝ)`; surjective continuous linear maps carry dense spans to dense spans.
(4) Round 12's intertwining `H_α(S_α s) = S_α(H₀ s)` and `H₀Ψ_{n,j} = λₙΨ_{n,j}` give
`(λₙ − E) T(S_αΨ_{n,j}) = 0`; `ContinuousLinearMap.ext_on` and (3) give `T = 0`.

**Not covered.** Tempered eigenfunctions are identified only through their vanishing pattern on the
modes; the structure of a nonzero solution at a Landau level (a tempered distribution in the closed
span of that level's modes) is not stated. `L²_loc`/`𝒟'` weak eigenfunctions (local elliptic
regularity) remain open.

Catalogue: QA-19 (numbering proposed in `catalog-draft.toml`, round 20). Written by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap Filter Topology LineDeriv
open scoped ENNReal InnerProductSpace Nat FourierTransform

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension
/-! ### Polynomial bounds for finite families of seminorms -/

private lemma ht_poly_finset {ι : Type*} (F : ι → ℕ → ℝ)
    (h : ∀ i, ∃ C : ℝ, ∃ r : ℕ, ∀ n, F i n ≤ C * ((n : ℝ) + 1) ^ r) (s : Finset ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℕ, ∀ i ∈ s, ∀ n, F i n ≤ C * ((n : ℝ) + 1) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨C, hC, r, hr⟩ := ih
    obtain ⟨C', r', hr'⟩ := h a
    have hD : 0 ≤ max C (max C' 0) := le_max_of_le_left hC
    refine ⟨max C (max C' 0), hD, max r r', fun i hi n => ?_⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · calc F i n ≤ C' * ((n : ℝ) + 1) ^ r' := hr' n
        _ ≤ max C' 0 * ((n : ℝ) + 1) ^ r' :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C (max C' 0) * ((n : ℝ) + 1) ^ (max r r') :=
          mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ hn (le_max_right _ _))
            (by positivity) hD
    · calc F i n ≤ C * ((n : ℝ) + 1) ^ r := hr i hi n
        _ ≤ max C (max C' 0) * ((n : ℝ) + 1) ^ (max r r') :=
          mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hn (le_max_left _ _))
            (by positivity) hD

private lemma ht_seminorm_unif (Q : HarmonicOscillator) (k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℕ, ∀ k' ≤ k, ∀ i ≤ l, ∀ n : ℕ,
      SchwartzMap.seminorm ℂ k' i (eigenSchwartz Q n) ≤ C * ((n : ℝ) + 1) ^ r := by
  obtain ⟨C, hC, r, h⟩ := ht_poly_finset
    (fun q : ℕ × ℕ => fun n => SchwartzMap.seminorm ℂ q.1 q.2 (eigenSchwartz Q n))
    (fun q => hermiteSchwartz_seminorm_poly Q q.1 q.2)
    (Finset.range (k + 1) ×ˢ Finset.range (l + 1))
  exact ⟨C, hC, r, fun k' hk i hi n => h (k', i)
    (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩) n⟩

/-! ### Seminorms of tensor products -/

private lemma ht_fst_le (f : 𝓢(ℝ, ℂ)) (i : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.1) p‖ ≤ ‖iteratedFDeriv ℝ i f p.1‖ := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right (f.smooth ⊤) p
    (i := i) (mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (f ∘ (ContinuousLinearMap.fst ℝ ℝ ℝ)) p‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)

private lemma ht_snd_le (f : 𝓢(ℝ, ℂ)) (i : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.2) p‖ ≤ ‖iteratedFDeriv ℝ i f p.2‖ := by
  have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right (f.smooth ⊤) p
    (i := i) (mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (f ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ)) p‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)

private lemma ht_pow_le (p : ℝ × ℝ) (k : ℕ) : ‖p‖ ^ k ≤ ‖p.1‖ ^ k + ‖p.2‖ ^ k := by
  rw [Prod.norm_def]
  rcases le_total ‖p.1‖ ‖p.2‖ with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

/-- Leibniz bound for the seminorms of `f ⊗ g`. -/
private lemma ht_tensor_bound (f g : 𝓢(ℝ, ℂ)) (k l : ℕ) (p : ℝ × ℝ) :
    ‖p‖ ^ k * ‖iteratedFDeriv ℝ l (schwartzTensor f g) p‖ ≤
      ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
        (SchwartzMap.seminorm ℂ k i f * SchwartzMap.seminorm ℂ 0 (l - i) g +
         SchwartzMap.seminorm ℂ 0 i f * SchwartzMap.seminorm ℂ k (l - i) g) := by
  change ‖p‖ ^ k * ‖iteratedFDeriv ℝ l (fun q : ℝ × ℝ => f q.1 * g q.2) p‖ ≤ _
  have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ((⊤ : ℕ∞) : WithTop ℕ∞))
    ((f.smooth ⊤).comp contDiff_fst) ((g.smooth ⊤).comp contDiff_snd) p (n := l)
    (mod_cast le_top)
  calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ l (fun q : ℝ × ℝ => f q.1 * g q.2) p‖
      ≤ (‖p.1‖ ^ k + ‖p.2‖ ^ k) * ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.1) p‖ *
          ‖iteratedFDeriv ℝ (l - i) (fun q : ℝ × ℝ => g q.2) p‖ :=
        mul_le_mul (ht_pow_le p k) hL (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
          ((‖p.1‖ ^ k * ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.1) p‖) *
            ‖iteratedFDeriv ℝ (l - i) (fun q : ℝ × ℝ => g q.2) p‖ +
           ‖iteratedFDeriv ℝ i (fun q : ℝ × ℝ => f q.1) p‖ *
            (‖p.2‖ ^ k * ‖iteratedFDeriv ℝ (l - i) (fun q : ℝ × ℝ => g q.2) p‖)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have a1 := ht_fst_le f i p
        have a2 := ht_snd_le g (l - i) p
        have b1 := SchwartzMap.le_seminorm ℂ k i f p.1
        have b2 := SchwartzMap.le_seminorm ℂ k (l - i) g p.2
        have c1 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f i p.1
        have c2 := SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ g (l - i) p.2
        refine add_le_add ?_ ?_
        · refine mul_le_mul ((mul_le_mul_of_nonneg_left a1 (by positivity)).trans b1)
            (a2.trans c2) (norm_nonneg _) (apply_nonneg _ _)
        · refine mul_le_mul (a1.trans c1)
            ((mul_le_mul_of_nonneg_left a2 (by positivity)).trans b2) (by positivity)
            (apply_nonneg _ _)

/-- The products `hₙ ⊗ h'ⱼ` (as a family indexed by `ℕ × ℕ`). -/
private noncomputable def htU (Q Q' : HarmonicOscillator) (i : ℕ × ℕ) : 𝓢(ℝ × ℝ, ℂ) :=
  schwartzTensor (eigenSchwartz Q i.1) (eigenSchwartz Q' i.2)

/-- Seminorms of `hₙ ⊗ h'ⱼ` grow polynomially in `(n + 1)(j + 1)`. -/
private lemma ht_tensor_seminorm (Q Q' : HarmonicOscillator) (k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℕ, ∀ i : ℕ × ℕ,
      SchwartzMap.seminorm ℂ k l (htU Q Q' i) ≤ C * (((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1)) ^ r := by
  obtain ⟨C₁, hC₁, r₁, h₁⟩ := ht_seminorm_unif Q k l
  obtain ⟨C₂, hC₂, r₂, h₂⟩ := ht_seminorm_unif Q' k l
  have hK : 0 ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (2 * (C₁ * C₂)) :=
    Finset.sum_nonneg fun i _ => by positivity
  refine ⟨_, hK, r₁ + r₂, fun ⟨n, j⟩ => ?_⟩
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have a : ∀ k' ≤ k, ∀ i ≤ l, SchwartzMap.seminorm ℂ k' i (eigenSchwartz Q n) ≤
      C₁ * ((n : ℝ) + 1) ^ (r₁ + r₂) := fun k' hk' i hi =>
    (h₁ k' hk' i hi n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) hC₁)
  have b : ∀ k' ≤ k, ∀ i ≤ l, SchwartzMap.seminorm ℂ k' i (eigenSchwartz Q' j) ≤
      C₂ * ((j : ℝ) + 1) ^ (r₁ + r₂) := fun k' hk' i hi =>
    (h₂ k' hk' i hi j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj (by omega)) hC₂)
  have hA : 0 ≤ C₁ * ((n : ℝ) + 1) ^ (r₁ + r₂) := mul_nonneg hC₁ (by positivity)
  have hB : 0 ≤ C₂ * ((j : ℝ) + 1) ^ (r₁ + r₂) := mul_nonneg hC₂ (by positivity)
  refine SchwartzMap.seminorm_le_bound ℂ k l _ (mul_nonneg hK (by positivity)) fun p => ?_
  refine (ht_tensor_bound _ _ k l p).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) *
        (C₁ * ((n : ℝ) + 1) ^ (r₁ + r₂) * (C₂ * ((j : ℝ) + 1) ^ (r₁ + r₂)) +
         C₁ * ((n : ℝ) + 1) ^ (r₁ + r₂) * (C₂ * ((j : ℝ) + 1) ^ (r₁ + r₂))) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hi' : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact add_le_add
          (mul_le_mul (a k le_rfl i hi') (b 0 (Nat.zero_le _) (l - i) (Nat.sub_le _ _))
            (apply_nonneg _ _) hA)
          (mul_le_mul (a 0 (Nat.zero_le _) i hi') (b k le_rfl (l - i) (Nat.sub_le _ _))
            (apply_nonneg _ _) hA)
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow]; ring

/-! ### `L²` pairing and orthonormality of the products -/

private noncomputable abbrev htJ : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  toLpCLM ℂ ℂ 2 volume

private noncomputable abbrev ht1 : 𝓢(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  toLpCLM ℂ ℂ 2 volume

private lemma htJ_inner (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪htJ f, htJ g⟫_ℂ = ∫ p, starRingEnd ℂ (f p) * g p := by
  rw [toLpCLM_apply, toLpCLM_apply, inner_toL2_toL2_eq f g volume]
  congr 1; funext x; rw [RCLike.inner_apply]; ring

private lemma ht1_inner (f g : 𝓢(ℝ, ℂ)) :
    ⟪ht1 f, ht1 g⟫_ℂ = ∫ x, starRingEnd ℂ (f x) * g x := by
  rw [toLpCLM_apply, toLpCLM_apply, inner_toL2_toL2_eq f g volume]
  congr 1; funext x; rw [RCLike.inner_apply]; ring

private lemma ht_inner_tensor (f g f' g' : 𝓢(ℝ, ℂ)) :
    ⟪htJ (schwartzTensor f g), htJ (schwartzTensor f' g')⟫_ℂ =
      ⟪ht1 f, ht1 f'⟫_ℂ * ⟪ht1 g, ht1 g'⟫_ℂ := by
  rw [htJ_inner, ht1_inner, ht1_inner, Measure.volume_eq_prod, ← integral_prod_mul]
  congr 1; funext p; simp only [schwartzTensor_apply, map_mul]; ring

private lemma ht_inner_eig (Q : HarmonicOscillator) (a n : ℕ) :
    ⟪ht1 (eigenSchwartz Q a), ht1 (eigenSchwartz Q n)⟫_ℂ = if a = n then 1 else 0 := by
  have e : ∀ k, ht1 (eigenSchwartz Q k) = QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS k) := fun k => by
    rw [toLpCLM_apply]
    apply Lp.ext
    refine ((eigenSchwartz Q k).coeFn_toLp two_ne_zero).trans ?_
    refine (Filter.EventuallyEq.of_eq (funext (eigenSchwartz_apply Q k))).trans ?_
    exact (QuantumMechanics.OneDimension.HilbertSpace.coe_mk_ae _).symm
  rw [e, e]
  exact orthonormal_iff_ite.mp Q.eigenfunction_orthonormal a n

private lemma ht_orth (Q Q' : HarmonicOscillator) (a i : ℕ × ℕ) :
    ⟪htJ (htU Q Q' a), htJ (htU Q Q' i)⟫_ℂ = if a = i then 1 else 0 := by
  rw [htU, htU, ht_inner_tensor, ht_inner_eig, ht_inner_eig]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨i1, i2⟩ := i
  by_cases h1 : a1 = i1 <;> by_cases h2 : a2 = i2 <;> simp [h1, h2]

private lemma ht_norm_U (Q Q' : HarmonicOscillator) (i : ℕ × ℕ) : ‖htJ (htU Q Q' i)‖ = 1 := by
  have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (htJ (htU Q Q' i))
  rw [ht_orth, if_pos rfl] at h2
  have h' : ‖htJ (htU Q Q' i)‖ ^ 2 = 1 := by rw [← h2]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'

/-! ### The oscillator operators `N₁`, `N₂` on `𝓢(ℝ²)` -/

private lemma ht_tg (v : ℝ × ℝ →L[ℝ] ℝ) :
    Function.HasTemperateGrowth (fun p : ℝ × ℝ => ((v p : ℝ) : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal.comp v.hasTemperateGrowth

/-- Multiplication by the coordinate `v p`. -/
private noncomputable def htX (v : ℝ × ℝ →L[ℝ] ℝ) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  smulLeftCLM ℂ (fun p : ℝ × ℝ => ((v p : ℝ) : ℂ))

private lemma htX_apply (v : ℝ × ℝ →L[ℝ] ℝ) (f : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ) :
    htX v f p = ((v p : ℝ) : ℂ) * f p := by
  rw [htX, smulLeftCLM_apply_apply (ht_tg v), smul_eq_mul]

/-- `N = ξ⁻² v² − ξ² ∂_w²`. -/
private noncomputable def htN (v : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) (ξ : ℝ) :
    𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  ((ξ : ℂ)⁻¹ ^ 2) • (htX v ∘L htX v) -
    ((ξ : ℂ) ^ 2) • (lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) w ∘L lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) w)

private lemma htX_symm (v : ℝ × ℝ →L[ℝ] ℝ) (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪htJ (htX v f), htJ g⟫_ℂ = ⟪htJ f, htJ (htX v g)⟫_ℂ := by
  rw [htJ_inner, htJ_inner]
  congr 1; funext p
  rw [htX_apply, htX_apply, map_mul, Complex.conj_ofReal]; ring

private lemma htD_skew (w : ℝ × ℝ) (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪htJ (∂_{w} f), htJ g⟫_ℂ = -⟪htJ f, htJ (∂_{w} g)⟫_ℂ := by
  have h := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := (volume : Measure (ℝ × ℝ))) f g
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h
  rw [htJ_inner, htJ_inner, h, neg_neg]

private lemma htN_symm (v : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) (ξ : ℝ) (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪htJ (htN v w ξ f), htJ g⟫_ℂ = ⟪htJ f, htJ (htN v w ξ g)⟫_ℂ := by
  have hX : ⟪htJ (htX v (htX v f)), htJ g⟫_ℂ = ⟪htJ f, htJ (htX v (htX v g))⟫_ℂ := by
    rw [htX_symm, htX_symm]
  have hD : ⟪htJ (∂_{w} (∂_{w} f)), htJ g⟫_ℂ = ⟪htJ f, htJ (∂_{w} (∂_{w} g))⟫_ℂ := by
    rw [htD_skew, htD_skew, neg_neg]
  simp only [htN, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, lineDerivOpCLM_apply, map_sub, map_smul, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, hX, hD, map_pow, map_inv₀,
    Complex.conj_ofReal]

private lemma ht_D1_tensor (f g : 𝓢(ℝ, ℂ)) :
    ∂_{((1 : ℝ), (0 : ℝ))} (schwartzTensor f g) = schwartzTensor (derivCLM ℂ ℂ f) g := by
  ext p
  rw [lineDerivOp_apply, schwartzTensor_apply, derivCLM_apply]
  apply HasLineDerivAt.lineDeriv
  show HasDerivAt (fun t : ℝ => schwartzTensor f g (p + t • ((1 : ℝ), (0 : ℝ)))) _ 0
  have e : (fun t : ℝ => schwartzTensor f g (p + t • ((1 : ℝ), (0 : ℝ)))) =
      fun t => f (p.1 + t) * g p.2 := by
    funext t; simp [schwartzTensor_apply]
  rw [e]
  have h0 : HasDerivAt (⇑f) (deriv f p.1) (p.1 + 0) := by rw [add_zero]; exact f.hasDerivAt p.1
  exact (h0.comp_const_add p.1 0).mul_const (g p.2)

private lemma ht_D2_tensor (f g : 𝓢(ℝ, ℂ)) :
    ∂_{((0 : ℝ), (1 : ℝ))} (schwartzTensor f g) = schwartzTensor f (derivCLM ℂ ℂ g) := by
  ext p
  rw [lineDerivOp_apply, schwartzTensor_apply, derivCLM_apply]
  apply HasLineDerivAt.lineDeriv
  show HasDerivAt (fun t : ℝ => schwartzTensor f g (p + t • ((0 : ℝ), (1 : ℝ)))) _ 0
  have e : (fun t : ℝ => schwartzTensor f g (p + t • ((0 : ℝ), (1 : ℝ)))) =
      fun t => f p.1 * g (p.2 + t) := by
    funext t; simp [schwartzTensor_apply]
  rw [e]
  have h0 : HasDerivAt (⇑g) (deriv g p.2) (p.2 + 0) := by rw [add_zero]; exact g.hasDerivAt p.2
  exact (h0.comp_const_add p.2 0).const_mul (f p.1)

private lemma ht_dd (Q : HarmonicOscillator) (n : ℕ) (x : ℝ) :
    derivCLM ℂ ℂ (derivCLM ℂ ℂ (eigenSchwartz Q n)) x =
      (-1 / (Q.ξ : ℂ) ^ 2) * ((2 * n + 1) + ((-1 / (Q.ξ : ℂ) ^ 2) * (x : ℂ) ^ 2)) *
        Q.eigenfunction n x := by
  have e1 : ⇑(eigenSchwartz Q n) = Q.eigenfunction n := funext (eigenSchwartz_apply Q n)
  have e2 : ⇑(derivCLM ℂ ℂ (eigenSchwartz Q n)) = deriv (Q.eigenfunction n) := by
    funext y; rw [derivCLM_apply, e1]
  rw [derivCLM_apply, e2]
  exact Q.deriv_deriv_eigenfunction n x

private lemma ht_N1_tensor (Q : HarmonicOscillator) (n : ℕ) (g : 𝓢(ℝ, ℂ)) :
    htN (ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) Q.ξ
        (schwartzTensor (eigenSchwartz Q n) g) =
      ((2 * n + 1 : ℕ) : ℂ) • schwartzTensor (eigenSchwartz Q n) g := by
  have hξ : (Q.ξ : ℂ) ≠ 0 := ofReal_ne_zero.mpr Q.ξ_ne_zero
  simp only [htN, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, lineDerivOpCLM_apply, ht_D1_tensor]
  ext p
  simp only [sub_apply, smul_apply, smul_eq_mul, htX_apply, schwartzTensor_apply, ht_dd,
    eigenSchwartz_apply, ContinuousLinearMap.coe_fst']
  push_cast
  field_simp
  ring

private lemma ht_N2_tensor (Q' : HarmonicOscillator) (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    htN (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (1 : ℝ)) Q'.ξ
        (schwartzTensor f (eigenSchwartz Q' j)) =
      ((2 * j + 1 : ℕ) : ℂ) • schwartzTensor f (eigenSchwartz Q' j) := by
  have hξ : (Q'.ξ : ℂ) ≠ 0 := ofReal_ne_zero.mpr Q'.ξ_ne_zero
  simp only [htN, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, lineDerivOpCLM_apply, ht_D2_tensor]
  ext p
  simp only [sub_apply, smul_apply, smul_eq_mul, htX_apply, schwartzTensor_apply, ht_dd,
    eigenSchwartz_apply, ContinuousLinearMap.coe_snd']
  push_cast
  field_simp
  ring

/-- The product operator `N₁ N₂`. -/
private noncomputable def htNN (Q Q' : HarmonicOscillator) : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  htN (ContinuousLinearMap.fst ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) Q.ξ ∘L
    htN (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (1 : ℝ)) Q'.ξ

private lemma ht_coeff_NN (Q Q' : HarmonicOscillator) (i : ℕ × ℕ) (ψ : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪htJ (htU Q Q' i), htJ (htNN Q Q' ψ)⟫_ℂ =
      (((2 * i.1 + 1) * (2 * i.2 + 1) : ℕ) : ℂ) * ⟪htJ (htU Q Q' i), htJ ψ⟫_ℂ := by
  rw [htNN, ContinuousLinearMap.comp_apply, ← htN_symm, htU, ht_N1_tensor, map_smul,
    inner_smul_left, ← htN_symm, ht_N2_tensor, map_smul, inner_smul_left]
  simp only [map_natCast]
  push_cast; ring

private lemma ht_coeff_pow (Q Q' : HarmonicOscillator) (i : ℕ × ℕ) (a : ℕ) (ψ : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪htJ (htU Q Q' i), htJ ((htNN Q Q' ^ a) ψ)⟫_ℂ =
      (((2 * i.1 + 1) * (2 * i.2 + 1) : ℕ) : ℂ) ^ a * ⟪htJ (htU Q Q' i), htJ ψ⟫_ℂ := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ht_coeff_NN, ih]; ring

/-- Rapid decay of the coefficients `⟨hₙ ⊗ h'ⱼ, φ⟩`. -/
private lemma ht_decay (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) (a : ℕ) (i : ℕ × ℕ) :
    ‖⟪htJ (htU Q Q' i), htJ f⟫_ℂ‖ * (((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1)) ^ a ≤
      ‖htJ ((htNN Q Q' ^ a) f)‖ := by
  have hb : ‖⟪htJ (htU Q Q' i), htJ ((htNN Q Q' ^ a) f)⟫_ℂ‖ ≤ ‖htJ ((htNN Q Q' ^ a) f)‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [ht_norm_U, one_mul]
  rw [ht_coeff_pow, norm_mul, norm_pow, Complex.norm_natCast] at hb
  have hle : (((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1)) ^ a ≤
      ((((2 * i.1 + 1) * (2 * i.2 + 1) : ℕ) : ℝ)) ^ a := by
    refine pow_le_pow_left₀ (by positivity) ?_ a
    push_cast
    have h1 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ i.2 := Nat.cast_nonneg _
    nlinarith
  calc _ ≤ ‖⟪htJ (htU Q Q' i), htJ f⟫_ℂ‖ * ((((2 * i.1 + 1) * (2 * i.2 + 1) : ℕ) : ℝ)) ^ a :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = _ := by ring
    _ ≤ _ := hb

/-! ### The double Hermite series of a Schwartz function -/

private lemma ht_summable_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- Terms `⟨hₙ ⊗ h'ⱼ, f⟩ (hₙ ⊗ h'ⱼ)` of the double Hermite series. -/
private noncomputable def htT (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) (i : ℕ × ℕ) :
    𝓢(ℝ × ℝ, ℂ) :=
  ⟪htJ (htU Q Q' i), htJ f⟫_ℂ • htU Q Q' i

private lemma ht_w_summable (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) (k l : ℕ) :
    Summable (fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ k l (htT Q Q' f i)) := by
  obtain ⟨C, hC, r, hs⟩ := ht_tensor_seminorm Q Q' k l
  have hsum := (ht_summable_sq.mul_of_nonneg ht_summable_sq (fun n => by positivity)
    (fun n => by positivity)).mul_left (‖htJ ((htNN Q Q' ^ (r + 2)) f)‖ * C)
  refine Summable.of_nonneg_of_le (fun i => apply_nonneg _ _) (fun i => ?_) hsum
  have hd := ht_decay Q Q' f (r + 2) i
  have hX : 0 < ((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1) := by positivity
  have h1 : ‖⟪htJ (htU Q Q' i), htJ f⟫_ℂ‖ ≤ ‖htJ ((htNN Q Q' ^ (r + 2)) f)‖ /
      (((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1)) ^ (r + 2) := by
    rw [le_div_iff₀ (by positivity)]; exact hd
  rw [htT, map_smul_eq_mul]
  calc ‖⟪htJ (htU Q Q' i), htJ f⟫_ℂ‖ * SchwartzMap.seminorm ℂ k l (htU Q Q' i)
      ≤ (‖htJ ((htNN Q Q' ^ (r + 2)) f)‖ / (((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1)) ^ (r + 2)) *
          (C * (((i.1 : ℝ) + 1) * ((i.2 : ℝ) + 1)) ^ r) :=
        mul_le_mul h1 (hs i) (apply_nonneg _ _) (by positivity)
    _ = ‖htJ ((htNN Q Q' ^ (r + 2)) f)‖ * C *
          (1 / ((i.1 : ℝ) + 1) ^ 2 * (1 / ((i.2 : ℝ) + 1) ^ 2)) := by
        field_simp; ring

private lemma ht_hb (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) (s : Set (ℕ × ℕ)) (l : ℕ)
    (i : s) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ l (⇑(htT Q Q' f i)) x‖ ≤ SchwartzMap.seminorm ℂ 0 l (htT Q Q' f i) :=
  SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ _ l x

private lemma ht_contDiff (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) (s : Set (ℕ × ℕ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => ∑' i : s, htT Q Q' f i q) :=
  contDiff_tsum (fun i : s => (htT Q Q' f i).smooth ⊤)
    (fun l _ => (ht_w_summable Q Q' f 0 l).subtype (· ∈ s)) (fun l i x _ => ht_hb Q Q' f s l i x)

private lemma ht_tsum_bound (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) (s : Set (ℕ × ℕ))
    (k l : ℕ) (p : ℝ × ℝ) :
    ‖p‖ ^ k * ‖iteratedFDeriv ℝ l (fun q => ∑' i : s, htT Q Q' f i q) p‖ ≤
      ∑' i : s, SchwartzMap.seminorm ℂ k l (htT Q Q' f i) := by
  rw [iteratedFDeriv_tsum_apply (fun i : s => (htT Q Q' f i).smooth ⊤)
    (fun l _ => (ht_w_summable Q Q' f 0 l).subtype (· ∈ s)) (fun l i x _ => ht_hb Q Q' f s l i x)
    (le_top) p]
  have hn : Summable (fun i : s => ‖iteratedFDeriv ℝ l (⇑(htT Q Q' f i)) p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ht_hb Q Q' f s l i p)
      ((ht_w_summable Q Q' f 0 l).subtype (· ∈ s))
  calc ‖p‖ ^ k * ‖∑' i : s, iteratedFDeriv ℝ l (⇑(htT Q Q' f i)) p‖
      ≤ ‖p‖ ^ k * ∑' i : s, ‖iteratedFDeriv ℝ l (⇑(htT Q Q' f i)) p‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn) (by positivity)
    _ = ∑' i : s, ‖p‖ ^ k * ‖iteratedFDeriv ℝ l (⇑(htT Q Q' f i)) p‖ := tsum_mul_left.symm
    _ ≤ _ := Summable.tsum_le_tsum (fun i => SchwartzMap.le_seminorm ℂ k l _ p)
        (hn.mul_left _) ((ht_w_summable Q Q' f k l).subtype (· ∈ s))

/-- The sum of the double Hermite series, as a Schwartz function. -/
private noncomputable def htF (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) :
    𝓢(ℝ × ℝ, ℂ) where
  toFun q := ∑' i : (Set.univ : Set (ℕ × ℕ)), htT Q Q' f i q
  smooth' := ht_contDiff Q Q' f Set.univ
  decay' k l := ⟨_, ht_tsum_bound Q Q' f Set.univ k l⟩

private lemma ht_pt_summable (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) (q : ℝ × ℝ) :
    Summable (fun i : ℕ × ℕ => htT Q Q' f i q) := by
  refine Summable.of_norm_bounded (ht_w_summable Q Q' f 0 0) fun i => ?_
  simpa using SchwartzMap.le_seminorm ℂ 0 0 (htT Q Q' f i) q

private lemma ht_tail_eq (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) (B : Finset (ℕ × ℕ)) :
    ⇑(htF Q Q' f - ∑ i ∈ B, htT Q Q' f i) =
      fun q => ∑' i : ((B : Set (ℕ × ℕ))ᶜ : Set (ℕ × ℕ)), htT Q Q' f i q := by
  funext q
  have h := (ht_pt_summable Q Q' f q).sum_add_tsum_compl (s := B)
  have hF : htF Q Q' f q = ∑' i : ℕ × ℕ, htT Q Q' f i q := by
    show ∑' i : (Set.univ : Set (ℕ × ℕ)), htT Q Q' f i q = _
    exact tsum_univ (fun i => htT Q Q' f i q)
  rw [sub_apply, hF, ← h, sum_apply]
  ring

private lemma ht_tendsto_F (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N ×ˢ Finset.range N, htT Q Q' f i) atTop
      (𝓝 (htF Q Q' f)) := by
  rw [(schwartz_withSeminorms ℂ (ℝ × ℝ) ℂ).tendsto_nhds _ (htF Q Q' f)]
  rintro ⟨k, l⟩ ε hε
  have hB : Tendsto (fun N : ℕ => Finset.range N ×ˢ Finset.range N) atTop atTop :=
    Filter.tendsto_atTop_finset_of_monotone
      (fun a b h => Finset.product_subset_product (Finset.range_subset_range.2 h)
        (Finset.range_subset_range.2 h))
      (fun x => ⟨max x.1 x.2 + 1, Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩⟩)
  have ht := (tendsto_tsum_compl_atTop_zero
    (fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ k l (htT Q Q' f i))).comp hB
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with N hN
  rw [schwartzSeminormFamily_apply, ← map_neg_eq_map, neg_sub]
  refine lt_of_le_of_lt ?_ hN
  refine SchwartzMap.seminorm_le_bound ℂ k l _ (tsum_nonneg fun _ => apply_nonneg _ _)
    fun p => ?_
  rw [ht_tail_eq]
  exact ht_tsum_bound Q Q' f _ k l p

private lemma ht_coeff_F (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) (a : ℕ × ℕ) :
    ⟪htJ (htU Q Q' a), htJ (htF Q Q' f)⟫_ℂ = ⟪htJ (htU Q Q' a), htJ f⟫_ℂ := by
  have hc : Continuous fun ψ : 𝓢(ℝ × ℝ, ℂ) => ⟪htJ (htU Q Q' a), htJ ψ⟫_ℂ :=
    continuous_const.inner (htJ).continuous
  have h1 := (hc.tendsto (htF Q Q' f)).comp (ht_tendsto_F Q Q' f)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (max a.1 a.2)] with N hN
  have hmem : a ∈ Finset.range N ×ˢ Finset.range N :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  simp only [Function.comp_apply, map_sum, inner_sum, htT, map_smul, inner_smul_right, ht_orth,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hmem, ite_true]

private lemma ht_F_eq (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ)) : htF Q Q' f = f := by
  have hz : ⇑(htF Q Q' f - f) =ᵐ[volume] 0 := by
    refine ae_zero_of_orthogonal_hermite_prod Q Q' ((htF Q Q' f - f).memLp 2 two_ne_zero volume) ?_
    intro n j
    have h := ht_coeff_F Q Q' f (n, j)
    rw [← sub_eq_zero, ← inner_sub_right, ← map_sub, htJ_inner] at h
    simpa [htU, schwartzTensor_apply, eigenSchwartz_apply] using h
  have hc := ((htF Q Q' f - f).continuous.ae_eq_iff_eq volume continuous_zero).1 hz
  ext p
  have := congrFun hc p
  rw [sub_apply, Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- **Double Hermite expansion in `𝓢(ℝ²)`.** For oscillators `Q`, `Q'` with Hermite functions
`hₙ`, `h'ⱼ`, the square partial sums `∑_{n,j<N} ⟨hₙ ⊗ h'ⱼ, f⟩ hₙ ⊗ h'ⱼ` converge to `f` in the
Schwartz topology of `𝓢(ℝ × ℝ, ℂ)`. -/
theorem hermiteTensorSchwartz_expansion_tendsto (Q Q' : HarmonicOscillator)
    (f : 𝓢(ℝ × ℝ, ℂ)) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N ×ˢ Finset.range N,
      ⟪(schwartzTensor (eigenSchwartz Q i.1) (eigenSchwartz Q' i.2)).toLp 2, f.toLp 2⟫_ℂ •
        schwartzTensor (eigenSchwartz Q i.1) (eigenSchwartz Q' i.2)) atTop (𝓝 f) := by
  have h := ht_tendsto_F Q Q' f
  rw [ht_F_eq Q Q' f] at h
  exact h

/-- **Coefficient decay.** `|⟨hₙ ⊗ h'ⱼ, f⟩| ((n + 1)(j + 1))^a` is bounded for every `a`. -/
theorem hermiteTensorSchwartz_coeff_decay (Q Q' : HarmonicOscillator) (f : 𝓢(ℝ × ℝ, ℂ))
    (a : ℕ) :
    ∃ C : ℝ, ∀ n j : ℕ,
      ‖⟪(schwartzTensor (eigenSchwartz Q n) (eigenSchwartz Q' j)).toLp 2, f.toLp 2⟫_ℂ‖ *
        (((n : ℝ) + 1) * ((j : ℝ) + 1)) ^ a ≤ C :=
  ⟨_, fun n j => ht_decay Q Q' f a (n, j)⟩

/-- **Hermite products are dense in `𝓢(ℝ²)`.** -/
theorem hermiteTensorSchwartz_span_dense (Q Q' : HarmonicOscillator) :
    Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
      schwartzTensor (eigenSchwartz Q i.1) (eigenSchwartz Q' i.2)) : Set 𝓢(ℝ × ℝ, ℂ)) := by
  intro f
  refine mem_closure_of_tendsto (hermiteTensorSchwartz_expansion_tendsto Q Q' f)
    (Eventually.of_forall fun N => ?_)
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-! ### Tensor products with a fixed factor are continuous; density of `span {aₙ ⊗ bⱼ}` -/

private lemma ht_le_sup (f : 𝓢(ℝ, ℂ)) {a b k l : ℕ} (ha : a ≤ k) (hb : b ≤ l) :
    SchwartzMap.seminorm ℂ a b f ≤
      (Finset.Iic (k, l)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f :=
  Seminorm.le_def.mp (Finset.le_sup (f := fun q : ℕ × ℕ => SchwartzMap.seminorm ℂ q.1 q.2)
    (Finset.mem_Iic.2 (Prod.mk_le_mk.2 ⟨ha, hb⟩))) f

/-- `f ↦ f ⊗ g` as a continuous linear map. -/
private noncomputable def htTL (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  mkCLM (fun f p => f p.1 * g p.2) (fun f f' p => by simp [add_mul])
    (fun a f p => by simp [mul_assoc]) (fun f => (schwartzTensor f g).smooth ⊤)
    (fun n => ⟨Finset.Iic n, ∑ i ∈ Finset.range (n.2 + 1), (n.2.choose i : ℝ) *
      (SchwartzMap.seminorm ℂ 0 (n.2 - i) g + SchwartzMap.seminorm ℂ n.1 (n.2 - i) g),
      Finset.sum_nonneg fun i _ => by positivity, fun f p => by
        refine (ht_tensor_bound f g n.1 n.2 p).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have s1 := ht_le_sup f (le_refl n.1) hi'
        have s2 := ht_le_sup f (Nat.zero_le n.1) hi'
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [add_mul]
        refine add_le_add ?_ ?_
        · rw [mul_comm (SchwartzMap.seminorm ℂ 0 (n.2 - i) g)]
          exact mul_le_mul_of_nonneg_right s1 (apply_nonneg _ _)
        · rw [mul_comm (SchwartzMap.seminorm ℂ n.1 (n.2 - i) g)]
          exact mul_le_mul_of_nonneg_right s2 (apply_nonneg _ _)⟩)

private lemma htTL_apply (g f : 𝓢(ℝ, ℂ)) : htTL g f = schwartzTensor f g := rfl

/-- `g ↦ f ⊗ g` as a continuous linear map. -/
private noncomputable def htTR (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) ∘L htTL f

private lemma htTR_apply (f g : 𝓢(ℝ, ℂ)) : htTR f g = schwartzTensor f g := by
  ext p
  simp [htTR, compCLMOfContinuousLinearEquiv_apply, htTL_apply, mul_comm]

/-- If `span {aₙ}` and `span {bⱼ}` are dense in `𝓢(ℝ, ℂ)`, then `span {aₙ ⊗ bⱼ}` is dense in
`𝓢(ℝ × ℝ, ℂ)`. -/
theorem schwartzTensor_span_dense {a b : ℕ → 𝓢(ℝ, ℂ)}
    (ha : Dense (Submodule.span ℂ (Set.range a) : Set 𝓢(ℝ, ℂ)))
    (hb : Dense (Submodule.span ℂ (Set.range b) : Set 𝓢(ℝ, ℂ))) :
    Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ => schwartzTensor (a i.1) (b i.2)) :
      Set 𝓢(ℝ × ℝ, ℂ)) := by
  set V := (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
    schwartzTensor (a i.1) (b i.2))).topologicalClosure with hVdef
  have hV : IsClosed (V : Set 𝓢(ℝ × ℝ, ℂ)) := Submodule.isClosed_topologicalClosure _
  have h1 : ∀ j f, schwartzTensor f (b j) ∈ V := by
    intro j f
    have hle : (Submodule.span ℂ (Set.range a) : Set 𝓢(ℝ, ℂ)) ⊆ htTL (b j) ⁻¹' (V : Set _) := by
      have : Submodule.span ℂ (Set.range a) ≤ V.comap (htTL (b j) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ)) := by
        rw [Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(n, j), rfl⟩)
      exact fun x hx => this hx
    exact closure_minimal hle (hV.preimage (htTL (b j)).continuous) (ha f)
  have h2 : ∀ f g, schwartzTensor f g ∈ V := by
    intro f g
    have hle : (Submodule.span ℂ (Set.range b) : Set 𝓢(ℝ, ℂ)) ⊆ htTR f ⁻¹' (V : Set _) := by
      have : Submodule.span ℂ (Set.range b) ≤ V.comap (htTR f : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ × ℝ, ℂ)) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        show htTR f (b j) ∈ V
        rw [htTR_apply]; exact h1 j f
      exact fun x hx => this hx
    have := closure_minimal hle (hV.preimage (htTR f).continuous) (hb g)
    simpa [htTR_apply] using this
  have hD := hermiteTensorSchwartz_span_dense ⟨1, 1, one_pos, one_pos⟩ ⟨1, 1, one_pos, one_pos⟩
  have hle : (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
      schwartzTensor (eigenSchwartz ⟨1, 1, one_pos, one_pos⟩ i.1)
        (eigenSchwartz ⟨1, 1, one_pos, one_pos⟩ i.2)) : Set 𝓢(ℝ × ℝ, ℂ)) ⊆ V := by
    have : Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
        schwartzTensor (eigenSchwartz ⟨1, 1, one_pos, one_pos⟩ i.1)
          (eigenSchwartz ⟨1, 1, one_pos, one_pos⟩ i.2)) ≤ V := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h2 _ _
    exact fun x hx => this hx
  intro x
  have hx := closure_minimal hle hV (hD x)
  rwa [hVdef, Submodule.topologicalClosure_coe] at hx

/-- Dense spans are carried to dense spans by surjective continuous linear maps. -/
private lemma ht_dense_map {X Y ι : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] (L : X →L[ℂ] Y)
    (hL : Function.Surjective L) {v : ι → X}
    (hv : Dense (Submodule.span ℂ (Set.range v) : Set X)) :
    Dense (Submodule.span ℂ (Set.range fun i => L (v i)) : Set Y) := by
  refine (hL.denseRange.dense_image L.continuous hv).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  have h := Submodule.mem_map_of_mem (f := (L : X →ₗ[ℂ] Y)) hx
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

/-! ### Density of the Landau Schwartz modes -/

private lemma ht_chirp_inv (c : ℝ) (G : 𝓢(ℝ × ℝ, ℂ)) :
    smulLeftCLM ℂ (chirp c) (smulLeftCLM ℂ (chirp (-c)) G) = G := by
  ext p
  rw [smulLeftCLM_apply_apply (chirp_hasTemperateGrowth c),
    smulLeftCLM_apply_apply (chirp_hasTemperateGrowth (-c)), smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  have h : chirp c p * chirp (-c) p = 1 := by
    rw [chirp, chirp, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1; push_cast; ring
  rw [h, one_mul]

/-- **The Landau Schwartz modes are dense in `𝓢(ℝ²)`.** For `m, e, B > 0` and every auxiliary
oscillator `Q'`, the span of the planar Landau modes `Ψ_{n,j}` (`landauModeSchwartz`) is dense in
`𝓢(ℝ × ℝ, ℂ)` for the Schwartz topology. -/
theorem landauModeSchwartz_span_dense (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
      landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2) : Set 𝓢(ℝ × ℝ, ℂ)) := by
  set Qc := cyclotronOscillator m e B hMass hCharge hField
  set c := planarSlope e B
  have hF := ht_dense_map ((FourierTransform.fourierCLE ℂ 𝓢(ℝ, ℂ) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ)) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (FourierTransform.fourierCLE ℂ 𝓢(ℝ, ℂ)).surjective
    (hermiteSchwartz_span_dense Qc)
  have h0 := schwartzTensor_span_dense hF (hermiteSchwartz_span_dense Q')
  have h1 := ht_dense_map (smulLeftCLM ℂ (chirp c))
    (fun G => ⟨smulLeftCLM ℂ (chirp (-c)) G, ht_chirp_inv c G⟩) h0
  have h2 := ht_dense_map (compCLMOfContinuousLinearEquiv ℂ Complex.equivRealProdCLM)
    (fun G => ⟨compCLMOfContinuousLinearEquiv ℂ Complex.equivRealProdCLM.symm G, by
      ext v; simp only [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply]⟩) h1
  have h3 := ht_dense_map
    (((FourierTransform.fourierCLE ℂ 𝓢(ℂ, ℂ)).symm : 𝓢(ℂ, ℂ) ≃L[ℂ] 𝓢(ℂ, ℂ)) :
      𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ)) (FourierTransform.fourierCLE ℂ 𝓢(ℂ, ℂ)).symm.surjective h2
  have h4 := ht_dense_map (compCLMOfContinuousLinearEquiv ℂ Complex.equivRealProdCLM.symm)
    (fun G => ⟨compCLMOfContinuousLinearEquiv ℂ Complex.equivRealProdCLM G, by
      ext v; simp [compCLMOfContinuousLinearEquiv_apply]⟩) h3
  exact h4

/-- Every topological automorphism of `𝓢(ℝ²)` (in particular round 12's gauge map `S_α`) keeps the
Landau-mode span dense. -/
theorem landauModeSchwartz_span_dense_map (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (S : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ)) :
    Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
      S (landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2)) : Set 𝓢(ℝ × ℝ, ℂ)) :=
  ht_dense_map (S : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ)) S.surjective
    (landauModeSchwartz_span_dense m e B hMass hCharge hField Q')

/-! ### Tempered eigenfunctions -/

/-- **Tempered Landau eigenfunctions.** For every gauge `α` and `m, e, B > 0`, with `S_α` the gauge
automorphism `s ↦ e^{−iκxy} s` of `𝓢(ℝ²)` (`κ = αeB/ħ`), the gauge-transformed Landau modes
`S_α Ψ_{n,j}` span a dense subspace of `𝓢(ℝ²)`, and every continuous linear functional `T` on
`𝓢(ℝ²)` solving the weak eigen-equation `T(H_α u) = E T(u)` for all Schwartz `u` vanishes on all
modes `S_α Ψ_{n,j}` with `λ_n ≠ E`; in particular `T = 0` unless `E` is a Landau level. -/
theorem landauGauge_temperedEigenfunction (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) :
    ∃ S : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ),
      (∀ (s : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ),
        S s p = cexp (-(I * ((α * e * B / (Constants.ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * s p) ∧
      Dense (Submodule.span ℂ (Set.range fun i : ℕ × ℕ =>
        S (landauModeSchwartz m e B hMass hCharge hField Q' i.1 i.2)) : Set 𝓢(ℝ × ℝ, ℂ)) ∧
      ∀ (T : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] ℂ) (E : ℂ),
        (∀ u v : 𝓢(ℝ × ℝ, ℂ),
          (∀ x y, magneticHamiltonian α m e B (fun x' y' => u (x', y')) x y = v (x, y)) →
            T v = E * T u) →
        (∀ n j : ℕ, E ≠ (landauLevel m e B n : ℂ) →
          T (S (landauModeSchwartz m e B hMass hCharge hField Q' n j)) = 0) ∧
        ((∀ n : ℕ, E ≠ (landauLevel m e B n : ℂ)) → T = 0) := by
  obtain ⟨-, -, S, hS, -, hH⟩ := landauGauge_unitary_schwartz α m e B
  have hDense := landauModeSchwartz_span_dense_map m e B hMass hCharge hField Q' S
  refine ⟨S, hS, hDense, fun T E hT => ?_⟩
  have hmode : ∀ n j : ℕ, E ≠ (landauLevel m e B n : ℂ) →
      T (S (landauModeSchwartz m e B hMass hCharge hField Q' n j)) = 0 := by
    intro n j hE
    have h := hT (S (landauModeSchwartz m e B hMass hCharge hField Q' n j))
      (S ((landauLevel m e B n : ℂ) • landauModeSchwartz m e B hMass hCharge hField Q' n j))
      (fun x y => by rw [hH, schwartzLandauOp_landauModeSchwartz])
    rw [map_smul, map_smul, smul_eq_mul] at h
    have h0 : ((landauLevel m e B n : ℂ) - E) *
        T (S (landauModeSchwartz m e B hMass hCharge hField Q' n j)) = 0 := by
      rw [sub_mul, h, sub_self]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd (sub_eq_zero.1 h1).symm hE
    · exact h1
  refine ⟨hmode, fun hE => ?_⟩
  refine ContinuousLinearMap.ext_on hDense ?_
  rintro _ ⟨i, rfl⟩
  simp only [ContinuousLinearMap.zero_apply]
  exact hmode i.1 i.2 (hE i.1)

end Coelestis.AdvancedQuantum
