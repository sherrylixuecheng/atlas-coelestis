import Coelestis.GeneralRelativity.NullCutPullbackScreenArea

/-!
# GR-27 · Nondegenerate first cut: `det h > 0` propagates along the generators

`null_cut_area_le_of_generator_family` (and its transport form
`null_cut_area_le_of_null_generators_pullback`) assumes `det h > 0` on every cut strictly between
the first and the later cut, where `h = Eᵀ g E` is the pulled-back screen metric. This module
removes that hypothesis. It keeps only `det h > 0` on the first cut `s = 0`: the first cut is a
nondegenerate spacelike cross-section.

Positivity between the cuts follows from Liouville's argument:

* wherever `det h > 0`, Jacobi's formula (`screen_det_hasDerivAt`) and the pointwise identity
  `½ tr(h⁻¹ h′) = ∇ₐkᵃ` (`expansion_eq_pullback_screenExpansion`) give
  `(det h)′ = 2θ det h` with `θ = ∇ₐkᵃ` along the generator;
* `θ` is the expansion of one smooth field `k` on the chart, so it is continuous along the
  generator (`null_generator_expansion_hasDerivAt`) and bounded by some `C` on each compact arc;
* `det h · exp(2C s)` is then nondecreasing on any interval where `det h > 0`, so `det h` cannot
  reach `0` (`pos_of_hasDerivAt_mul_of_pos`, a first-zero argument).

No null energy condition is used for this step and no extra hypothesis is added. A focal point
(caustic) of the congruence would need `det h → 0`, so `∫ θ` would have to diverge to `-∞`.
That cannot happen while the generators are integral curves of a single smooth field `k` on
the chart for all `s ≥ 0`, which the host theorems already assume. Focal points of actual horizon
generators are therefore excluded by that existing hypothesis, not by a new one.

Not covered: the event horizon from asymptotic predictability, future completeness across charts,
and cuts with new or joining generators.

Catalogue: GR-27 (corollary `null_cut_area_le_of_generator_family_first_cut`; the other
declarations are unnumbered helpers).
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- Liouville-type comparison: a function continuous on `[0, T]`, positive at `0`, whose derivative
is `θ D` with `|θ| ≤ C` wherever it is positive, cannot reach zero on `[0, T]`. -/
theorem pos_of_hasDerivAt_mul_of_pos {D θ : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hCont : ContinuousOn D (Icc 0 T))
    (hDeriv : ∀ s ∈ Icc 0 T, 0 < D s → HasDerivAt D (θ s * D s) s)
    (hBound : ∀ s ∈ Icc 0 T, |θ s| ≤ C) (hStart : 0 < D 0) : 0 < D T := by
  by_contra hNeg
  rw [not_lt] at hNeg
  set S : Set ℝ := Icc 0 T ∩ D ⁻¹' Iic 0 with hS
  have hClosed : IsClosed S := hCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hNe : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hNeg⟩
  have hBdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  set σ := sInf S with hσdef
  have hσ : σ ∈ S := hClosed.csInf_mem hNe hBdd
  have hσ0 : 0 ≤ σ := hσ.1.1
  have hσT : σ ≤ T := hσ.1.2
  have hBefore : ∀ r ∈ Ico 0 σ, 0 < D r := by
    intro r hr
    by_contra hr'
    rw [not_lt] at hr'
    have : σ ≤ r := csInf_le hBdd ⟨⟨hr.1, hr.2.le.trans hσT⟩, hr'⟩
    exact absurd hr.2 (not_lt.mpr this)
  set f : ℝ → ℝ := fun r => D r * Real.exp (C * r) with hf
  set f' : ℝ → ℝ := fun r => θ r * D r * Real.exp (C * r) + D r * (Real.exp (C * r) * C)
    with hf'
  have hSub : Icc 0 σ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hσT
  have hMono : MonotoneOn f (Icc 0 σ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 σ) ?_ ?_ ?_
    · exact (hCont.mono hSub).mul (by fun_prop)
    · intro r hr
      rw [interior_Icc] at hr
      have hE : HasDerivAt (fun y => Real.exp (C * y)) (Real.exp (C * r) * C) r := by
        simpa using ((hasDerivAt_id r).const_mul C).exp
      exact ((hDeriv r (hSub (Ioo_subset_Icc_self hr))
        (hBefore r ⟨hr.1.le, hr.2⟩)).mul hE).hasDerivWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hDr := hBefore r ⟨hr.1.le, hr.2⟩
      have hθ : 0 ≤ θ r + C := by
        have := hBound r (hSub (Ioo_subset_Icc_self hr))
        linarith [neg_abs_le (θ r)]
      have hEq : f' r = D r * Real.exp (C * r) * (θ r + C) := by
        simp only [hf']
        ring
      rw [hEq]
      exact mul_nonneg (mul_nonneg hDr.le (Real.exp_pos _).le) hθ
  have hLe : f 0 ≤ f σ := hMono ⟨le_rfl, hσ0⟩ ⟨hσ0, le_rfl⟩ hσ0
  have hf0 : f 0 = D 0 := by simp [hf]
  have hfσ : f σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hσ.2 (Real.exp_pos _).le
  linarith

/-- **Nondegeneracy propagates along the generators.** If the screen metric `h = Eᵀ g E` of the
first cut has `det h > 0`, it keeps `det h > 0` on the whole future ray. Wherever `det h > 0`,
Jacobi's formula and the pointwise identity `½ tr(h⁻¹ h′) = ∇ₐkᵃ` give `(det h)′ = 2θ det h`. The
expansion `θ = ∇ₐkᵃ` of the smooth field `k` is continuous, hence bounded, along each compact arc
of the generator, so `det h` cannot reach zero. -/
theorem pullback_screen_det_pos {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    {γ : ℝ → Fin n → ℝ} {E : ℝ → Matrix (Fin n) ι ℝ}
    (hγU : ∀ s, 0 ≤ s → γ s ∈ U) (hγ : ∀ s, 0 ≤ s → HasDerivAt γ (v (γ s)) s)
    (hTangent : ∀ s, 0 ≤ s → v (γ s) ≠ 0)
    (hTransport : ∀ s, 0 ≤ s → ∀ a A,
      HasDerivAt (fun r => E r a A) (∑ d, pd d (fun z => v z a) (γ s) * E s d A) s)
    (hScreenNull : ∀ A, v (γ 0) ⬝ᵥ (g (γ 0) *ᵥ fun a => E 0 a A) = 0)
    (hFirstPositive : 0 < ((E 0)ᵀ * g (γ 0) * E 0).det) {T : ℝ} (hT : 0 ≤ T) :
    0 < ((E T)ᵀ * g (γ T) * E T).det := by
  have hEntry (s : ℝ) (i j : ι) :
      ((E s)ᵀ * g (γ s) * E s) i j = (E s)ᵀ i ⬝ᵥ (g (γ s) *ᵥ (E s)ᵀ j) := by
    rw [mul_mul_apply]
  have hDeriv (s : ℝ) (hs : 0 ≤ s) (i j : ι) :
      HasDerivAt (fun r => ((E r)ᵀ * g (γ r) * E r) i j)
        (((E s)ᵀ * (g (γ s) * covDMat g v (γ s)) * E s +
          ((E s)ᵀ * (g (γ s) * covDMat g v (γ s)) * E s)ᵀ) i j) s := by
    simp only [hEntry]
    refine (screen_pairing_hasDerivAt hgL.1 (hγU s hs) (hγ s hs)
      (u := fun r => (E r)ᵀ i) (w := fun r => (E r)ᵀ j)
      (fun a => hTransport s hs a i) (fun a => hTransport s hs a j)).congr_deriv ?_
    rw [Matrix.add_apply, transpose_apply, mul_mul_apply, mul_mul_apply]
  have hNull (s : ℝ) (hs : 0 ≤ s) : (E s)ᵀ *ᵥ (g (γ s) *ᵥ v (γ s)) = 0 := by
    funext A
    have hOrth := screen_null_orthogonal hgL.1 hv hgeo hnull (γ := γ)
      (u := fun r => (E r)ᵀ A) hγU hγ (fun r hr a => hTransport r hr a A) (hScreenNull A) hs
    have hSym : (E s)ᵀ A ⬝ᵥ (g (γ s) *ᵥ v (γ s)) = v (γ s) ⬝ᵥ (g (γ s) *ᵥ (E s)ᵀ A) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hgL.1.symm _ (hγU s hs), dotProduct_comm]
    rw [Pi.zero_apply, ← hOrth, ← hSym]
    rfl
  set θ : ℝ → ℝ := fun s => 2 * expansion g v (γ s) with hθ
  have hDetDeriv : ∀ s ∈ Icc 0 T, 0 < ((E s)ᵀ * g (γ s) * E s).det →
      HasDerivAt (fun r => ((E r)ᵀ * g (γ r) * E r).det)
        (θ s * ((E s)ᵀ * g (γ s) * E s).det) s := by
    intro s hs hpos
    have hJ := screen_det_hasDerivAt (fun r => (E r)ᵀ * g (γ r) * E r) _ s
      (hDeriv s hs.1) hpos.ne'
    have hExp := expansion_eq_pullback_screenExpansion hgL hv hgeo hnull hDim (hγU s hs.1)
      (hTangent s hs.1) (E s) (hNull s hs.1) (isUnit_iff_ne_zero.mpr hpos.ne')
    unfold screenExpansion at hExp
    refine hJ.congr_deriv ?_
    simp only [hθ, hExp]
    ring
  have hDetCont : ContinuousOn (fun r => ((E r)ᵀ * g (γ r) * E r).det) (Icc 0 T) := by
    intro s hs
    have hM : ContinuousAt (fun r => (E r)ᵀ * g (γ r) * E r) s :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hDeriv s hs.1 i j).continuousAt
    exact ((continuous_id.matrix_det).continuousAt.comp hM).continuousWithinAt
  have hθCont : ContinuousOn θ (Icc 0 T) := by
    intro s hs
    exact ((null_generator_expansion_hasDerivAt hgL.1 hv (hγU s hs.1)
      (hγ s hs.1)).continuousAt.const_mul 2).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hθCont
  exact pos_of_hasDerivAt_mul_of_pos hT hDetCont hDetDeriv
    (fun s hs => by simpa [Real.norm_eq_abs] using hC s hs) hFirstPositive

/-- GR-27 area comparison with the pulled-back screen metric, assuming nondegeneracy only on the
first cut. `pullback_screen_det_pos` supplies `det h > 0` between the cuts. -/
theorem null_cut_area_le_of_null_generators_pullback_first_cut {n : ℕ}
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
    (hFirstPositive : ∀ x, 0 < ((E x 0)ᵀ * g (γ x 0) * E x 0).det)
    (hFirstArea : Integrable (fun x => Real.sqrt ((E x 0)ᵀ * g (γ x 0) * E x 0).det) μ)
    (hLaterArea :
      Integrable (fun x => Real.sqrt ((E x (t x))ᵀ * g (γ x (t x)) * E x (t x)).det) μ) :
    (∫ x, Real.sqrt ((E x 0)ᵀ * g (γ x 0) * E x 0).det ∂μ) ≤
      ∫ x, Real.sqrt ((E x (t x))ᵀ * g (γ x (t x)) * E x (t x)).det ∂μ :=
  null_cut_area_le_of_null_generators_pullback hgL hv hgeo hnull hn hDim μ γ E t hLater
    hGeneratorU hGenerator hTangent hRotationFree hNullEnergy hScreenTransport hScreenNull
    (fun x _ hs => pullback_screen_det_pos hgL hv hgeo hnull hDim (hGeneratorU x)
      (hGenerator x) (hTangent x) (hScreenTransport x) (hScreenNull x) (hFirstPositive x)
      hs.1.le)
    hFirstArea hLaterArea

/-- **GR-27 area comparison for a `C²` family of null geodesic generators with a nondegenerate
first cut.** As `null_cut_area_le_of_generator_family`, but `det h > 0` is assumed only on the first
cut `s = 0` (a nondegenerate spacelike cross-section). Positivity between the cuts follows: the
generators are integral curves of one smooth field `k` on the chart, so `det h` obeys
`(det h)′ = 2θ det h` with `θ` bounded on compact arcs and cannot vanish. -/
theorem null_cut_area_le_of_generator_family_first_cut {n : ℕ}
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
    (hFirstPositive : ∀ y,
      0 < ((Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a)ᵀ * g (F (y, 0)) *
        Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a).det)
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
  null_cut_area_le_of_null_generators_pullback_first_cut hgL hv hgeo hnull hn hDim μ
    (fun y s => F (y, s)) (fun y s => Matrix.of fun a A => fderiv ℝ F (y, s) (Pi.single A 1, 0) a)
    t hLater hFU hFlow hTangent hRotationFree hNullEnergy
    (fun y _ hs a A => screen_transport_of_generator_family hgL.1.isOpen hv F hF hFU hFlow y hs a A)
    hScreenNull hFirstPositive hFirstArea hLaterArea

end Coelestis.GeneralRelativity
