import Coelestis.QuantumFieldTheory.WignerMassivePoincareParent
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# QF-02 · Translation spectral projections on the massive shell

Spatial translations in the inhomogeneous Wigner formula supply all Euclidean
characters of the three-momentum chart. Uniqueness of the characteristic
function of finite measures gives Fourier uniqueness for integrable complex
densities. Consequently, a closed translation-invariant L² subspace is
stable under every measurable indicator projection.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory MatrixGroups Lorentz Lorentz.Vector
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "A" => Lorentz.Vector 3
local notation "Spin" => SL(2, ℂ)

private theorem character_continuous (t : V3) :
    Continuous (fun p : V3 => Complex.exp ((⟪p, t⟫_ℝ : ℝ) * Complex.I)) := by
  fun_prop

private theorem integrable_mul_character {μ : Measure V3} {F : V3 → ℂ}
    (hF : Integrable F μ) (t : V3) :
    Integrable (fun p => F p * Complex.exp ((⟪p, t⟫_ℝ : ℝ) * Complex.I)) μ := by
  refine hF.norm.mono' (hF.aestronglyMeasurable.mul (character_continuous t).aestronglyMeasurable)
    (ae_of_all _ fun p => ?_)
  simp [Complex.norm_exp_ofReal_mul_I]

private theorem real_density_fourier_unique {μ : Measure V3} [SigmaFinite μ]
    {r : V3 → ℝ} (hr : Integrable r μ)
    (h : ∀ t : V3, (∫ p, (r p : ℂ) * Complex.exp ((⟪p, t⟫_ℝ : ℝ) * Complex.I) ∂μ) = 0) :
    r =ᵐ[μ] 0 := by
  let positivePart (p : V3) := max (r p) 0
  let negativePart (p : V3) := max (-r p) 0
  have hPos : Integrable positivePart μ := hr.pos_part
  have hNeg : Integrable negativePart μ := hr.neg.pos_part
  let μpos := μ.withDensity (fun p => ENNReal.ofReal (positivePart p))
  let μneg := μ.withDensity (fun p => ENNReal.ofReal (negativePart p))
  let _ : IsFiniteMeasure μpos := ⟨by
    dsimp only [μpos]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hPos.lintegral_lt_top⟩
  let _ : IsFiniteMeasure μneg := ⟨by
    dsimp only [μneg]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hNeg.lintegral_lt_top⟩
  have hpositivePart := hPos.aemeasurable.ennreal_ofReal
  have hnegativePart := hNeg.aemeasurable.ennreal_ofReal
  have hpositivePartpos (p : V3) : 0 ≤ positivePart p := le_max_right _ _
  have hnegativePartpos (p : V3) : 0 ≤ negativePart p := le_max_right _ _
  have hDiff (p : V3) : positivePart p - negativePart p = r p := by
    by_cases hp : 0 ≤ r p
    · simp [positivePart, negativePart, max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
    · simp [positivePart, negativePart, max_eq_right (le_of_not_ge hp), max_eq_left (neg_nonneg.mpr (le_of_not_ge hp))]
  have hEq : μpos = μneg := by
    apply Measure.ext_of_charFun
    funext t
    simp only [charFun_apply, μpos, μneg]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hpositivePart (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hnegativePart (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hpositivePartpos _), ENNReal.toReal_ofReal (hnegativePartpos _), Complex.real_smul]
    apply sub_eq_zero.mp
    have hInt := integral_sub (integrable_mul_character hPos.ofReal t)
      (integrable_mul_character hNeg.ofReal t)
    refine hInt.symm.trans (Eq.trans ?_ (h t))
    apply integral_congr_ae
    exact ae_of_all μ fun p => by
      dsimp only
      rw [← sub_mul]
      congr 1
      apply Complex.ext
      · change positivePart p - negativePart p = r p
        exact hDiff p
      · change (0 : ℝ) - 0 = 0
        exact sub_zero 0
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hpositivePart hnegativePart).mp hEq] with p hp
  have hReal := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_ofReal (hpositivePartpos p), ENNReal.toReal_ofReal (hnegativePartpos p)] at hReal
  exact (hDiff p).symm.trans (sub_eq_zero.mpr hReal)

/-- The Euclidean Fourier characters separate integrable complex densities
with respect to any sigma-finite measure on the spatial chart. -/
theorem wigner_fourier_density_unique {μ : Measure V3} [SigmaFinite μ]
    {F : V3 → ℂ} (hF : Integrable F μ)
    (hZero : ∀ t : V3, (∫ p, F p * Complex.exp ((⟪p, t⟫_ℝ : ℝ) * Complex.I) ∂μ) = 0) :
    F =ᵐ[μ] 0 := by
  let χ (t p : V3) := Complex.exp ((⟪p, t⟫_ℝ : ℝ) * Complex.I)
  have hConj : Integrable (fun p => conj (F p)) μ :=
    hF.norm.mono' (continuous_conj.comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (ae_of_all _ fun p => by simp)
  have hConjZero (t : V3) : (∫ p, conj (F p) * χ t p ∂μ) = 0 := calc
    _ = ∫ p, conj (F p * χ (-t) p) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by simp [χ, ← Complex.exp_conj]
    _ = 0 := by rw [integral_conj, hZero]; simp
  have hReal (p : V3) : (↑(F p).re : ℂ) = (F p + conj (F p)) / 2 := by
    apply Complex.ext <;> simp
  have hImag (p : V3) : (↑(F p).im : ℂ) = (F p - conj (F p)) / (2 * Complex.I) := by
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring
  have hRe := real_density_fourier_unique hF.re (fun t => by
    change (∫ p, (↑(F p).re : ℂ) * χ t p ∂μ) = 0
    simp_rw [hReal, div_mul_eq_mul_div, add_mul]
    rw [integral_div, integral_add (integrable_mul_character hF t)
      (integrable_mul_character hConj t), hZero, hConjZero]
    simp)
  have hIm := real_density_fourier_unique hF.im (fun t => by
    change (∫ p, (↑(F p).im : ℂ) * χ t p ∂μ) = 0
    simp_rw [hImag, div_mul_eq_mul_div, sub_mul]
    rw [integral_div, integral_sub (integrable_mul_character hF t)
      (integrable_mul_character hConj t), hZero, hConjZero]
    simp)
  filter_upwards [hRe, hIm] with p hpRe hpIm
  exact Complex.ext hpRe hpIm

private theorem spatial_translation_pairing (m : ℝ) (p t : V3) :
    wignerMassivePhasePairing m
      ⟨Sum.elim (fun _ => 0) ![-t 1, -t 2, -t 0]⟩ p = ⟪p, t⟫_ℝ := by
  rw [wignerMassivePhasePairing, minkowskiProduct_toCoord]
  simp [wignerMassiveMomentum, PiLp.inner_apply, RCLike.inner_apply,
    Fin.sum_univ_three]
  ring

set_option maxHeartbeats 900000 in
/-- A closed translation-invariant subspace of the actual massive induced
representation is invariant under all measurable spatial momentum projections.
Its vectors are pointwise orthogonal almost everywhere to every vector of its
Hilbert orthogonal complement. -/
theorem wigner_massive_translation_spectral_projections {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [DistribMulAction Spin A] [MulAction Spin V3] (m : ℝ)
    (b : V3 → Spin) (hBoost : ∀ p : V3, b p • (0 : V3) = p)
    (ρ : MulAction.stabilizer Spin (0 : V3) →* (V ≃ₗᵢ[ℂ] V))
    (W : (Multiplicative A ⋊[wignerTranslationAut A Spin] Spin) →*
      (Lp V 2 (wignerMassiveMeasure m) ≃ₗᵢ[ℂ] Lp V 2 (wignerMassiveMeasure m)))
    (hFormula : ∀ k (f : Lp V 2 (wignerMassiveMeasure m)),
      ⇑(W k f) =ᵐ[wignerMassiveMeasure m] wignerPoincareMap
        (wignerMassivePhasePairing m) (0 : V3) b hBoost ρ k.left.toAdd k.right (⇑f))
    (P : Submodule ℂ (Lp V 2 (wignerMassiveMeasure m)))
    (hClosed : IsClosed (P : Set (Lp V 2 (wignerMassiveMeasure m))))
    (hInvariant : ∀ (a : A) (f : Lp V 2 (wignerMassiveMeasure m)), f ∈ P →
      W (SemidirectProduct.inl (Multiplicative.ofAdd a)) f ∈ P) :
    (∀ f ∈ P, ∀ g ∈ Pᗮ, ∀ᵐ p ∂wignerMassiveMeasure m, ⟪g p, f p⟫_ℂ = 0) ∧
    ∀ (f : Lp V 2 (wignerMassiveMeasure m)), f ∈ P → ∀ s : Set V3, MeasurableSet s →
      ∃ F ∈ P, ⇑F =ᵐ[wignerMassiveMeasure m] s.indicator (⇑f) := by
  let μ := wignerMassiveMeasure m
  let _ : SigmaFinite μ := by unfold μ wignerMassiveMeasure; infer_instance
  have hOrth (f : Lp V 2 μ) (hf : f ∈ P) (g : Lp V 2 μ) (hg : g ∈ Pᗮ) :
      ∀ᵐ p ∂μ, ⟪g p, f p⟫_ℂ = 0 := by
    have hgf := L2.integrable_inner (𝕜 := ℂ) g f
    refine wigner_fourier_density_unique hgf fun t => ?_
    let a : A := ⟨Sum.elim (fun _ => 0) ![-t 1, -t 2, -t 0]⟩
    let k : Multiplicative A ⋊[wignerTranslationAut A Spin] Spin :=
      SemidirectProduct.inl (Multiplicative.ofAdd a)
    have hW : ⇑(W k f) =ᵐ[μ] fun p =>
        Complex.exp ((⟪p, t⟫_ℝ : ℝ) * Complex.I) • f p := by
      have hRaw := hFormula k f
      refine hRaw.trans (ae_of_all μ fun p => ?_)
      change wignerPoincareMap (wignerMassivePhasePairing m)
        (0 : V3) b hBoost ρ a 1 (⇑f) p = _
      rw [wignerPoincareMap, wigner_induced_map_one, wignerTranslationPhase]
      rw [show wignerMassivePhasePairing m a p = ⟪p, t⟫_ℝ from spatial_translation_pairing m p t]
      rfl
    have hz : ⟪g, W k f⟫_ℂ = 0 := (P.mem_orthogonal' g).mp hg _ (hInvariant a f hf)
    calc
      _ = ∫ p, ⟪g p, W k f p⟫_ℂ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hW] with p hp
        rw [hp, inner_smul_right, mul_comm]
      _ = ⟪g, W k f⟫_ℂ := (L2.inner_def g (W k f)).symm
      _ = 0 := hz
  refine ⟨hOrth, ?_⟩
  intro f hf s hs
  let hMem := (Lp.memLp f).indicator hs.nullMeasurableSet
  let F := hMem.toLp (s.indicator (⇑f))
  have hF : ⇑F =ᵐ[μ] s.indicator (⇑f) := hMem.coeFn_toLp
  refine ⟨F, ?_, hF⟩
  rw [← hClosed.submodule_topologicalClosure_eq, ← P.orthogonal_orthogonal_eq_closure]
  apply (Pᗮ.mem_orthogonal F).mpr
  intro g hg
  rw [L2.inner_def]
  have hZero : (fun p => ⟪g p, F p⟫_ℂ) =ᵐ[μ] 0 := by
    filter_upwards [hF, hOrth f hf g hg] with p hp hz
    by_cases hps : p ∈ s <;> simp [hp, Set.indicator, hps, hz]
  rw [integral_congr_ae hZero]
  exact integral_zero _ _

end Coelestis.QuantumFieldTheory
