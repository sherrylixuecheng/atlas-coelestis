import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# FL-20 · Reflection, reality, and the doubly periodic vertical coordinate

Changing the sign of selected coordinates on the unit product torus changes
the same signs in the Fourier indices. Complex conjugation conjugates the
coefficient at the opposite index. For physical height `z`, the circle
coordinate is `z / 2`. An odd vertical field vanishes at both plates, and
an even field has zero vertical derivative there when differentiable.
-/

set_option autoImplicit false
open Filter MeasureTheory UnitAddTorus
open scoped ComplexConjugate ENNReal

namespace Coelestis.ContinuumMechanics

local notation "Tμ" d => Measure.pi (fun _ : d => AddCircle.haarAddCircle (T := (1 : ℝ)))
local notation "TL²" d => Lp ℂ 2 (Tμ d)

/-- Reflect precisely the coordinates selected by the mask. The same map acts
on torus points and on their Fourier indices. -/
def rayleighTorusReflect {d G : Type*} [Neg G] (mask : d → Bool) (x : d → G) : d → G :=
  fun i => if mask i then -x i else x i

/-- Restriction to a physical vertical line, with the doubled vertical period normalized to one. -/
noncomputable def rayleighTorusVerticalLine (x : UnitAddTorus (Fin 3)) (z : ℝ) :
    UnitAddTorus (Fin 3) :=
  Function.update x 2 ((z / 2 : ℝ) : UnitAddCircle)

private theorem rayleighTorusReflect_involutive {d G : Type*} [InvolutiveNeg G]
    (mask : d → Bool) : Function.Involutive (rayleighTorusReflect (G := G) mask) := by
  intro x
  funext i
  cases hi : mask i <;> simp [rayleighTorusReflect, hi]

private theorem rayleighTorusReflect_neg {d G : Type*} [InvolutiveNeg G]
    (mask : d → Bool) (x : d → G) :
    rayleighTorusReflect mask (-x) = -(rayleighTorusReflect mask x) := by
  funext i
  cases hi : mask i <;> simp [rayleighTorusReflect, hi]

private theorem rayleighTorusReflect_measurePreserving {d : Type*} [Fintype d]
    (mask : d → Bool) :
    MeasurePreserving (rayleighTorusReflect (G := UnitAddCircle) mask) (Tμ d) (Tμ d) := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := (1 : ℝ))))
  haveI : μ.IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular AddCircle.haarAddCircle
  have hId : MeasurePreserving (fun z : UnitAddCircle => z) μ μ := MeasurePreserving.id μ
  have hNeg : MeasurePreserving (fun z : UnitAddCircle => -z) μ μ := Measure.measurePreserving_neg μ
  exact measurePreserving_pi (fun _ : d => μ) (fun _ : d => μ)
    (f := fun i (z : UnitAddCircle) => if mask i then -z else z)
    (fun i => by
      cases hi : mask i
      · simpa [hi] using hId
      · simpa [hi] using hNeg)

/-- A Fourier monomial reflected in space is the monomial with reflected index. -/
theorem rayleigh_mFourier_reflect {d : Type*} [Fintype d]
    (mask : d → Bool) (j : d → ℤ) (x : UnitAddTorus d) :
    mFourier j (rayleighTorusReflect mask x) = mFourier (rayleighTorusReflect mask j) x := by
  unfold mFourier
  apply Finset.prod_congr rfl
  intro i _
  cases hi : mask i <;>
    simp [rayleighTorusReflect, hi, AddCircle.fourier_apply]

private theorem rayleigh_mFourierCoeff_congr {d : Type*} [Fintype d]
    {f g : UnitAddTorus d → ℂ} (h : f =ᵐ[Tμ d] g) (j : d → ℤ) :
    mFourierCoeff f j = mFourierCoeff g j :=
  integral_congr_ae (h.mono fun x hx => congrArg (mFourier (-j) x • ·) hx)

private theorem rayleigh_mFourierCoeff_reflect {d : Type*} [Fintype d]
    (mask : d → Bool) (f : UnitAddTorus d → ℂ) (j : d → ℤ) :
    mFourierCoeff (fun x => f (rayleighTorusReflect mask x)) j =
      mFourierCoeff f (rayleighTorusReflect mask j) := by
  let R := rayleighTorusReflect (G := UnitAddCircle) mask
  have hm := rayleighTorusReflect_measurePreserving mask
  let e := MeasurableEquiv.ofInvolutive R (rayleighTorusReflect_involutive mask) hm.measurable
  have he : MeasurePreserving e (Tμ d) (Tμ d) := hm
  change (∫ x, mFourier (-j) x • f (R x) ∂Tμ d) =
    ∫ x, mFourier (-(rayleighTorusReflect mask j)) x • f x ∂Tμ d
  refine Eq.trans ?_ (he.integral_comp' (fun x => mFourier (-(rayleighTorusReflect mask j)) x • f x))
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change mFourier (-j) x • f (R x) =
    mFourier (-(rayleighTorusReflect mask j)) (rayleighTorusReflect mask x) • f (R x)
  rw [rayleigh_mFourier_reflect, rayleighTorusReflect_neg, rayleighTorusReflect_involutive]

/-- Reflecting an L² function reflects its Fourier coefficients. -/
theorem rayleigh_mFourierBasis_reflect {d : Type*} [Fintype d]
    (mask : d → Bool) (f g : TL² d)
    (h : (g : UnitAddTorus d → ℂ) =ᵐ[Tμ d] fun x => f (rayleighTorusReflect mask x))
    (j : d → ℤ) :
    mFourierBasis.repr g j = mFourierBasis.repr f (rayleighTorusReflect mask j) := by
  rw [mFourierBasis_repr, mFourierBasis_repr, rayleigh_mFourierCoeff_congr h,
    rayleigh_mFourierCoeff_reflect]

/-- Conjugating an L² field conjugates the coefficient at the opposite index. -/
theorem rayleigh_mFourierBasis_conj {d : Type*} [Fintype d] (f g : TL² d)
    (h : (g : UnitAddTorus d → ℂ) =ᵐ[Tμ d] fun x => conj (f x))
    (j : d → ℤ) :
    mFourierBasis.repr g j = conj (mFourierBasis.repr f (-j)) := by
  rw [mFourierBasis_repr, mFourierBasis_repr, rayleigh_mFourierCoeff_congr h]
  unfold mFourierCoeff
  rw [← integral_conj]
  simp only [neg_neg, smul_eq_mul, map_mul, mFourier_neg]

/-- Coefficient parity is equivalent to spatial parity in L². In particular
the choices `c = 1` and `c = -1` give even and odd fields. -/
theorem rayleigh_mFourierBasis_parity_iff {d : Type*} [Fintype d]
    (mask : d → Bool) (f : TL² d) (c : ℂ) :
    (∀ j : d → ℤ, mFourierBasis.repr f (rayleighTorusReflect mask j) =
      c * mFourierBasis.repr f j) ↔
    (∀ᵐ x ∂Tμ d, f (rayleighTorusReflect mask x) = c * f x) := by
  let hm := rayleighTorusReflect_measurePreserving mask
  let g := Lp.compMeasurePreserving _ hm f
  have hg := Lp.coeFn_compMeasurePreserving f hm
  have hs := Lp.coeFn_smul c f
  have hRepr (j : d → ℤ) : mFourierBasis.repr (c • f) j = c * mFourierBasis.repr f j := by
    rw [map_smul]
    rfl
  constructor
  · intro h
    have heq : g = c • f := by
      apply (mFourierBasis (d := d)).repr.injective
      ext j
      rw [rayleigh_mFourierBasis_reflect mask f g hg, h, hRepr]
    filter_upwards [hg, hs] with x h1 h2
    change g x = f (rayleighTorusReflect mask x) at h1
    rw [← h1, heq, h2]
    rfl
  · intro h j
    have hEq : g = c • f := by
      apply Lp.ext
      filter_upwards [hg, hs, h] with x h1 h2 h3
      exact h1.trans (h3.trans h2.symm)
    rw [← rayleigh_mFourierBasis_reflect mask f g hg, hEq, hRepr]

/-- Hermitian coefficients characterize a real L² field. -/
theorem rayleigh_mFourierBasis_reality_iff {d : Type*} [Fintype d] (f : TL² d) :
    (∀ j : d → ℤ, mFourierBasis.repr f (-j) = conj (mFourierBasis.repr f j)) ↔
    (∀ᵐ x ∂Tμ d, (f x).im = 0) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  let g := L.compLpL 2 (Tμ d) f
  have hg : (g : UnitAddTorus d → ℂ) =ᵐ[Tμ d] fun x => conj (f x) :=
    L.coeFn_compLpL f
  have hreal (z : ℂ) : conj z = z ↔ z.im = 0 := by
    constructor
    · intro hz
      have hi := congrArg Complex.im hz
      simp only [Complex.conj_im] at hi
      linarith
    · intro hz
      apply Complex.ext
      · simp
      · simp [hz]
  constructor
  · intro h
    have heq : g = f := by
      apply (mFourierBasis (d := d)).repr.injective
      ext j
      rw [rayleigh_mFourierBasis_conj f g hg, h, Complex.conj_conj]
    filter_upwards [hg] with x hx
    rw [heq] at hx
    exact (hreal _).mp hx.symm
  · intro h j
    have heq : g = f := by
      apply Lp.ext
      filter_upwards [hg, h] with x h1 h2
      exact h1.trans ((hreal _).mpr h2)
    have hj := rayleigh_mFourierBasis_conj f g hg (-j)
    simpa only [heq, neg_neg] using hj

private theorem rayleighTorusVerticalLine_reflect (x : UnitAddTorus (Fin 3)) (z : ℝ) :
    rayleighTorusReflect (fun i => decide (i = 2)) (rayleighTorusVerticalLine x z) =
      rayleighTorusVerticalLine x (-z) := by
  funext i
  by_cases hi : i = 2
  · subst i
    simp only [rayleighTorusReflect, rayleighTorusVerticalLine, decide_true, ite_true,
      Function.update_self, neg_div, AddCircle.coe_neg]
  · simp [rayleighTorusReflect, rayleighTorusVerticalLine, hi, Function.update_of_ne]

private theorem rayleighTorusVerticalLine_periodic (x : UnitAddTorus (Fin 3)) :
    Function.Periodic (rayleighTorusVerticalLine x) 2 := by
  intro z
  unfold rayleighTorusVerticalLine
  rw [show (z + 2) / 2 = z / 2 + 1 by ring]
  rw [AddCircle.coe_add_period (p := (1 : ℝ))]

/-- Odd vertical parity gives zero physical values on both plates. -/
theorem rayleigh_torus_odd_plate_trace (f : UnitAddTorus (Fin 3) → ℂ)
    (h : ∀ x, f (rayleighTorusReflect (fun i => decide (i = 2)) x) = -f x)
    (x : UnitAddTorus (Fin 3)) :
    f (rayleighTorusVerticalLine x 0) = 0 ∧ f (rayleighTorusVerticalLine x 1) = 0 := by
  have hOdd (z : ℝ) : f (rayleighTorusVerticalLine x (-z)) =
      -f (rayleighTorusVerticalLine x z) := by
    rw [← rayleighTorusVerticalLine_reflect]
    exact h _
  have hleft := hOdd 0
  rw [neg_zero] at hleft
  have hright := hOdd 1
  have hPeriod := rayleighTorusVerticalLine_periodic x (-1)
  norm_num at hPeriod
  rw [← hPeriod] at hright
  exact ⟨by linear_combination hleft / 2, by linear_combination hright / 2⟩

private theorem deriv_plate_reflection (g : ℝ → ℂ) (a : ℝ)
    (hg : DifferentiableAt ℝ g a) (h : ∀ z, g (2 * a - z) = g z) :
    deriv g a = 0 := by
  have ha : 2 * a - a = a := by ring
  have hin : HasDerivAt (fun z => 2 * a - z) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub (2 * a)
  have hd := HasDerivAt.scomp_of_eq a hg.hasDerivAt hin ha.symm
  have hReflect : (fun z => g (2 * a - z)) = g := funext h
  change HasDerivAt (fun z => g (2 * a - z)) ((-1 : ℝ) • deriv g a) a at hd
  rw [hReflect] at hd
  have hz : deriv g a = -deriv g a := by simpa using hd.deriv
  linear_combination hz / 2

/-- Even vertical parity gives free slip at both plates for a differentiable
physical vertical profile. -/
theorem rayleigh_torus_even_plate_derivative (f : UnitAddTorus (Fin 3) → ℂ)
    (h : ∀ x, f (rayleighTorusReflect (fun i => decide (i = 2)) x) = f x)
    (x : UnitAddTorus (Fin 3))
    (h0 : DifferentiableAt ℝ (fun z => f (rayleighTorusVerticalLine x z)) 0)
    (h1 : DifferentiableAt ℝ (fun z => f (rayleighTorusVerticalLine x z)) 1) :
    deriv (fun z => f (rayleighTorusVerticalLine x z)) 0 = 0 ∧
    deriv (fun z => f (rayleighTorusVerticalLine x z)) 1 = 0 := by
  let g := fun z => f (rayleighTorusVerticalLine x z)
  have hEven (z : ℝ) : g (-z) = g z := by
    dsimp [g]
    rw [← rayleighTorusVerticalLine_reflect]
    exact h _
  refine ⟨deriv_plate_reflection g 0 h0 (fun z => ?_),
    deriv_plate_reflection g 1 h1 (fun z => ?_)⟩
  · simpa using hEven z
  · rw [show (2 : ℝ) * 1 - z = -z + 2 by ring]
    change f (rayleighTorusVerticalLine x (-z + 2)) = g z
    rw [rayleighTorusVerticalLine_periodic x (-z)]
    exact hEven z

/-- Coefficient parity of a continuous field holds pointwise on the torus. -/
theorem rayleigh_mFourier_continuous_parity {d : Type*} [Fintype d]
    (mask : d → Bool) (f : C(UnitAddTorus d, ℂ)) (c : ℂ)
    (h : ∀ j : d → ℤ, mFourierCoeff f (rayleighTorusReflect mask j) = c * mFourierCoeff f j) :
    ∀ x, f (rayleighTorusReflect mask x) = c * f x := by
  let fL : TL² d := f.toLp 2 (Tμ d) ℂ
  have hFL (j : d → ℤ) : mFourierBasis.repr fL j = mFourierCoeff f j :=
    (mFourierBasis_repr fL j).trans (mFourierCoeff_toLp f j)
  have hp := (rayleigh_mFourierBasis_parity_iff mask fL c).mp
    (fun j => by simp only [hFL, h])
  have hcoe := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (Tμ d) f
  have hRef :=
    (rayleighTorusReflect_measurePreserving mask).quasiMeasurePreserving.ae_eq_comp hcoe
  have hAE : (fun x => f (rayleighTorusReflect mask x)) =ᵐ[Tμ d] fun x => c * f x := by
    filter_upwards [hp, hcoe, hRef] with x hpX hcoeX hRefX
    exact hRefX.symm.trans (hpX.trans (congrArg (c * ·) hcoeX))
  have hCont : Continuous (rayleighTorusReflect (G := UnitAddCircle) mask) := by
    apply continuous_pi
    intro i
    cases hi : mask i
    · simpa [rayleighTorusReflect, hi] using
        (continuous_apply i : Continuous (fun x : UnitAddTorus d => x i))
    · simpa [rayleighTorusReflect, hi] using
        (continuous_apply i : Continuous (fun x : UnitAddTorus d => x i)).neg
  exact congrFun (Measure.eq_of_ae_eq hAE (f.continuous.comp hCont)
    (continuous_const.mul f.continuous))

/-- Hermitian Fourier coefficients of a continuous field give real values
everywhere, including on both plates. -/
theorem rayleigh_mFourier_continuous_reality {d : Type*} [Fintype d]
    (f : C(UnitAddTorus d, ℂ))
    (h : ∀ j : d → ℤ, mFourierCoeff f (-j) = conj (mFourierCoeff f j)) :
    ∀ x, (f x).im = 0 := by
  let fL : TL² d := f.toLp 2 (Tμ d) ℂ
  have hFL (j : d → ℤ) : mFourierBasis.repr fL j = mFourierCoeff f j :=
    (mFourierBasis_repr fL j).trans (mFourierCoeff_toLp f j)
  have hp := (rayleigh_mFourierBasis_reality_iff fL).mp (fun j => by simp only [hFL, h])
  have hcoe := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (Tμ d) f
  have hAE : (fun x => (f x).im) =ᵐ[Tμ d] (fun _ => 0) := by
    filter_upwards [hp, hcoe] with x hpx hx
    change fL x = f x at hx
    exact (congrArg Complex.im hx).symm.trans hpx
  exact congrFun (Measure.eq_of_ae_eq hAE (Complex.continuous_im.comp f.continuous) continuous_const)

/-- Reflection, conjugation and sign changes propagate under the active
two-amplitude evolution when the real multipliers and active indices have
the corresponding symmetry. The linear map acts on both amplitudes, so
odd reflection takes the map `-id` and reality takes complex conjugation. -/
theorem rayleigh_benard_modal_symmetry_transport {ι : Type*}
    (R : ι → ι) (S : ℂ →L[ℝ] ℂ) (active : ι → Prop)
    (a b c d : ι → ℝ) (A B : ι → ℝ → ℂ)
    (hActive : ∀ j, active j ↔ active (R j))
    (hRate : ∀ j, a (R j) = a j ∧ b (R j) = b j ∧ c (R j) = c j ∧ d (R j) = d j)
    (hInit : ∀ j, A (R j) 0 = S (A j 0) ∧ B (R j) 0 = S (B j 0))
    (hODE : ∀ j, active j → ∀ t,
      HasDerivAt (A j) (a j • A j t + b j • B j t) t ∧
      HasDerivAt (B j) (c j • A j t + d j • B j t) t)
    (hZero : ∀ j, ¬active j → ∀ t ≥ 0, A j t = 0 ∧ B j t = 0) :
    ∀ j t, 0 ≤ t → A (R j) t = S (A j t) ∧ B (R j) t = S (B j t) := by
  intro j t ht
  by_cases hj : active j
  · have hR := (hActive j).mp hj
    let L₁ : ℂ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ
    let L₂ : ℂ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℂ ℂ
    let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
      (a j • L₁ + b j • L₂).prod (c j • L₁ + d j • L₂)
    have hL (z : ℂ × ℂ) : L z =
        (a j • z.1 + b j • z.2, c j • z.1 + d j • z.2) := by
      simp [L, L₁, L₂]
    let F := fun z => (A (R j) z, B (R j) z)
    let G := fun z => (S (A j z), S (B j z))
    have hF (z : ℝ) : HasDerivAt F (L (F z)) z := by
      obtain ⟨ha, hb, hc, hd⟩ := hRate j
      rw [hL]
      simpa only [F, ha, hb, hc, hd] using
        (hODE (R j) hR z).1.prodMk (hODE (R j) hR z).2
    have hG (z : ℝ) : HasDerivAt G (L (G z)) z := by
      rw [hL]
      simpa only [G, Function.comp_apply, map_add, map_smul] using
        (HasFDerivAt.comp_hasDerivAt z S.hasFDerivAt (hODE j hj z).1).prodMk
          (HasFDerivAt.comp_hasDerivAt z S.hasFDerivAt (hODE j hj z).2)
    have hFG : F = G :=
      ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (t₀ := 0)
        (fun _ => L.lipschitzWith.lipschitzOnWith)
        (fun z => ⟨hF z, Set.mem_univ _⟩) (fun z => ⟨hG z, Set.mem_univ _⟩)
        (Prod.ext (hInit j).1 (hInit j).2)
    exact ⟨congrArg Prod.fst (congrFun hFG t), congrArg Prod.snd (congrFun hFG t)⟩
  · have hR : ¬active (R j) := fun hs => hj ((hActive j).mpr hs)
    obtain ⟨ha, hb⟩ := hZero j hj t ht
    obtain ⟨hRa, hRb⟩ := hZero (R j) hR t ht
    simp [ha, hb, hRa, hRb]

end Coelestis.ContinuumMechanics
