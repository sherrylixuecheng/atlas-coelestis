import Coelestis.Elasticity.IsotropicAcousticModes
import ContinuumMechanics.Elastostatics.NavierLame

/-!
# EA-24 · Planar bulk displacements in the actual Navier equations

In an infinite homogeneous isotropic solid, take Cartesian fields that depend
on space through the single coordinate `n⋅x` for a unit vector `n`.
Differentiation of the native stress residual gives the acoustic tensor.
The longitudinal and transverse profiles then obey separate scalar and
vector wave equations. A traveling wave of fixed nonzero polarization and
non-affine scalar shape has one of the two corresponding speeds. The result
is for planar bulk fields and imposes no boundary.
-/

namespace Coelestis.Elasticity

open Matrix

/-- The native zero-body-force dynamic Navier equation. The spatial residual is
the negative divergence of the actual infinitesimal Hooke stress. -/
noncomputable def SolvesBulkNavier (lam mu rho : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ t x i, rho * deriv (fun s => deriv (fun v => u v x i) s) t =
    -ContinuumMechanics.NavierLame.res lam mu (fun j y => u t y j) i x

/-- Turn a planar profile into an actual Cartesian displacement field. -/
def planarBulkField (n : Fin 3 → ℝ) (V : ℝ → ℝ → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  V t (n ⬝ᵥ x) i

/-- Scalar longitudinal projection of the profile along the unit normal. -/
def bulkLongitudinalProfile (n : Fin 3 → ℝ) (V : ℝ → ℝ → Fin 3 → ℝ)
    (t s : ℝ) : ℝ :=
  n ⬝ᵥ V t s

/-- Vector transverse projection of the profile. -/
def bulkTransverseProfile (n : Fin 3 → ℝ) (V : ℝ → ℝ → Fin 3 → ℝ)
    (t s : ℝ) (i : Fin 3) : ℝ :=
  V t s i - bulkLongitudinalProfile n V t s * n i

open ContinuumMechanics.Korn

private lemma bulk_dot_eval (n x : Fin 3 → ℝ) :
    (∑ j, n j • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)) x = n ⬝ᵥ x := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, dotProduct]

private lemma bulk_pd (n : Fin 3 → ℝ) (f : ℝ → ℝ)
    (x : Fin 3 → ℝ) (d : ℝ) (hf : HasDerivAt f d (n ⬝ᵥ x)) (j : Fin 3) :
    pd (fun y => f (n ⬝ᵥ y)) j x = n j * d := by
  let N : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ k, n k • ContinuousLinearMap.proj k
  have hN (y : Fin 3 → ℝ) : N y = n ⬝ᵥ y := bulk_dot_eval n y
  have hf' : HasDerivAt f d (N x) := by rwa [hN]
  have hComp := hf'.hasFDerivAt.comp x N.hasFDerivAt
  have heq : (fun y => f (n ⬝ᵥ y)) = f ∘ N := funext fun y => congrArg f (hN y).symm
  rw [pd, heq, hComp.fderiv]
  have hBasis : N (Pi.single j 1) = n j := by
    rw [hN, dotProduct, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  simp [hBasis, mul_comm]

private lemma bulk_dot_deriv (n : Fin 3 → ℝ) (f : ℝ → Fin 3 → ℝ)
    (v : Fin 3 → ℝ) (s : ℝ) (h : ∀ i, HasDerivAt (fun y => f y i) (v i) s) :
    HasDerivAt (fun y => n ⬝ᵥ f y) (n ⬝ᵥ v) s := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (h j).const_mul (n j)

private lemma bulk_dot_second (n : Fin 3 → ℝ) (f : ℝ → Fin 3 → ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (fun y => f y i)) (s : ℝ) :
    deriv (deriv (fun y => n ⬝ᵥ f y)) s =
      n ⬝ᵥ (fun i => deriv (deriv (fun y => f y i)) s) := by
  have heq : deriv (fun y => n ⬝ᵥ f y) =
      fun y => n ⬝ᵥ (fun j => deriv (fun v => f v j) y) := by
    funext y
    exact (bulk_dot_deriv n f _ y (fun j => ((hf j).differentiable (by norm_num) y).hasDerivAt)).deriv
  rw [heq]
  exact (bulk_dot_deriv n (fun y j => deriv (fun v => f v j) y) _ s
    (fun j => ((hf j).differentiable_deriv_two s).hasDerivAt)).deriv

private lemma bulk_transverse_second (n : Fin 3 → ℝ) (f : ℝ → Fin 3 → ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (fun y => f y i)) (s : ℝ) (i : Fin 3) :
    deriv (deriv (fun y => f y i - (n ⬝ᵥ f y) * n i)) s =
      deriv (deriv (fun y => f y i)) s -
        (n ⬝ᵥ (fun j => deriv (deriv (fun y => f y j)) s)) * n i := by
  have hDot (y : ℝ) := bulk_dot_deriv n f _ y
    (fun j => ((hf j).differentiable (by norm_num) y).hasDerivAt)
  have heq : deriv (fun y => f y i - (n ⬝ᵥ f y) * n i) =
      fun y => deriv (fun v => f v i) y - (n ⬝ᵥ (fun j => deriv (fun v => f v j) y)) * n i := by
    funext y
    exact (((hf i).differentiable (by norm_num) y).hasDerivAt.sub
      ((hDot y).mul_const (n i))).deriv
  rw [heq]
  have hd := bulk_dot_deriv n (fun y j => deriv (fun v => f v j) y) _ s
    (fun j => ((hf j).differentiable_deriv_two s).hasDerivAt)
  exact (((hf i).differentiable_deriv_two s).hasDerivAt.sub (hd.mul_const (n i))).deriv

/-- The actual stress divergence of a planar field is the acoustic tensor applied
to the second profile derivative. -/
theorem isotropic_planar_stress_divergence (lam mu : ℝ) (n : Fin 3 → ℝ)
    (hn : n ⬝ᵥ n = 1) (V : ℝ → Fin 3 → ℝ)
    (hV : ∀ i, ContDiff ℝ 2 (fun s => V s i)) (x : Fin 3 → ℝ) (i : Fin 3) :
    -ContinuumMechanics.NavierLame.res lam mu (fun j y => V (n ⬝ᵥ y) j) i x =
      isotropicAcousticAction lam mu n
        (fun j => deriv (deriv (fun s => V s j)) (n ⬝ᵥ x)) i := by
  let u : Fin 3 → (Fin 3 → ℝ) → ℝ := fun j y => V (n ⬝ᵥ y) j
  let v : ℝ → Fin 3 → ℝ := fun s j => deriv (fun y => V y j) s
  let a : Fin 3 → ℝ := fun j => deriv (deriv (fun s => V s j)) (n ⬝ᵥ x)
  have hdu (j k : Fin 3) (y : Fin 3 → ℝ) : pd (u j) k y = n k * v (n ⬝ᵥ y) j :=
    bulk_pd n (fun y => V y j) y _ (((hV j).differentiable (by norm_num) _).hasDerivAt) k
  have hv (j : Fin 3) : HasDerivAt (fun s => v s j) (a j) (n ⬝ᵥ x) :=
    ((hV j).differentiable_deriv_two _).hasDerivAt
  have hDiv : pd (div u) i x = n i * (n ⬝ᵥ a) := by
    have heq : div u = fun y => n ⬝ᵥ v (n ⬝ᵥ y) := by
      funext y
      simp only [div, dotProduct, hdu]
    rw [heq]
    exact bulk_pd n (fun s => n ⬝ᵥ v s) x _ (bulk_dot_deriv n v a _ hv) i
  have hStrain (j : Fin 3) :
      pd (strain u i j) j x = n j * ((n j * a i + n i * a j) / 2) := by
    have heq : strain u i j = fun y => (n j * v (n ⬝ᵥ y) i + n i * v (n ⬝ᵥ y) j) / 2 := by
      funext y
      simp only [strain, hdu]
    rw [heq]
    have hf := (((hv i).const_mul (n j)).add ((hv j).const_mul (n i))).div_const 2
    exact bulk_pd n (fun s => (n j * v s i + n i * v s j) / 2) x _ hf j
  change -ContinuumMechanics.NavierLame.res lam mu u i x = isotropicAcousticAction lam mu n a i
  simp only [ContinuumMechanics.NavierLame.res, neg_neg, hDiv, hStrain, isotropicAcousticAction]
  simp only [dotProduct, Fin.sum_univ_three] at hn ⊢
  linear_combination mu * a i * hn

private lemma bulk_eq_acoustic (lam mu rho : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (V : ℝ → ℝ → Fin 3 → ℝ) (hSpace : ∀ t i, ContDiff ℝ 2 (fun s => V t s i)) :
    SolvesBulkNavier lam mu rho (planarBulkField n V) ↔
      ∀ t s i, rho * deriv (deriv (fun v => V v s i)) t =
        isotropicAcousticAction lam mu n (fun j => deriv (deriv (fun y => V t y j)) s) i := by
  have hNative (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :=
    isotropic_planar_stress_divergence lam mu n hn (V t) (hSpace t) x i
  constructor
  · intro h t s i
    have heq := h t (s • n) i
    change rho * deriv (deriv (fun v => V v (n ⬝ᵥ (s • n)) i)) t =
      -ContinuumMechanics.NavierLame.res lam mu (fun j y => V t (n ⬝ᵥ y) j) i (s • n) at heq
    have hCoordinate : n ⬝ᵥ (s • n) = s := by rw [dotProduct_smul, hn, smul_eq_mul, mul_one]
    rw [hNative, hCoordinate] at heq
    exact heq
  · intro h t x i
    change rho * deriv (deriv (fun v => V v (n ⬝ᵥ x) i)) t =
      -ContinuumMechanics.NavierLame.res lam mu (fun j y => V t (n ⬝ᵥ y) j) i x
    exact (h t (n ⬝ᵥ x) i).trans (hNative t x i).symm

private lemma bulk_longitudinal_action (lam mu : ℝ) (n a : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    n ⬝ᵥ isotropicAcousticAction lam mu n a = (lam + 2 * mu) * (n ⬝ᵥ a) := by
  change n ⬝ᵥ (mu • a + ((lam + mu) * (n ⬝ᵥ a)) • n) = _
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hn]
  simp only [smul_eq_mul, mul_one]
  ring

/-- The actual three-component Navier equation is equivalent to the separate
longitudinal and transverse wave equations for these planar profiles. -/
theorem isotropic_planar_bulk_wave_iff
    (lam mu rho : ℝ) (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (V : ℝ → ℝ → Fin 3 → ℝ)
    (hTime : ∀ s i, ContDiff ℝ 2 (fun t => V t s i))
    (hSpace : ∀ t i, ContDiff ℝ 2 (fun s => V t s i)) :
    SolvesBulkNavier lam mu rho (planarBulkField n V) ↔
      (∀ t s, rho * deriv (deriv (fun v => bulkLongitudinalProfile n V v s)) t =
        (lam + 2 * mu) * deriv (deriv (bulkLongitudinalProfile n V t)) s) ∧
      (∀ t s i, rho * deriv (deriv (fun v => bulkTransverseProfile n V v s i)) t =
        mu * deriv (deriv (fun z => bulkTransverseProfile n V t z i)) s) := by
  rw [bulk_eq_acoustic lam mu rho n hn V hSpace]
  have hLT (t s : ℝ) :
      deriv (deriv (fun v => bulkLongitudinalProfile n V v s)) t =
        n ⬝ᵥ (fun j => deriv (deriv (fun v => V v s j)) t) :=
    bulk_dot_second n (fun v j => V v s j) (hTime s) t
  have hLS (t s : ℝ) :
      deriv (deriv (bulkLongitudinalProfile n V t)) s =
        n ⬝ᵥ (fun j => deriv (deriv (fun v => V t v j)) s) :=
    bulk_dot_second n (V t) (hSpace t) s
  have hTT (t s : ℝ) (i : Fin 3) :
      deriv (deriv (fun v => bulkTransverseProfile n V v s i)) t =
        deriv (deriv (fun v => V v s i)) t - (n ⬝ᵥ (fun j => deriv (deriv (fun v => V v s j)) t)) * n i :=
    bulk_transverse_second n (fun v j => V v s j) (hTime s) t i
  have hTS (t s : ℝ) (i : Fin 3) :
      deriv (deriv (fun v => bulkTransverseProfile n V t v i)) s =
        deriv (deriv (fun v => V t v i)) s - (n ⬝ᵥ (fun j => deriv (deriv (fun v => V t v j)) s)) * n i :=
    bulk_transverse_second n (V t) (hSpace t) s i
  constructor
  · intro h
    have hLong (t s : ℝ) :
        rho * (n ⬝ᵥ (fun j => deriv (deriv (fun v => V v s j)) t)) =
          (lam + 2 * mu) * (n ⬝ᵥ (fun j => deriv (deriv (fun v => V t v j)) s)) := by
      have heq : rho • (fun j => deriv (deriv (fun v => V v s j)) t) =
          isotropicAcousticAction lam mu n (fun j => deriv (deriv (fun v => V t v j)) s) :=
        funext (h t s)
      have hproj := congrArg (fun w => n ⬝ᵥ w) heq
      simpa only [dotProduct_smul, smul_eq_mul, bulk_longitudinal_action lam mu n _ hn] using hproj
    refine ⟨fun t s => ?_, fun t s i => ?_⟩
    · rw [hLT, hLS]
      exact hLong t s
    · rw [hTT, hTS]
      have hi := h t s i
      rw [isotropicAcousticAction] at hi
      linear_combination hi - n i * hLong t s
  · rintro ⟨hLong, hTrans⟩ t s i
    have hl := hLong t s
    have ht := hTrans t s i
    rw [hLT, hLS] at hl
    rw [hTT, hTS] at ht
    rw [isotropicAcousticAction]
    linear_combination ht + n i * hl

private lemma bulk_shape_deriv (F : ℝ → ℝ) (hF : Differentiable ℝ F)
    (p a b s : ℝ) :
    deriv (fun y => p * F (a + b * y)) s = (p * b) * deriv F (a + b * s) := by
  have hAffine := ((hasDerivAt_id' s).const_mul b).const_add a
  have h := ((hF (a + b * s)).hasDerivAt.comp s hAffine).const_mul p
  exact h.deriv.trans (by ring)

private lemma bulk_shape_second (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (p a b s : ℝ) :
    deriv (deriv (fun y => p * F (a + b * y))) s = (p * b ^ 2) * deriv (deriv F) (a + b * s) := by
  have heq : deriv (fun y => p * F (a + b * y)) =
      fun s => (p * b) * deriv F (a + b * s) := funext (bulk_shape_deriv F (hF.differentiable (by norm_num)) p a b)
  rw [heq, bulk_shape_deriv (deriv F) hF.differentiable_deriv_two]
  ring

/-- A nonzero fixed polarization and a non-affine scalar shape give a traveling
solution exactly when the polarization satisfies the native acoustic eigenproblem. -/
theorem isotropic_planar_traveling_shape_iff
    (lam mu rho c : ℝ) (n p : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (hShape : ∃ s, deriv (deriv F) s ≠ 0) :
    SolvesBulkNavier lam mu rho
      (planarBulkField n (fun t s i => p i * F (s - c * t))) ↔
        isotropicAcousticAction lam mu n p = (rho * c ^ 2) • p := by
  let V : ℝ → ℝ → Fin 3 → ℝ := fun t s i => p i * F (s - c * t)
  have hSpace (t : ℝ) (i : Fin 3) : ContDiff ℝ 2 (fun s => V t s i) := by
    dsimp only [V]
    fun_prop
  change SolvesBulkNavier lam mu rho (planarBulkField n V) ↔ _
  rw [bulk_eq_acoustic lam mu rho n hn V hSpace]
  have hTimeSecond (t s : ℝ) (i : Fin 3) :
      deriv (deriv (fun v => V v s i)) t =
        (p i * c ^ 2) * deriv (deriv F) (s - c * t) := by
    simpa only [V, neg_mul, ← sub_eq_add_neg, neg_sq] using
      bulk_shape_second F hF (p i) s (-c) t
  have hSpaceSecond (t s : ℝ) (i : Fin 3) :
      deriv (deriv (fun y => V t y i)) s =
        p i * deriv (deriv F) (s - c * t) := by
    have heq (y : ℝ) : -(c * t) + 1 * y = y - c * t := by ring
    simpa only [V, heq, one_pow, mul_one] using bulk_shape_second F hF (p i) (-(c * t)) 1 s
  have hEquiv (t s : ℝ) (i : Fin 3) :
      (rho * deriv (deriv (fun v => V v s i)) t =
        isotropicAcousticAction lam mu n (fun j => deriv (deriv (fun y => V t y j)) s) i) ↔
        deriv (deriv F) (s - c * t) * ((rho * c ^ 2) * p i) =
          deriv (deriv F) (s - c * t) * isotropicAcousticAction lam mu n p i := by
    rw [hTimeSecond]
    have heq : (fun j => deriv (deriv (fun y => V t y j)) s) =
        deriv (deriv F) (s - c * t) • p := by
      funext j
      rw [hSpaceSecond]
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [heq]
    simp only [isotropicAcousticAction, Pi.smul_apply, smul_eq_mul, dotProduct_smul]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hShape
    funext i
    have hi := (hEquiv 0 s i).mp (h 0 s i)
    rw [mul_zero, sub_zero] at hi
    exact (mul_left_cancel₀ hs hi).symm
  · intro h t s i
    apply (hEquiv t s i).mpr
    simpa only [h, Pi.smul_apply, smul_eq_mul]

/-- A nonzero traveling displacement with prescribed propagation normal and
nonnegative speed therefore travels at the longitudinal or transverse speed. -/
theorem isotropic_planar_traveling_shape_speed
    (lam mu rho c : ℝ) (hrho : 0 < rho) (hmu : 0 < mu)
    (hL : 0 < lam + 2 * mu) (hc : 0 ≤ c)
    (n p : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (hp : p ≠ 0)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (hShape : ∃ s, deriv (deriv F) s ≠ 0)
    (hPDE : SolvesBulkNavier lam mu rho
      (planarBulkField n (fun t s i => p i * F (s - c * t)))) :
    c = Real.sqrt ((lam + 2 * mu) / rho) ∨ c = Real.sqrt (mu / rho) := by
  exact isotropic_acoustic_speed lam mu hrho hc hn hp
    ((isotropic_planar_traveling_shape_iff lam mu rho c n p hn F hF hShape).mp hPDE)

end Coelestis.Elasticity
