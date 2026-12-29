import Coelestis.CriticalPhenomena.MerminWagnerSpinSum
import Coelestis.CriticalPhenomena.MerminWagnerOperatorModes

/-!
# CP-11 · Signed-field finite Gibbs infrared budget

On finite quantum spin sites, `σ` gives the source profile. A constant sign
gives the uniform response and alternating signs give the staggered response.
The Gibbs relation holds in a supplied energy basis. Under Fourier
orthogonality, a common local transverse second-moment bound and supplied
positive bounds on the energy double commutators, the signed order parameter
obeys a finite infrared inequality. Taking volume and zero-field limits and
constructing the energy basis and geometric double-commutator bounds are
separate steps.

Mermin and Wagner, Phys. Rev. Lett. 17, 1133 (1966), p. 1134, equations (3)
and (7)–(8), DOI 10.1103/PhysRevLett.17.1133.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix ComplexConjugate

namespace Coelestis.CriticalPhenomena

variable {V ι K : Type*} [Fintype V] [Fintype ι] [Fintype K]
variable {X Y Z : V → Matrix ι ι ℂ}

theorem mw_signed_order_commutator [DecidableEq ι] (s : MWSpinSites X Y Z)
    (σ : V → ℝ) (u : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    ⁅mwSpinMode u X, mwSpinMode (fun i => conj (u i)) (fun i => (σ i : ℂ) • Y i)⁆ =
      Complex.I • ∑ i, (σ i : ℂ) • Z i := by
  have scale_right (A B : Matrix ι ι ℂ) (a : ℂ) : ⁅A, a • B⁆ = a • ⁅A, B⁆ := by
    change A * (a • B) - (a • B) * A = a • (A * B - B * A)
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]
  let signedSites : MWSpinSites X (fun i => (σ i : ℂ) • Y i) (fun i => (σ i : ℂ) • Z i) :=
    { herm := s.herm
      xx := s.xx
      xy := fun i => by rw [scale_right, s.xy, smul_smul, smul_smul, mul_comm]
      xz := fun i => by rw [scale_right, s.xz, smul_smul, smul_smul, mul_comm]
      xy_off := fun i j hij => by rw [scale_right, s.xy_off i j hij, smul_zero]
      xz_off := fun i j hij => by rw [scale_right, s.xz_off i j hij, smul_zero] }
  exact mw_order_commutator signedSites u hu

theorem mw_signed_gibbs_budget [DecidableEq V] [DecidableEq ι]
    (s : MWSpinSites X Y Z) (p E : ι → ℝ) (β : ℝ)
    (hβ : 0 < β) (hp : ∀ i, 0 < p i)
    (hgibbs : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (c B : ℝ) (hc : 0 ≤ c)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (c : ℂ) else 0)
    (hherm : ∀ i, (Y i)ᴴ = Y i)
    (hlocal : ∀ i, (mwAverage p (Y i * Y i)).re ≤ B)
    (d : K → ℝ) (hd : ∀ k, 0 < d k)
    (henergy : ∀ k, (mwAverage p ⁅mwSpinMode (u k) X,
      ⁅diagonal (fun i => (E i : ℂ)), (mwSpinMode (u k) X)ᴴ⁆⁆).re ≤ d k) :
    (mwAverage p (∑ i, (σ i : ℂ) • Z i)).re ^ 2 * (∑ k, (d k)⁻¹) ≤
      β * c * Fintype.card V * B := by
  let W (i : V) := (σ i : ℂ) • Y i
  let A (k : K) := mwSpinMode (fun i => conj (u k i)) W
  let C (k : K) := mwSpinMode (u k) X
  let M := ∑ i, (σ i : ℂ) • Z i
  let m := (mwAverage p M).re
  let intensity (k : K) := (mwAverage p ((A k)ᴴ * A k + A k * (A k)ᴴ)).re
  have hW (i : V) : (W i)ᴴ = W i := by
    simp only [W, Matrix.conjTranspose_smul, hherm, Complex.star_def, Complex.conj_ofReal]
  have square_W (i : V) : W i * W i = Y i * Y i := by
    have hσc : (σ i : ℂ) * (σ i : ℂ) = 1 := by exact_mod_cast (pow_two (σ i)).symm.trans (hσ i)
    simp only [W, smul_mul_assoc, mul_smul_comm, smul_smul, hσc, one_smul]
  have adjoint_mode (k : K) : A k = (mwSpinMode (u k) W)ᴴ := by
    simp only [A, mwSpinMode, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hW,
      Complex.star_def]
  have avg_I : mwAverage p (Complex.I • M) = Complex.I * mwAverage p M := by
    unfold mwAverage
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm (k : K) : |m| ≤ ‖mwAverage p ⁅C k, A k⁆‖ := by
    change |(mwAverage p M).re| ≤
      ‖mwAverage p ⁅mwSpinMode (u k) X, mwSpinMode (fun i => conj (u k i)) W⁆‖
    rw [mw_signed_order_commutator s σ (u k) (hu k)]
    change |(mwAverage p M).re| ≤ ‖mwAverage p (Complex.I • M)‖
    rw [avg_I, norm_mul, Complex.norm_I, one_mul]
    exact Complex.abs_re_le_norm _
  have mode_bound (k : K) : m ^ 2 * (d k)⁻¹ ≤ β / 2 * intensity k :=
    mw_gibbs_mode p E β hp hβ hgibbs (A k) (C k) m (d k) (hd k) (hcomm k) (henergy k)
  have budget : ∑ k, intensity k = 2 * c * ∑ i, (mwAverage p (Y i * Y i)).re := by
    calc
      _ = ∑ k, (mwAverage p ((mwSpinMode (u k) W)ᴴ * mwSpinMode (u k) W +
          mwSpinMode (u k) W * (mwSpinMode (u k) W)ᴴ)).re := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [intensity, adjoint_mode, Matrix.conjTranspose_conjTranspose]
        rw [add_comm]
      _ = 2 * c * ∑ i, (mwAverage p (W i * W i)).re :=
        mw_intensity_budget p u c horth W hW
      _ = _ := by simp only [square_W]
  have total_local : ∑ i, (mwAverage p (Y i * Y i)).re ≤ (Fintype.card V : ℝ) * B := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset V)) => hlocal i))
  change m ^ 2 * (∑ k, (d k)⁻¹) ≤ _
  calc
    _ = ∑ k, m ^ 2 * (d k)⁻¹ := Finset.mul_sum _ _ _
    _ ≤ ∑ k, β / 2 * intensity k := Finset.sum_le_sum fun k _ => mode_bound k
    _ = β / 2 * (2 * c * ∑ i, (mwAverage p (Y i * Y i)).re) := by
      rw [← Finset.mul_sum, budget]
    _ ≤ β / 2 * (2 * c * ((Fintype.card V : ℝ) * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left total_local (by positivity))
        (half_pos hβ).le
    _ = _ := by ring

end Coelestis.CriticalPhenomena
