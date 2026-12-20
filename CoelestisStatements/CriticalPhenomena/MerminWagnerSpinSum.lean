import CoelestisStatements.CriticalPhenomena.MerminWagnerSpinBonds
import CoelestisStatements.CriticalPhenomena.MerminWagnerGibbs

/-!
# CP-11 · Spin sum rule and the exchange Hamiltonian

Sum over a complete unnormalised Fourier system before estimating the
positive transverse intensity. For an arbitrary finite bond list the
double commutator splits into a longitudinal field and weighted exchanges.
The geometry and bounds on the local spin products remain model inputs.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix ComplexConjugate
namespace Coelestis.CriticalPhenomena

variable {V ι K : Type*} [Fintype V] [Fintype ι] [Fintype K]

theorem mw_mode_product_sum [DecidableEq V] (u v : K → V → ℂ) (c : ℂ)
    (h : ∀ i j, ∑ k, u k i * v k j = if i = j then c else 0)
    (Y : V → Matrix ι ι ℂ) :
    ∑ k, mwSpinMode (u k) Y * mwSpinMode (v k) Y = c • ∑ i, Y i * Y i := by
  have expand (k : K) :
      mwSpinMode (u k) Y * mwSpinMode (v k) Y =
        ∑ i, ∑ j, (u k i * v k j) • (Y i * Y j) := by
    rw [mwSpinMode, mwSpinMode, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  calc
    _ = ∑ i, ∑ j, ∑ k, (u k i * v k j) • (Y i * Y j) := by
      simp only [expand]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, c • (Y i * Y i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Finset.sum_smul, h, ite_smul, zero_smul]
      simp
    _ = _ := by rw [Finset.smul_sum]

theorem mw_spin_parseval [DecidableEq V] (u : K → V → ℂ) (c : ℝ)
    (h : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (c : ℂ) else 0)
    (Y : V → Matrix ι ι ℂ) (hy : ∀ i, (Y i)ᴴ = Y i) :
    ∑ k, ((mwSpinMode (u k) Y)ᴴ * mwSpinMode (u k) Y +
      mwSpinMode (u k) Y * (mwSpinMode (u k) Y)ᴴ) =
      (2 * (c : ℂ)) • ∑ i, Y i * Y i := by
  let paired (k : K) (i : V) := conj (u k i)
  have adj (k : K) : (mwSpinMode (u k) Y)ᴴ = mwSpinMode (paired k) Y := by
    unfold mwSpinMode
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.conjTranspose_smul, hy, paired, Complex.star_def]
  have reverse (i j : V) : ∑ k, u k i * paired k j = if i = j then (c : ℂ) else 0 :=
    calc
      _ = ∑ k, paired k j * u k i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by simpa only [eq_comm] using h j i
  let square := ∑ i, Y i * Y i
  calc
    _ = (∑ k, mwSpinMode (paired k) Y * mwSpinMode (u k) Y) +
        ∑ k, mwSpinMode (u k) Y * mwSpinMode (paired k) Y := by
      simp_rw [adj, Finset.sum_add_distrib]
    _ = (c : ℂ) • square + (c : ℂ) • square := congrArg₂ (· + ·)
      (mw_mode_product_sum paired u c h Y) (mw_mode_product_sum u paired c reverse Y)
    _ = _ := by rw [← add_smul, ← two_mul]

private theorem mw_average_re_sum {α : Type*} [Fintype α] (p : ι → ℝ)
    (B : α → Matrix ι ι ℂ) :
    (∑ i, (mwAverage p (B i)).re) = (mwAverage p (∑ i, B i)).re := by
  have interchange : ∑ i, mwAverage p (B i) = mwAverage p (∑ i, B i) := by
    simp only [mwAverage, Matrix.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  calc
    _ = (∑ i, mwAverage p (B i)).re := by rw [Complex.re_sum]
    _ = _ := congrArg Complex.re interchange

theorem mw_intensity_budget [DecidableEq V] (p : ι → ℝ) (u : K → V → ℂ) (c : ℝ)
    (h : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (c : ℂ) else 0)
    (Y : V → Matrix ι ι ℂ) (hy : ∀ i, (Y i)ᴴ = Y i) :
    (∑ k, (mwAverage p ((mwSpinMode (u k) Y)ᴴ * mwSpinMode (u k) Y +
      mwSpinMode (u k) Y * (mwSpinMode (u k) Y)ᴴ)).re) =
      2 * c * ∑ i, (mwAverage p (Y i * Y i)).re := by
  have homogeneity (a : ℝ) (B : Matrix ι ι ℂ) :
      (mwAverage p ((a : ℂ) • B)).re = a * (mwAverage p B).re := by
    have complex : mwAverage p ((a : ℂ) • B) = (a : ℂ) * mwAverage p B := by
      simp only [mwAverage, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_left_comm _ _ _).symm
    rw [complex, Complex.re_ofReal_mul]
  let antif (k : K) : Matrix ι ι ℂ :=
    (mwSpinMode (u k) Y)ᴴ * mwSpinMode (u k) Y +
      mwSpinMode (u k) Y * (mwSpinMode (u k) Y)ᴴ
  change (∑ k, (mwAverage p (antif k)).re) = _
  have summed : (∑ k, antif k) = (((2 * c : ℝ) : ℂ) • ∑ i, Y i * Y i) := by
    push_cast
    exact mw_spin_parseval u c h Y hy
  rw [mw_average_re_sum p antif, summed, homogeneity, mw_average_re_sum p (fun i => Y i * Y i)]

theorem mw_exchange_sum {E : Type*} [Fintype E] (src dst : E → V)
    (J : E → ℝ) (b : ℝ) {X Y Z : V → Matrix ι ι ℂ}
    (s : MWSpinSites X Y Z) (u : V → ℂ) :
    let H := (∑ e, (J e : ℂ) • -(X (src e) * X (dst e) + Y (src e) * Y (dst e) +
      Z (src e) * Z (dst e))) + ∑ i, (b:ℂ) • (-Z i)
    ⁅mwSpinMode u X, ⁅H, (mwSpinMode u X)ᴴ⁆⁆ =
      (∑ e, (J e : ℂ) • (((‖u (src e) - u (dst e)‖ ^ 2 : ℝ) : ℂ) •
        (Y (src e) * Y (dst e) + Z (src e) * Z (dst e)))) +
      ∑ i, (b:ℂ) • (((‖u i‖ ^ 2 : ℝ) : ℂ) • Z i) := by
  dsimp only
  let A := mwSpinMode u X
  let B := Aᴴ
  let double : Matrix ι ι ℂ →+ Matrix ι ι ℂ :=
    AddMonoidHom.mk' (fun M => ⁅A, ⁅M, B⁆⁆) fun U V => by
      simp only [Ring.lie_def, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      abel
  have weighted (c : ℂ) (M : Matrix ι ι ℂ) :
      double (c • M) = c • ⁅A, ⁅M, B⁆⁆ := by
    change ⁅A, ⁅c • M, B⁆⁆ = c • ⁅A, ⁅M, B⁆⁆
    simp only [Ring.lie_def, ← smul_sub, smul_mul_assoc, mul_smul_comm]
  let bond (e : E) := -(X (src e) * X (dst e) + Y (src e) * Y (dst e) + Z (src e) * Z (dst e))
  let field (i : V) := -Z i
  have bond_term (e : E) :
      double ((J e : ℂ) • bond e) =
        (J e : ℂ) • (((‖u (src e) - u (dst e)‖ ^ 2 : ℝ) : ℂ) •
          (Y (src e) * Y (dst e) + Z (src e) * Z (dst e))) :=
    (weighted (J e) (bond e)).trans (congrArg ((J e : ℂ) • ·) (mw_bond_double s u (src e) (dst e)))
  have field_term (i : V) :
      double ((b : ℂ) • field i) = (b : ℂ) • (((‖u i‖ ^ 2 : ℝ) : ℂ) • Z i) :=
    (weighted b (field i)).trans (congrArg ((b : ℂ) • ·) (mw_field_double s u i))
  change double ((∑ e, (J e : ℂ) • bond e) + ∑ i, (b : ℂ) • field i) = _
  rw [map_add, map_sum, map_sum]
  simp only [bond_term, field_term]

end Coelestis.CriticalPhenomena
