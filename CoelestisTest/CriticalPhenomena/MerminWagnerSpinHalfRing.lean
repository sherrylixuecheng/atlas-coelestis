import Coelestis.CriticalPhenomena.MerminWagnerSpinHalfRing
import CertifiedGaps.Transfer.PiTensor

/-! CP-11 · Tests for the spin-half Heisenberg ring.

* Known answer: on the two-site ring the mode `k = 1` has squared bond weight
  2(1 − cos π) = 4.
* Non-vacuity: for every ring size n + 1, field b and inverse temperature β the
  structure `MWRingSpinHalf (n + 1) β b ι` is inhabited by the genuine spin-½
  Heisenberg ring: tensor-product spin matrices on `ZMod (n + 1) → Fin 2`,
  conjugated into an eigenbasis of the Hamiltonian, with normalized Gibbs weights.
  Hence the family hypothesis `S` of `mw_ring_spin_half_fixed_field` and
  `mw_ring_spin_half_zero_field` is satisfiable, and `mw_ring_spin_half_finite`
  applies to every genuine ring. The remaining hypothesis `hM` (existence of the
  fixed-field thermodynamic limit) is an input of the module and is not witnessed
  here.
-/

set_option autoImplicit false
open Matrix CertifiedGaps
open scoped Matrix

namespace Coelestis.CriticalPhenomena

/-- Known answer: on the two-site ring the bond weight of the mode k = 1 is 4. -/
example (x : ZMod 2) :
    ‖mwRingCharacter (1 : ZMod 2) x - mwRingCharacter 1 (x + 1)‖ ^ 2 = 4 := by
  rw [mw_ring_shift_weight 1 x 1 (by simp)]
  have h : 2 * Real.pi * ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  rw [h, Real.cos_pi]
  norm_num

/-! ### Spin-½ matrices and their embedding on the ring -/

private noncomputable def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1/2; 1/2, 0]
private noncomputable def sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I/2; Complex.I/2, 0]
private noncomputable def sz : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 0; 0, -1/2]

private theorem sx_herm : sxᴴ = sx := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sx, conjTranspose_apply]

private theorem sy_herm : syᴴ = sy := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sy, conjTranspose_apply, Complex.conj_I]

private theorem sz_herm : szᴴ = sz := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [sz, conjTranspose_apply]

private theorem sy_sq : sy * sy = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sy, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem sz_sq : sz * sz = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem sxy : sx * sy - sy * sx = Complex.I • sz := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sx, sy, sz] <;> ring

private theorem sxz : sx * sz - sz * sx = (-Complex.I) • sy := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [sx, sy, sz] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring

section Ring

variable {L : ℕ} [NeZero L]

/-- The operator `A` on site `j` of the ring, the identity elsewhere. -/
private noncomputable def ringSite (j : ZMod L) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ZMod L → Fin 2) (ZMod L → Fin 2) ℂ :=
  piTensor fun i => if i = j then A else 1

private theorem ringSite_apply (j : ZMod L) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (σ τ : ZMod L → Fin 2) :
    ringSite j A σ τ =
      A (σ j) (τ j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (τ i) := by
  rw [ringSite, piTensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ite_eq_left_of_eq_true _ _ (eq_self j)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hi))]

private theorem ringSite_sub (j : ZMod L) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ringSite j (A - B) = ringSite j A - ringSite j B := by
  ext σ τ
  simp only [ringSite_apply, Matrix.sub_apply, sub_mul]

private theorem ringSite_smul (j : ZMod L) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ringSite j (c • A) = c • ringSite j A := by
  ext σ τ
  simp only [ringSite_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

private theorem ringSite_one (j : ZMod L) :
    ringSite j (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [ringSite]
  simp only [ite_self]
  exact piTensor_one

private theorem ringSite_mul_same (j : ZMod L) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ringSite j A * ringSite j B = ringSite j (A * B) := by
  rw [ringSite, ringSite, ringSite, piTensor_mul]
  congr 1
  funext i
  split_ifs <;> simp

private theorem ringSite_comm {i j : ZMod L} (hij : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ringSite i A * ringSite j B = ringSite j B * ringSite i A := by
  rw [ringSite, ringSite, piTensor_mul, piTensor_mul]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk
    simp [hij]
  · by_cases hk' : k = j
    · subst hk'
      simp [hk]
    · simp [hk, hk']

private theorem ringSite_comm_self (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : ZMod L) :
    ringSite i A * ringSite j A = ringSite j A * ringSite i A := by
  by_cases hij : i = j
  · rw [hij]
  · exact ringSite_comm hij A A

private theorem ringSite_conjTranspose (j : ZMod L) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (ringSite j A)ᴴ = ringSite j Aᴴ := by
  ext σ τ
  simp only [ringSite, piTensor_apply, conjTranspose_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · rw [← conjTranspose_apply, conjTranspose_one]

private theorem ringSite_lie (i j : ZMod L) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ⁅ringSite i A, ringSite j B⁆ =
      if i = j then ringSite j (A * B - B * A) else 0 := by
  rw [Ring.lie_def]
  split_ifs with hij
  · rw [hij, ringSite_mul_same, ringSite_mul_same, ringSite_sub]
  · rw [ringSite_comm hij, sub_self]

/-- Tensor-product spin-½ operators on the ring. -/
private noncomputable def ringX (j : ZMod L) := ringSite j sx
private noncomputable def ringY (j : ZMod L) := ringSite j sy
private noncomputable def ringZ (j : ZMod L) := ringSite j sz

private theorem ring_sites : MWSpinSites (ringX (L := L)) ringY ringZ where
  herm i := by rw [ringX, ringSite_conjTranspose, sx_herm]
  xx i j := by
    rw [ringX, ringX, ringSite_lie]
    split_ifs
    · rw [sub_self, ← sub_self (ringSite j (0 : Matrix (Fin 2) (Fin 2) ℂ)), ← ringSite_sub,
        sub_self]
    · rfl
  xy i := by rw [ringX, ringY, ringZ, ringSite_lie,
    ite_eq_left_of_eq_true _ _ (eq_self i), sxy, ringSite_smul]
  xz i := by rw [ringX, ringY, ringZ, ringSite_lie,
    ite_eq_left_of_eq_true _ _ (eq_self i), sxz, ringSite_smul]
  xy_off i j hij := by rw [ringX, ringY, ringSite_lie,
    ite_eq_right_of_eq_false _ _ (eq_false hij)]
  xz_off i j hij := by rw [ringX, ringZ, ringSite_lie,
    ite_eq_right_of_eq_false _ _ (eq_false hij)]

private theorem ring_hamiltonian_herm (b : ℝ) :
    (mwRingSpinHamiltonian (ringX (L := L)) ringY ringZ b).IsHermitian := by
  have hbond (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : Aᴴ = A) (v : ZMod L) :
      (ringSite v A * ringSite (v + 1) A)ᴴ = ringSite v A * ringSite (v + 1) A := by
    rw [conjTranspose_mul, ringSite_conjTranspose, ringSite_conjTranspose, hA,
      ringSite_comm_self]
  show (mwRingSpinHamiltonian ringX ringY ringZ b)ᴴ = mwRingSpinHamiltonian ringX ringY ringZ b
  rw [mwRingSpinHamiltonian, conjTranspose_add, conjTranspose_sum, conjTranspose_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [conjTranspose_neg, conjTranspose_add, conjTranspose_add]
    simp only [ringX, ringY, ringZ, hbond sx sx_herm, hbond sy sy_herm, hbond sz sz_herm]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [conjTranspose_smul, conjTranspose_neg, ringZ, ringSite_conjTranspose, sz_herm,
      Complex.star_def, Complex.conj_ofReal]

end Ring

/-- The genuine spin-½ Heisenberg ring of n + 1 sites in an eigenbasis of its
Hamiltonian, with normalized Gibbs weights: non-vacuity of `MWRingSpinHalf`. -/
private theorem ring_spin_half_exists (n : ℕ) (β b : ℝ) :
    Nonempty (MWRingSpinHalf (n + 1) β b (ZMod (n + 1) → Fin 2)) := by
  let H := mwRingSpinHamiltonian (ringX (L := n + 1)) ringY ringZ b
  have hH : H.IsHermitian := ring_hamiltonian_herm b
  let c := (Unitary.conjStarAlgAut ℂ (Matrix (ZMod (n + 1) → Fin 2) (ZMod (n + 1) → Fin 2) ℂ)
    hH.eigenvectorUnitary).symm
  have hc (A : Matrix (ZMod (n + 1) → Fin 2) (ZMod (n + 1) → Fin 2) ℂ) (hA : Aᴴ = A) :
      (c A)ᴴ = c A := by
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, hA]
  have hcLie (A B : Matrix (ZMod (n + 1) → Fin 2) (ZMod (n + 1) → Fin 2) ℂ) :
      ⁅c A, c B⁆ = c ⁅A, B⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have hsq (A : Matrix (ZMod (n + 1) → Fin 2) (ZMod (n + 1) → Fin 2) ℂ)
      (hA : A * A = (1/4 : ℝ) • (1 : Matrix _ _ ℂ)) :
      c A * c A = (1/4 : ℝ) • (1 : Matrix _ _ ℂ) := by
    rw [← map_mul, hA, ← Complex.coe_smul, map_smul, map_one, Complex.coe_smul]
  have hSq (s : Matrix (Fin 2) (Fin 2) ℂ)
      (hs : s * s = ((1/4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (j : ZMod (n + 1)) :
      ringSite j s * ringSite j s = (1/4 : ℝ) • (1 : Matrix _ _ ℂ) := by
    rw [ringSite_mul_same, hs, ringSite_smul, ringSite_one, Complex.coe_smul]
  let s := ring_sites (L := n + 1)
  let E := hH.eigenvalues
  let Zs := ∑ j, Real.exp (-β * E j)
  have hZs : 0 < Zs := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hEnergy : mwRingSpinHamiltonian (fun j => c (ringX j)) (fun j => c (ringY j))
      (fun j => c (ringZ j)) b = diagonal (fun i => (E i : ℂ)) := by
    have h1 : mwRingSpinHamiltonian (fun j => c (ringX j)) (fun j => c (ringY j))
        (fun j => c (ringZ j)) b = c H := by
      simp only [H, mwRingSpinHamiltonian, map_add, map_sum, map_neg, map_mul, map_smul]
    rw [h1]
    exact (congrArg c hH.spectral_theorem).trans (StarAlgEquiv.symm_apply_apply _ _)
  refine ⟨⟨fun j => c (ringX j), fun j => c (ringY j), fun j => c (ringZ j), ?_,
    fun i => hc _ (by rw [ringY, ringSite_conjTranspose, sy_herm]),
    fun i => hc _ (by rw [ringZ, ringSite_conjTranspose, sz_herm]),
    fun i => hsq _ (hSq sy sy_sq i), fun i => hsq _ (hSq sz sz_sq i),
    E, fun i => Real.exp (-β * E i) / Zs, fun i => div_pos (Real.exp_pos _) hZs,
    by rw [← Finset.sum_div, div_self hZs.ne'], fun i j => ?_, hEnergy⟩⟩
  · exact
      { herm := fun i => hc _ (s.herm i)
        xx := fun i j => by rw [hcLie, s.xx, map_zero]
        xy := fun i => by rw [hcLie, s.xy, map_smul]
        xz := fun i => by rw [hcLie, s.xz, map_smul]
        xy_off := fun i j hij => by rw [hcLie, s.xy_off i j hij, map_zero]
        xz_off := fun i j hij => by rw [hcLie, s.xz_off i j hij, map_zero] }
  · rw [div_div_div_cancel_right₀ hZs.ne', ← Real.exp_sub, Real.log_exp]
    ring

/-- Non-vacuity of the family hypothesis of the headline: genuine spin-½ rings
exist at every size, field and inverse temperature. -/
example (β : ℝ) :
    Nonempty (∀ n (b : ℝ), MWRingSpinHalf (n + 1) β b (ZMod (n + 1) → Fin 2)) :=
  ⟨fun n b => (ring_spin_half_exists n β b).some⟩

/-- The finite-volume bound applies to every genuine ring (here with the largest cut-off). -/
example (n : ℕ) (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) :
    let q := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    (mwRingMagnetization (ring_spin_half_exists n β b).some)^2 *
        merminWagnerLineResolvent n q b ≤ β * Real.pi / 2 :=
  mw_ring_spin_half_finite _ hβ hb n (Nat.lt_succ_self n)

/-- The fixed-field and zero-field theorems apply to the genuine ring family as
soon as its thermodynamic limits are supplied. -/
example (β : ℝ) (hβ : 0 < β) (M : ℝ → ℝ)
    (hM : ∀ b > 0, Filter.Tendsto
      (fun n => mwRingMagnetization (ring_spin_half_exists n β b).some)
      Filter.atTop (nhds (M b))) :
    Filter.Tendsto M (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  mw_ring_spin_half_zero_field β hβ (fun n => ZMod (n + 1) → Fin 2)
    (fun n b => (ring_spin_half_exists n β b).some) M hM

end Coelestis.CriticalPhenomena
