import Coelestis.Response.EnergyDerivatives

/-!
# BS-08 · k·p perturbation theory: effective-mass tensor (proof)

Proofs of the statements in `CoelestisStatements/SolidElectronic/KdotP.lean`, under the same
names; definitions, setting and what is not covered are documented there.

Proof sketch:
1. Off the diagonal the free-electron term `(|k|²/2) 1` vanishes, so the second-order
   Rayleigh–Schrödinger shift of `V(k) = k·P + (|k|²/2) 1` equals that of `k·P`, which is RS-02's
   second-order field energy for the dipole matrices `μ_a = −P_a` in the field `F = k`
   (`dipoleCoupling (−P) k = k·P`).
2. RS-02.1 writes it as `−½ kᵀ α k` with `α` the sum-over-states matrix of `−P`; the inverse
   effective-mass tensor is `M = 1 − α`, which gives BS-08.2, the symmetry (RS-02.2) and the
   uniqueness of `M` (RS-02.3).
3. The link to the Rayleigh–Schrödinger coefficient equations is fqchem's `nondegenerateExpansion`
   (QM-06.1) for the Hermitian `V(k)`.
4. For the lowest band, `H(k) = H_field(k) + (|k|²/2) 1` with `H_field` RS-04's field Hamiltonian of
   `μ = −P`; a scalar shift moves the lowest eigenvalue by the same amount (variational bounds of
   RS-04), so RS-04.2 gives the exact Taylor expansion, and the second difference follows.

Catalogue id BS-08 (propositions BS-08.1–BS-08.7).
-/

namespace Coelestis.SolidElectronic

open Matrix Filter Asymptotics FQChem.StatePrep.PerturbationTheory Coelestis.Response
open scoped Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The k·p perturbation `V(k) = Σ_a k_a P_a + (|k|²/2) 1` (units `ħ = m = 1`). -/
noncomputable def kpCoupling (P : κ → Matrix ι ι ℂ) (k : κ → ℝ) : Matrix ι ι ℂ :=
  ∑ a, (k a : ℂ) • P a + (((k ⬝ᵥ k) / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)

/-- The k·p Hamiltonian in the band basis at `k = 0`:
`H(k) = diagonal E + Σ_a k_a P_a + (|k|²/2) 1`. -/
noncomputable def kpHamiltonian (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (k : κ → ℝ) :
    Matrix ι ι ℂ :=
  Matrix.diagonal (fun m => (e m : ℂ)) + kpCoupling P k

/-- The band energy of band `n` through second order in Rayleigh–Schrödinger perturbation theory
(QM-06): `E_n + Re V(k)_nn + E⁽²⁾`, with fqchem's `quadraticShift`
`E⁽²⁾ = Σ_{m≠n} |V(k)_mn|² / (E_n − E_m)`. -/
noncomputable def kpSecondOrderEnergy (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι) (k : κ → ℝ) :
    ℝ :=
  e n + (kpCoupling P k n n).re + quadraticShift e (kpCoupling P k) n

/-- The intraband momentum of band `n`, `p_a = Re P^a_nn`. -/
def bandMomentum (P : κ → Matrix ι ι ℂ) (n : ι) : κ → ℝ :=
  fun a => (P a n n).re

/-- The k·p inverse effective-mass tensor of band `n` (units `ħ = m = 1`),
`(1/m*)_ab = δ_ab + 2 Σ_{m≠n} Re(P^a_nm P^b_mn) / (E_n − E_m)`. -/
noncomputable def inverseEffectiveMass [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ)
    (n : ι) : Matrix κ κ ℝ :=
  Matrix.of fun a b => (1 : Matrix κ κ ℝ) a b +
    2 * ∑ m ∈ Finset.univ.erase n, (P a n m * P b m n).re / (e n - e m)

/-- The exact lowest eigenvalue of `H(k)`: lean_dft's `QM.Finite.groundEnergy`. -/
noncomputable def lowestBandEnergy (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (k : κ → ℝ) : ℝ :=
  QM.Finite.groundEnergy (kpHamiltonian e P k)

/-! ### Auxiliary lemmas -/

section aux

omit [Fintype ι]

private lemma kpCoupling_apply (P : κ → Matrix ι ι ℂ) (k : κ → ℝ) (m n : ι) :
    kpCoupling P k m n = ∑ a, (k a : ℂ) * P a m n +
      if m = n then (((k ⬝ᵥ k) / 2 : ℝ) : ℂ) else 0 := by
  simp [kpCoupling, Matrix.sum_apply, Matrix.one_apply]

omit [DecidableEq ι] in
private lemma dipoleCoupling_neg (P : κ → Matrix ι ι ℂ) (k : κ → ℝ) :
    dipoleCoupling (fun a => -P a) k = ∑ a, (k a : ℂ) • P a := by
  simp [dipoleCoupling, smul_neg, Finset.sum_neg_distrib]

omit [DecidableEq ι] [Fintype κ] in
private lemma neg_isHermitian (P : κ → Matrix ι ι ℂ) (hHerm : ∀ a, (P a).IsHermitian) :
    ∀ a, (-P a).IsHermitian := fun a => (hHerm a).neg

private lemma scalar_isHermitian (c : ℝ) : ((c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

end aux

private lemma quadraticShift_kpCoupling (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (k : κ → ℝ) :
    quadraticShift e (kpCoupling P k) n = secondOrderFieldEnergy e (fun a => -P a) n k := by
  unfold secondOrderFieldEnergy quadraticShift
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [kpCoupling_apply, ite_eq_right (Finset.ne_of_mem_erase hm), add_zero, dipoleCoupling_neg]
  simp [Matrix.sum_apply]

omit [Fintype ι] in
private lemma kpCoupling_diag_re (P : κ → Matrix ι ι ℂ) (n : ι) (k : κ → ℝ) :
    (kpCoupling P k n n).re = bandMomentum P n ⬝ᵥ k + (k ⬝ᵥ k) / 2 := by
  rw [kpCoupling_apply, ite_eq_left rfl, Complex.add_re, Complex.re_sum, Complex.ofReal_re]
  congr 1
  simp only [bandMomentum, dotProduct, Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit [Fintype κ] in
private lemma inverseEffectiveMass_eq_one_sub [DecidableEq κ] (e : ι → ℝ)
    (P : κ → Matrix ι ι ℂ) (n : ι) :
    inverseEffectiveMass e P n = 1 - sosPolarizability e (fun a => -P a) n := by
  ext a b
  simp only [inverseEffectiveMass, sosPolarizability, Matrix.of_apply, Matrix.sub_apply,
    Matrix.neg_apply, neg_mul_neg]
  rw [sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← neg_sub (e m) (e n), div_neg]

private lemma quad_one_sub (α : Matrix κ κ ℝ) [DecidableEq κ] (k : κ → ℝ) :
    k ⬝ᵥ (1 - α) *ᵥ k = k ⬝ᵥ k - k ⬝ᵥ α *ᵥ k := by
  rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub]

/-- A real scalar shift moves the lowest eigenvalue of a Hermitian matrix by the same amount. -/
private lemma groundEnergy_add_scalar [Nonempty ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (c : ℝ) :
    QM.Finite.groundEnergy (H + (c : ℂ) • (1 : Matrix ι ι ℂ)) = QM.Finite.groundEnergy H + c := by
  have hH' : (H + (c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := hH.add (scalar_isHermitian c)
  have hq : ∀ v : ι → ℂ, (star v ⬝ᵥ (H + (c : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v).re =
      (star v ⬝ᵥ H *ᵥ v).re + c * ∑ i, Complex.normSq (v i) := by
    intro v
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    congr 2
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  refine le_antisymm ?_ ?_
  · have h := le_groundEnergy_of_forall H hH (QM.Finite.groundEnergy (H + (c : ℂ) • 1) - c)
      fun v => by
        have := groundEnergy_mul_le _ hH' v
        rw [hq] at this
        linarith
    linarith
  · refine le_groundEnergy_of_forall _ hH' _ fun v => ?_
    have := groundEnergy_mul_le H hH v
    rw [hq]
    linarith

private lemma lowestBandEnergy_eq [Nonempty ι] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ)
    (hHerm : ∀ a, (P a).IsHermitian) (k : κ → ℝ) :
    lowestBandEnergy e P k = fieldGroundEnergy e (fun a => -P a) k + (k ⬝ᵥ k) / 2 := by
  have hk : kpHamiltonian e P k =
      fieldHamiltonian e (fun a => -P a) k + (((k ⬝ᵥ k) / 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [kpHamiltonian, fieldHamiltonian, dipoleCoupling_neg, kpCoupling, add_assoc]
  rw [lowestBandEnergy, hk, groundEnergy_add_scalar _
    (fieldHamiltonian_isHermitian e _ (neg_isHermitian P hHerm) k)]
  rfl

private lemma remainder_comp' {r : (κ → ℝ) → ℝ} (hr : r =O[𝓝 0] fun F => ‖F‖ ^ 3)
    (X : κ → ℝ) : (fun h : ℝ => r (h • X)) =o[𝓝 0] fun h => h ^ 2 := by
  have ht : Tendsto (fun h : ℝ => h • X) (𝓝 0) (𝓝 0) := by
    rw [show (0 : κ → ℝ) = (0 : ℝ) • X from (zero_smul ℝ X).symm]
    exact tendsto_id.smul_const X
  have h1 := hr.comp_tendsto ht
  have h2 : (fun h : ℝ => ‖h • X‖ ^ 3) =O[𝓝 0] fun h => h ^ 3 := by
    refine IsBigO.of_bound (‖X‖ ^ 3) (Eventually.of_forall fun h => ?_)
    simp [norm_smul, mul_pow, mul_comm]
  exact (h1.trans h2).trans_isLittleO (isLittleO_pow_pow (by norm_num))

/-! ### BS-08 -/

/-- **BS-08.1 · Second-order k·p band energy as a sum over states.** For any matrices `P_a`,
`E_n⁽²⁾(k) = E_n + Σ_a k_a Re P^a_nn + |k|²/2 + Σ_{m≠n} |Σ_a k_a P^a_mn|² / (E_n − E_m)`. -/
theorem kpSecondOrderEnergy_eq_sum (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι) (k : κ → ℝ) :
    kpSecondOrderEnergy e P n k = e n + bandMomentum P n ⬝ᵥ k + (k ⬝ᵥ k) / 2 +
      ∑ m ∈ Finset.univ.erase n,
        Complex.normSq (∑ a, (k a : ℂ) * P a m n) / (e n - e m) := by
  rw [kpSecondOrderEnergy, kpCoupling_diag_re, quadraticShift]
  have : ∀ m ∈ Finset.univ.erase n, Complex.normSq (kpCoupling P k m n) / (e n - e m) =
      Complex.normSq (∑ a, (k a : ℂ) * P a m n) / (e n - e m) := fun m hm => by
    rw [kpCoupling_apply, ite_eq_right (Finset.ne_of_mem_erase hm), add_zero]
  rw [Finset.sum_congr rfl this]
  ring

/-- **BS-08.2 · Effective-mass form of the second-order band energy.** For Hermitian `P_a`,
`E_n⁽²⁾(k) = E_n + p·k + ½ Σ_ab k_a (1/m*)_ab k_b` with `p_a = Re P^a_nn` and the k·p inverse
effective-mass tensor `(1/m*)_ab = δ_ab + 2 Σ_{m≠n} Re(P^a_nm P^b_mn) / (E_n − E_m)`. -/
theorem kpSecondOrderEnergy_eq [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) (k : κ → ℝ) :
    kpSecondOrderEnergy e P n k =
      e n + bandMomentum P n ⬝ᵥ k + (1 / 2) * (k ⬝ᵥ inverseEffectiveMass e P n *ᵥ k) := by
  rw [kpSecondOrderEnergy, kpCoupling_diag_re, quadraticShift_kpCoupling,
    secondOrderFieldEnergy_eq e _ n (neg_isHermitian P hHerm), inverseEffectiveMass_eq_one_sub,
    quad_one_sub]
  ring

omit [Fintype κ] in
/-- **BS-08.3 · Symmetry of the inverse effective-mass tensor.** For Hermitian `P_a`,
`(1/m*)_ab = (1/m*)_ba`. -/
theorem inverseEffectiveMass_isSymm [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) : (inverseEffectiveMass e P n).IsSymm := by
  rw [inverseEffectiveMass_eq_one_sub]
  exact isSymm_one.sub (sosPolarizability_isSymm e _ n (neg_isHermitian P hHerm))

/-- **BS-08.4 · The effective-mass tensor is determined by the second-order band energy.** For
Hermitian `P_a`, a real symmetric matrix `M` satisfies
`E_n⁽²⁾(k) = E_n + p·k + ½ kᵀ M k` for every `k` iff `M` is the k·p inverse effective-mass
tensor. -/
theorem isInverseEffectiveMass_iff [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) (M : Matrix κ κ ℝ) :
    (M.IsSymm ∧ ∀ k : κ → ℝ,
        kpSecondOrderEnergy e P n k = e n + bandMomentum P n ⬝ᵥ k + (1 / 2) * (k ⬝ᵥ M *ᵥ k)) ↔
      M = inverseEffectiveMass e P n := by
  have hP := neg_isHermitian P hHerm
  have key : (M.IsSymm ∧ ∀ k : κ → ℝ,
        kpSecondOrderEnergy e P n k = e n + bandMomentum P n ⬝ᵥ k + (1 / 2) * (k ⬝ᵥ M *ᵥ k)) ↔
      IsStaticPolarizability e (fun a => -P a) n (1 - M) := by
    have hE : ∀ k : κ → ℝ, kpSecondOrderEnergy e P n k = e n + bandMomentum P n ⬝ᵥ k +
        (k ⬝ᵥ k) / 2 + secondOrderFieldEnergy e (fun a => -P a) n k := fun k => by
      rw [kpSecondOrderEnergy, kpCoupling_diag_re, quadraticShift_kpCoupling]
      ring
    have hS : M.IsSymm ↔ (1 - M).IsSymm := by
      constructor
      · exact fun h => isSymm_one.sub h
      · intro h
        have := isSymm_one.sub h
        rwa [sub_sub_cancel] at this
    constructor
    · rintro ⟨hM, hk⟩
      refine ⟨hS.mp hM, fun k => ?_⟩
      have := hk k
      rw [hE, quad_one_sub] at *
      linarith
    · rintro ⟨hM, hk⟩
      refine ⟨hS.mpr hM, fun k => ?_⟩
      have := hk k
      rw [hE, quad_one_sub] at *
      linarith
  rw [key, isStaticPolarizability_iff e _ n hP, inverseEffectiveMass_eq_one_sub]
  constructor
  · intro h
    rw [← h, sub_sub_cancel]
  · intro h
    rw [h, sub_sub_cancel]

/-- **BS-08.5 · Link to the Rayleigh–Schrödinger coefficient equations (QM-06).** For a
non-degenerate band `n` (`E_m ≠ E_n` for `m ≠ n`) and Hermitian `P_a`, fqchem's second-order
coefficient equations for `H(k) = diagonal E + V(k)` have a solution, and for every solution
`E_n + E₁ + E₂ = E_n + p·k + ½ kᵀ (1/m*) k`. -/
theorem coefficientEquations_kp [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) (hNondeg : Nondegenerate e n) (k : κ → ℝ) :
    (∃ c₁ c₂ E₁ E₂, CoefficientEquations e (kpCoupling P k) n c₁ c₂ E₁ E₂) ∧
    ∀ c₁ c₂ E₁ E₂, CoefficientEquations e (kpCoupling P k) n c₁ c₂ E₁ E₂ →
      (e n : ℂ) + E₁ + E₂ =
        ((e n + bandMomentum P n ⬝ᵥ k + (1 / 2) * (k ⬝ᵥ inverseEffectiveMass e P n *ᵥ k) : ℝ) :
          ℂ) := by
  have hV : (kpCoupling P k).IsHermitian := by
    refine IsHermitian.add ?_ (scalar_isHermitian _)
    unfold IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_smul, (hHerm a).eq, Complex.star_def, Complex.conj_ofReal]
  have hexp := nondegenerateExpansion e (kpCoupling P k) n hNondeg hV
  refine ⟨?_, fun c₁ c₂ E₁ E₂ h => ?_⟩
  · obtain ⟨b, hb⟩ := hexp.1
    exact ⟨_, b, _, _, hb⟩
  · obtain ⟨h1, -, h2⟩ := hexp.2 c₁ c₂ E₁ E₂ h
    rw [← kpSecondOrderEnergy_eq e P n hHerm, kpSecondOrderEnergy, h1, h2]
    have hr : kpCoupling P k n n = (((kpCoupling P k n n).re : ℝ) : ℂ) :=
      (hV.coe_re_apply_self n).symm
    push_cast
    rw [← hr]

/-- **BS-08.6 · Exact lowest band near `k = 0`.** If band `n` is the strict lowest band at
`k = 0` and the `P_a` are Hermitian, the exact lowest eigenvalue of `H(k)` satisfies
`E(k) = E_n + p·k + ½ kᵀ (1/m*) k + O(‖k‖³)` as `k → 0`. -/
theorem lowestBandEnergy_isBigO [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ) (n : ι)
    (hHerm : ∀ a, (P a).IsHermitian) (hGround : IsSimpleGround e n) :
    (fun k => lowestBandEnergy e P k - (e n + bandMomentum P n ⬝ᵥ k +
        (1 / 2) * (k ⬝ᵥ inverseEffectiveMass e P n *ᵥ k))) =O[𝓝 0] fun k => ‖k‖ ^ 3 := by
  have : Nonempty ι := ⟨n⟩
  have hO := fieldGroundEnergy_isBigO e _ n (neg_isHermitian P hHerm) hGround
  refine hO.congr_left fun k => ?_
  rw [lowestBandEnergy_eq e P hHerm, inverseEffectiveMass_eq_one_sub, quad_one_sub]
  simp only [permanentDipole, bandMomentum, dotProduct, Matrix.neg_apply, Complex.neg_re,
    neg_mul, Finset.sum_neg_distrib]
  ring

/-- **BS-08.7 · Effective mass as the second derivative of the exact lowest band along each
direction.** Under the hypotheses of BS-08.6, for every direction `k`,
`[E(hk) − 2E(0) + E(−hk)] / h² → kᵀ (1/m*) k` as `h → 0`, `h ≠ 0`. -/
theorem tendsto_secondDifference_lowestBand [DecidableEq κ] (e : ι → ℝ) (P : κ → Matrix ι ι ℂ)
    (n : ι) (hHerm : ∀ a, (P a).IsHermitian) (hGround : IsSimpleGround e n) (k : κ → ℝ) :
    Tendsto (fun h : ℝ =>
        (lowestBandEnergy e P (h • k) - 2 * lowestBandEnergy e P 0 +
          lowestBandEnergy e P ((-h) • k)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (k ⬝ᵥ inverseEffectiveMass e P n *ᵥ k)) := by
  have : Nonempty ι := ⟨n⟩
  set M := inverseEffectiveMass e P n
  set p := bandMomentum P n
  set r : (κ → ℝ) → ℝ := fun k => lowestBandEnergy e P k - (e n + p ⬝ᵥ k +
    (1 / 2) * (k ⬝ᵥ M *ᵥ k)) with hr
  have hO : r =O[𝓝 0] fun k => ‖k‖ ^ 3 := lowestBandEnergy_isBigO e P n hHerm hGround
  have h0 : lowestBandEnergy e P 0 = e n := by
    rw [lowestBandEnergy_eq e P hHerm, fieldGroundEnergy_zero e _ n hGround]
    simp
  have t1 := (remainder_comp' hO k).tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have t2 := (remainder_comp' hO (-k)).tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have hlim := (tendsto_const_nhds (x := k ⬝ᵥ M *ᵥ k) (f := 𝓝[≠] (0:ℝ))).add (t1.add t2)
  rw [add_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  have hE : ∀ X, lowestBandEnergy e P X = r X + (e n + p ⬝ᵥ X + (1 / 2) * (X ⬝ᵥ M *ᵥ X)) :=
    fun X => by simp [hr]
  have hneg : (-h) • k = h • (-k) := by rw [neg_smul, smul_neg]
  rw [h0, hE (h • k), hE ((-h) • k), hneg]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_neg, dotProduct_smul, smul_dotProduct,
    dotProduct_neg, neg_dotProduct, smul_eq_mul]
  have : h ^ 2 ≠ 0 := pow_ne_zero 2 hh'
  field_simp
  ring

/-- Two bands with energies `0` and `Δ` at `k = 0`. -/
def twoBandEnergies (Δ : ℝ) : Fin 2 → ℝ := ![0, Δ]

/-- One direction; interband momentum `⟨0|p̂|1⟩ = p`, no intraband momentum. -/
def twoBandMomentum (p : ℂ) : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ => !![0, p; (starRingEnd ℂ) p, 0]

theorem twoBand_ground {Δ : ℝ} (hΔ : 0 < Δ) :
    Coelestis.Response.IsSimpleGround (twoBandEnergies Δ) 0 := by
  intro n hn
  fin_cases n
  · exact absurd rfl hn
  · simpa [twoBandEnergies] using hΔ

theorem twoBand_hermitian (p : ℂ) (a : Fin 1) : (twoBandMomentum p a).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoBandMomentum, conjTranspose_apply]

/-- Inverse effective mass of band 0 (the lower band when `Δ > 0`), `1/m* = 1 − 2|p|²/Δ`. -/
theorem twoBand_lower (Δ : ℝ) (p : ℂ) (a b : Fin 1) :
    inverseEffectiveMass (twoBandEnergies Δ) (twoBandMomentum p) 0 a b =
      1 - 2 * Complex.normSq p / Δ := by
  have huniv : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have hab : a = b := Subsingleton.elim a b
  subst hab
  simp only [inverseEffectiveMass, of_apply, huniv, Finset.sum_singleton, twoBandMomentum,
    twoBandEnergies, Matrix.one_apply_eq]
  simp [Complex.mul_conj]
  ring

/-- Inverse effective mass of band 1 (the upper band when `Δ > 0`), `1/m* = 1 + 2|p|²/Δ`. -/
theorem twoBand_upper (Δ : ℝ) (p : ℂ) (a b : Fin 1) :
    inverseEffectiveMass (twoBandEnergies Δ) (twoBandMomentum p) 1 a b =
      1 + 2 * Complex.normSq p / Δ := by
  have huniv : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hab : a = b := Subsingleton.elim a b
  subst hab
  simp only [inverseEffectiveMass, of_apply, huniv, Finset.sum_singleton, twoBandMomentum,
    twoBandEnergies, Matrix.one_apply_eq]
  simp [Complex.mul_conj, mul_comm]
  ring

/-- at `k = 0` the k·p Hamiltonian is `diagonal E`. -/
@[simp]
theorem kpHamiltonian_zero (e : ι → ℝ)
    (P : κ → Matrix ι ι ℂ) :
    kpHamiltonian e P 0 = Matrix.diagonal (fun m => (e m : ℂ)) := by
  simp [kpHamiltonian, kpCoupling]

/-- at `k = 0` the second-order energy is the band energy `E_n`. -/
@[simp]
theorem kpSecondOrderEnergy_zero (e : ι → ℝ)
    (P : κ → Matrix ι ι ℂ) (n : ι) :
    kpSecondOrderEnergy e P n 0 = e n := by
  rw [kpSecondOrderEnergy_eq_sum]
  simp

end Coelestis.SolidElectronic
