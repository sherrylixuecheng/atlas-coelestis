import Coelestis.Correlation.MollerPlessetRSSolution
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Instances.Matrix

/-!
# CR-04 · Existence of a Hartree–Fock minimum among rotated determinants (proof)

**Theory.** The spin-orbital Hartree–Fock problem in a finite orbital basis:
minimize the Hartree–Fock energy `E_HF(U(u)Φ_s)` of the determinant `U(u)|s⟩` over all unitary
orbital rotations `u ∈ U(M)`. Because `U(M)` is compact and `u ↦ E_HF(U(u)Φ_s)` is continuous, a
minimizer `u*` exists. In the rotated orbital basis (integrals `h' = u*ᴴ h u*` and
`V' = (u* ⊗ u*)ᴴ V (u* ⊗ u*)`) the minimizing determinant is the reference `|s⟩` itself, so the
hypotheses `hmin` (CR-04.14) and `hstat` (CR-04.13) of `Correlation.MollerPlessetHartreeFock`
hold there.

**Setting.** lean_dft's finite Fock space of `M` spin orbitals, Hamiltonian `ham h V`, Slater
states `slaterState u s = U(u)|s⟩`, one-body matrix `rdm1`, Hartree–Fock functional `hfEnergy`.

**What this module adds.**
* `isCompact_unitaryGroup`: `U(M)` is compact in the entrywise topology (closed, entries bounded
  by `1`, Mathlib `entry_norm_bound_of_unitary`).
* `continuousOn_hfEnergy_slaterState`: `u ↦ hfEnergy h V (rdm1 (slaterState u s))` is continuous on
  `U(M)` (on unitaries the one-body matrix is the explicit polynomial `orbProj` of lean_dft
  `rdm1_slaterState`).
* `exists_hartreeFock_minimum`: a minimizing unitary exists.
* `hfEnergy_slaterState_mul`: covariance, `E_HF[h, V](U(wu)Φ_s) = E_HF[h', V'](U(u)Φ_s)` for the
  rotated integrals (lean_dft `rdm1_modeRotOp`, `modeRotOp_mul`).
* `hartreeFock_min_rotated`: at a minimizer `w`, `hmin` and `hstat` hold literally for the rotated
  integrals and the unrotated reference `|s⟩`; stationarity also holds in the original basis.
* `brillouin_of_hartreeFock_minimum`: Brillouin's theorem at the minimizing determinant in the
  original basis (lean_dft `brillouin`).
* `modeRot_conj_ham`, `isHermitian_ham_rotate`: `U(w)ᴴ (ham h V) U(w) = ham h' V'` (lean_dft
  `modeRot_conj_cre`, `modeRot_conj_ann`), so the rotated Hamiltonian is Hermitian.
* `moller_plesset_of_hartreeFock_minimum`: CR-04.16 for the rotated integrals at a minimizer, with
  no Hartree–Fock hypothesis left.

**Assumptions.** None for existence. Brillouin's theorem and the Møller–Plesset corollary keep
`hHerm`; the corollary keeps `haufbau` for the chosen `ε`.

**Version.** Existence of a minimum over orbital rotations of one fixed occupation `s`, so over all
`|s|`-electron determinants built from orthonormal orbitals. This is a separate statement in the
rotated basis; CR-04.10–.16 are unchanged. `hstat` follows from minimality by first-order
variation, through CR-04.10, or through lean_dft's derivative form for general `u`.

**Proof sketch.** `U(M)` is closed and lies in the product of unit balls, so it is compact. On
unitaries, `rdm1 (U(u)|s⟩)` equals the polynomial `orbProj (rotOrb u s)`, so the energy is
continuous there; `IsCompact.exists_isMinOn` gives `w`. Covariance comes from
`γ(U(w)Ψ) = w̄ γ wᵀ`, the pairing `Σ A_xy B_xy = tr(Aᵀ B)`, and `mul_kronecker_mul`. These turn
minimality at `w` into `hmin` for `h'`, `V'` at `u = 1`.

**Not covered.** An aufbau gap `haufbau` at the minimizer, which is a genuine physical condition;
uniqueness of the minimizer; `ε` equal to the Fock diagonal; convergence of the MP series, which
fails in general.

Catalogue id: CR-04 (proposed propositions, see `catalog-draft.toml`). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix QM.ManyBody Coelestis.ManyBody Coelestis.QuantumFoundations
open scoped Kronecker

variable {M : ℕ}

/-! ### Compactness and continuity -/

/-- **`U(M)` is compact.** -/
theorem isCompact_unitaryGroup :
    IsCompact (unitaryGroup (Fin M) ℂ : Set (Matrix (Fin M) (Fin M) ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin M =>
      Set.univ.pi fun _ : Fin M => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset ?_ ?_
  · have hset : (unitaryGroup (Fin M) ℂ : Set (Matrix (Fin M) (Fin M) ℂ)) =
        {u | u * uᴴ = 1} := by
      ext u
      rw [SetLike.mem_coe, mem_unitaryGroup_iff, star_eq_conjTranspose]
      rfl
    rw [hset]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
      continuous_const
  · intro u hu
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    exact fun i j => entry_norm_bound_of_unitary hu i j

/-- The Hartree–Fock functional is continuous in the one-body matrix. -/
theorem continuous_hfEnergy (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    Continuous (hfEnergy h V) := by
  have he : ∀ i j, Continuous fun γ : Matrix (Fin M) (Fin M) ℂ => γ i j :=
    fun i j => continuous_id.matrix_elem i j
  unfold hfEnergy pairForm
  refine Complex.continuous_re.comp ?_
  refine Continuous.add ?_ (continuous_const.mul ?_)
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (he i j)
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        continuous_const.mul (((he i k).mul (he j l)).sub ((he i l).mul (he j k)))

/-- The explicit one-body matrix `γ_ab = Σ_k u_{b s_k} ū_{a s_k}` of `U(u)|s⟩`. -/
private noncomputable def slaterRdm (s : Finset (Fin M)) (u : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun a b => orbProj (rotOrb u s rfl) b a

private theorem continuous_slaterRdm (s : Finset (Fin M)) : Continuous (slaterRdm s) := by
  refine continuous_matrix fun a b => ?_
  simp only [slaterRdm, orbProj, rotOrb, of_apply, col_apply]
  exact continuous_finsetSum _ fun k _ =>
    (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _).star

private theorem rdm1_slaterState_eq_slaterRdm {u : Matrix (Fin M) (Fin M) ℂ}
    (hu : u ∈ unitaryGroup (Fin M) ℂ) (s : Finset (Fin M)) :
    rdm1 (slaterState u s) = slaterRdm s u := by
  ext a b
  exact rdm1_slaterState hu s a b

/-- **Continuity of the Hartree–Fock energy of a rotated determinant** on `U(M)`. -/
theorem continuousOn_hfEnergy_slaterState (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (s : Finset (Fin M)) :
    ContinuousOn (fun u => hfEnergy h V (rdm1 (slaterState u s)))
      (unitaryGroup (Fin M) ℂ : Set (Matrix (Fin M) (Fin M) ℂ)) :=
  ((continuous_hfEnergy h V).comp (continuous_slaterRdm s)).continuousOn.congr fun _ hu => by
    simp only [Function.comp_apply, rdm1_slaterState_eq_slaterRdm hu]

/-- **Existence of a Hartree–Fock minimum.** For every occupation `s` some unitary `w` minimizes
the Hartree–Fock energy of `U(u)|s⟩` over all unitaries `u`. -/
theorem exists_hartreeFock_minimum (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (s : Finset (Fin M)) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ, ∀ u ∈ unitaryGroup (Fin M) ℂ,
      hfEnergy h V (rdm1 (slaterState w s)) ≤ hfEnergy h V (rdm1 (slaterState u s)) := by
  obtain ⟨w, hw, hmin⟩ := isCompact_unitaryGroup.exists_isMinOn
    ⟨1, one_mem (unitaryGroup (Fin M) ℂ)⟩ (continuousOn_hfEnergy_slaterState h V s)
  exact ⟨w, hw, fun u hu => hmin hu⟩

/-! ### Covariance under orbital rotations -/

theorem sum_mul_apply_eq_trace {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    ∑ x, ∑ y, A x y * B x y = trace (Aᵀ * B) := by
  simp only [trace, diag, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

theorem sum_mul_apply_conj {m : Type*} [Fintype m] (A P X Q : Matrix m m ℂ) :
    ∑ x, ∑ y, A x y * (P * X * Q) x y = ∑ x, ∑ y, (Pᵀ * A * Qᵀ) x y * X x y := by
  rw [sum_mul_apply_eq_trace, sum_mul_apply_eq_trace, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose,
    show Aᵀ * (P * X * Q) = (Aᵀ * P * X) * Q by simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `pairForm` as a pairing with the Kronecker product. -/
theorem pairForm_eq_kronecker (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (A B : Matrix (Fin M) (Fin M) ℂ) :
    pairForm V A B = 2⁻¹ * (∑ x, ∑ y, V x y * (A ⊗ₖ B) x y -
      ∑ x, ∑ y, V.submatrix id Prod.swap x y * (A ⊗ₖ B) x y) := by
  have hx : ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) * (A i l * B j k) =
      ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (l, k) * (A i k * B j l) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  unfold pairForm
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hx]
  simp only [Fintype.sum_prod_type, kronecker_apply, submatrix_apply, id, Prod.swap_prod_mk]

theorem kronecker_map_star_transpose (w : Matrix (Fin M) (Fin M) ℂ) :
    (w.map star ⊗ₖ w.map star)ᵀ = (w ⊗ₖ w)ᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

theorem kronecker_transpose_transpose (w : Matrix (Fin M) (Fin M) ℂ) :
    (wᵀ ⊗ₖ wᵀ)ᵀ = w ⊗ₖ w := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

theorem submatrix_swap_mul_kronecker (A : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (w : Matrix (Fin M) (Fin M) ℂ) :
    A.submatrix id Prod.swap * (w ⊗ₖ w) = (A * (w ⊗ₖ w)).submatrix id Prod.swap := by
  ext x ⟨c, d⟩
  simp only [Matrix.mul_apply, submatrix_apply, id]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨a, b⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, kronecker_apply]
  ring

theorem mul_submatrix_id_swap (A B : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    A * B.submatrix id Prod.swap = (A * B).submatrix id Prod.swap := by
  ext x y
  simp only [Matrix.mul_apply, submatrix_apply, id]

/-- **Covariance of the Hartree–Fock functional.** Rotating the one-body matrix,
`γ ↦ w̄ γ wᵀ`, is the same as rotating the integrals, `h ↦ wᴴ h w`, `V ↦ (w⊗w)ᴴ V (w⊗w)`. -/
theorem hfEnergy_rotate (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (w γ : Matrix (Fin M) (Fin M) ℂ) :
    hfEnergy h V (w.map star * γ * wᵀ) =
      hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) γ := by
  have hstar : (w.map star)ᵀ = wᴴ := by ext; simp
  have hkr : (w.map star * γ * wᵀ) ⊗ₖ (w.map star * γ * wᵀ) =
      (w.map star ⊗ₖ w.map star) * (γ ⊗ₖ γ) * (wᵀ ⊗ₖ wᵀ) := by
    rw [mul_kronecker_mul, mul_kronecker_mul]
  unfold hfEnergy
  rw [pairForm_eq_kronecker, pairForm_eq_kronecker, hkr, sum_mul_apply_conj, sum_mul_apply_conj,
    sum_mul_apply_conj, hstar, transpose_transpose, kronecker_map_star_transpose,
    kronecker_transpose_transpose, Matrix.mul_assoc _ (V.submatrix id Prod.swap),
    submatrix_swap_mul_kronecker, mul_submatrix_id_swap, ← Matrix.mul_assoc]

/-- `U(wu)|s⟩ = U(w) U(u)|s⟩`. -/
theorem slaterState_mul {w : Matrix (Fin M) (Fin M) ℂ} (hw : w ∈ unitaryGroup (Fin M) ℂ)
    (u : Matrix (Fin M) (Fin M) ℂ) (s : Finset (Fin M)) :
    slaterState (w * u) s = modeRotOp w (slaterState u s) := by
  simp only [slaterState, modeRotOp_mul hw, _root_.mul_apply_eq_comp]

/-- **Covariance of the Hartree–Fock energy of a rotated determinant.** -/
theorem hfEnergy_slaterState_mul (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) {w : Matrix (Fin M) (Fin M) ℂ}
    (hw : w ∈ unitaryGroup (Fin M) ℂ) (u : Matrix (Fin M) (Fin M) ℂ) (s : Finset (Fin M)) :
    hfEnergy h V (rdm1 (slaterState (w * u) s)) =
      hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState u s)) := by
  rw [slaterState_mul hw, rdm1_modeRotOp hw, hfEnergy_rotate]

/-! ### The Hartree–Fock hypotheses at a minimizer -/

/-- **A Hartree–Fock minimum exists, and the hypotheses `hmin`, `hstat` hold in its basis.** For
every Hamiltonian data `h`, `V` and occupation `s` there is a unitary `w` such that
1. `U(w)|s⟩` minimizes the Hartree–Fock energy among all `U(u)|s⟩`;
2. with the rotated integrals `h' = wᴴ h w`, `V' = (w⊗w)ᴴ V (w⊗w)`, the energy of `|s⟩` is the same
   minimum value;
3. `hmin` of CR-04.14 holds for `h'`, `V'` and `|s⟩`;
4. `hstat` of CR-04.11–.13 holds for `h'`, `V'` and `|s⟩`;
5. stationarity holds at `U(w)|s⟩` in the original basis, in lean_dft's form for general `u`. -/
theorem hartreeFock_min_rotated (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (s : Finset (Fin M)) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ,
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy h V (rdm1 (slaterState w s)) ≤ hfEnergy h V (rdm1 (slaterState u s))) ∧
      hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState 1 s)) =
        hfEnergy h V (rdm1 (slaterState w s)) ∧
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState 1 s)) ≤
          hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState u s))) ∧
      (∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
        deriv (fun t : ℝ => hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w))
          (rdm1 (slaterState (NormedSpace.exp ((t : ℂ) • K)) s))) 0 = 0) ∧
      (∀ K ∈ skewAdjoint (Matrix (Fin M) (Fin M) ℂ),
        deriv (fun t : ℝ =>
          hfEnergy h V (rdm1 (slaterState (w * NormedSpace.exp ((t : ℂ) • K)) s))) 0 = 0) := by
  obtain ⟨w, hw, hmin⟩ := exists_hartreeFock_minimum h V s
  have hrot : ∀ u, hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState u s)) =
      hfEnergy h V (rdm1 (slaterState (w * u) s)) := fun u =>
    (hfEnergy_slaterState_mul h V hw u s).symm
  have hmin' : ∀ u ∈ unitaryGroup (Fin M) ℂ,
      hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState 1 s)) ≤
        hfEnergy (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (rdm1 (slaterState u s)) := by
    intro u hu
    rw [hrot, hrot, Matrix.mul_one]
    exact hmin _ (Submonoid.mul_mem _ hw hu)
  refine ⟨w, hw, hmin, by rw [hrot, Matrix.mul_one], hmin',
    hartreeFock_stationary_of_isMin _ _ s hmin', fun K hK => ?_⟩
  have h1 := hartreeFock_stationary_of_isMin _ _ s hmin' K hK
  simpa only [hrot] using h1

/-- **Brillouin's theorem at a Hartree–Fock minimum, in the original basis.** For a Hermitian
Hamiltonian, there is a minimizing unitary `w` such that `H` does not couple `U(w)|s⟩` to any
single substitution `U(w)|s \ {i} ∪ {a}⟩`. -/
theorem brillouin_of_hartreeFock_minimum (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hHerm : (ham h V).IsHermitian)
    (s : Finset (Fin M)) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ,
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy h V (rdm1 (slaterState w s)) ≤ hfEnergy h V (rdm1 (slaterState u s))) ∧
      ∀ i ∈ s, ∀ a ∉ s,
        inner ℂ (slaterState w (insert a (s.erase i))) (toFockCLM (ham h V) (slaterState w s)) =
          0 := by
  obtain ⟨w, hw, hmin, -, -, -, hstat⟩ := hartreeFock_min_rotated h V s
  exact ⟨w, hw, hmin, fun i hi a ha => QM.ManyBody.brillouin h V hw hHerm hstat hi ha⟩

/-! ### Covariance of the second-quantized Hamiltonian -/

theorem sum_smul_conj {m : Type*} [Fintype m] (A P Q : Matrix m m ℂ) (O : m → m → FockOp M) :
    ∑ x, ∑ y, A x y • ∑ a, ∑ b, (P x a * Q y b) • O a b =
      ∑ a, ∑ b, (Pᵀ * A * Q) a b • O a b := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
    Finset.sum_smul]
  calc _ = ∑ x, ∑ a, ∑ b, ∑ y, (A x y * (P x a * Q y b)) • O a b := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ y, (A x y * (P x a * Q y b)) • O a b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          congr 1
          ring

theorem modeRot_conj_mul {w : Matrix (Fin M) (Fin M) ℂ} (hw : w ∈ unitaryGroup (Fin M) ℂ)
    (X Y : FockOp M) : (modeRot w)ᴴ * (X * Y) * modeRot w =
      ((modeRot w)ᴴ * X * modeRot w) * ((modeRot w)ᴴ * Y * modeRot w) := by
  calc (modeRot w)ᴴ * (X * Y) * modeRot w =
        (modeRot w)ᴴ * X * (modeRot w * (modeRot w)ᴴ) * Y * modeRot w := by
          rw [modeRot_mul_conjTranspose hw]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- `U(w)ᴴ (Σ h_ij c_i† c_j) U(w) = Σ (wᴴ h w)_pq c_p† c_q`. -/
theorem modeRot_conj_oneBody {w : Matrix (Fin M) (Fin M) ℂ} (hw : w ∈ unitaryGroup (Fin M) ℂ)
    (h : Matrix (Fin M) (Fin M) ℂ) :
    (modeRot w)ᴴ * oneBody h * modeRot w = oneBody (wᴴ * h * w) := by
  have hterm : ∀ i j, (modeRot w)ᴴ * (cre i * ann j) * modeRot w =
      ∑ p, ∑ q, (w.map star i p * w j q) • (cre p * ann q) := by
    intro i j
    rw [modeRot_conj_mul hw, modeRot_conj_cre hw, modeRot_conj_ann hw, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, map_apply]
  have hstar : (w.map star)ᵀ = wᴴ := by ext; simp
  simp only [oneBody, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hterm]
  rw [sum_smul_conj, hstar]

theorem twoBody_eq_pair (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    twoBody V = (2⁻¹ : ℂ) • ∑ x, ∑ y, V x y • (cre x.1 * cre x.2 * ann y.2 * ann y.1) := by
  simp only [twoBody, Fintype.sum_prod_type]

theorem sum_reorder4 {α β : Type*} [Fintype α] [AddCommMonoid β] (f : α → α → α → α → β) :
    ∑ q, ∑ q', ∑ p', ∑ p, f q q' p' p = ∑ p, ∑ p', ∑ q, ∑ q', f q q' p' p := by
  calc _ = ∑ q, ∑ q', ∑ p, ∑ p', f q q' p' p :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q, ∑ p, ∑ q', ∑ p', f q q' p' p :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ q', ∑ p', f q q' p' p := Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ p', ∑ q', f q q' p' p :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- `U(w)ᴴ (½ Σ V_{ij,kl} c_i† c_j† c_l c_k) U(w)` is the two-body operator of `(w⊗w)ᴴ V (w⊗w)`. -/
theorem modeRot_conj_twoBody {w : Matrix (Fin M) (Fin M) ℂ} (hw : w ∈ unitaryGroup (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    (modeRot w)ᴴ * twoBody V * modeRot w = twoBody ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) := by
  have hterm : ∀ x y : Fin M × Fin M,
      (modeRot w)ᴴ * (cre x.1 * cre x.2 * ann y.2 * ann y.1) * modeRot w =
        ∑ a, ∑ b, ((w.map star ⊗ₖ w.map star) x a * (w ⊗ₖ w) y b) •
          (cre a.1 * cre a.2 * ann b.2 * ann b.1) := by
    rintro ⟨i, j⟩ ⟨k, l⟩
    rw [modeRot_conj_mul hw, modeRot_conj_mul hw, modeRot_conj_mul hw, modeRot_conj_cre hw,
      modeRot_conj_cre hw, modeRot_conj_ann hw, modeRot_conj_ann hw]
    simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type, kronecker_apply, map_apply,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
    refine (sum_reorder4 _).trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_)
    congr 1
    ring
  rw [twoBody_eq_pair, twoBody_eq_pair]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, hterm]
  rw [sum_smul_conj, kronecker_map_star_transpose]

/-- **Covariance of the Hamiltonian:** `U(w)ᴴ (ham h V) U(w) = ham h' V'`. -/
theorem modeRot_conj_ham {w : Matrix (Fin M) (Fin M) ℂ} (hw : w ∈ unitaryGroup (Fin M) ℂ)
    (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    (modeRot w)ᴴ * ham h V * modeRot w = ham (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) := by
  rw [ham, ham, Matrix.mul_add, Matrix.add_mul, modeRot_conj_oneBody hw, modeRot_conj_twoBody hw]

/-- The rotated Hamiltonian is Hermitian if the original one is. -/
theorem isHermitian_ham_rotate {w : Matrix (Fin M) (Fin M) ℂ} (hw : w ∈ unitaryGroup (Fin M) ℂ)
    {h : Matrix (Fin M) (Fin M) ℂ} {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hHerm : (ham h V).IsHermitian) :
    (ham (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w))).IsHermitian := by
  rw [← modeRot_conj_ham hw]
  have := isHermitian_conjTranspose_mul_mul (modeRot w) hHerm
  simpa only [Matrix.mul_assoc] using this

/-- **Møller–Plesset through second order at a Hartree–Fock minimum, in its rotated basis.** For a
Hermitian Hamiltonian and any occupation `g` there is a minimizing unitary `w` such that, for every
choice of orbital energies `ε` with the aufbau gap, CR-04.16 holds for the rotated integrals
`h' = wᴴ h w`, `V' = (w⊗w)ᴴ V (w⊗w)` and the reference `|g⟩`, with no Hartree–Fock hypothesis. -/
theorem moller_plesset_of_hartreeFock_minimum {N : ℕ} (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (hHerm : (ham h V).IsHermitian)
    (g : Determinant (Fin M) N) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ,
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy h V (rdm1 (slaterState w g.val)) ≤ hfEnergy h V (rdm1 (slaterState u g.val))) ∧
      ∀ ε : Fin M → ℝ, (∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a) →
        rsEnergy (detEnergy ε) (mpFluctuation (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) ε) g 0 =
            ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
          rsEnergy (detEnergy ε) (mpFluctuation (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) ε) g 0 +
              rsEnergy (detEnergy ε)
                (mpFluctuation (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) ε) g 1 =
            ∑ i ∈ g.val, (wᴴ * h * w) i i + 2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val,
              (((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (i, j) (i, j) -
                ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) (i, j) (j, i)) ∧
          rsEnergy (detEnergy ε) (mpFluctuation (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) ε) g 2 =
            (((1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
              Complex.normSq (antisymmetrizedIntegral ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) i j a b) /
                (ε i + ε j - ε a - ε b) : ℝ) : ℂ) ∧
          (1 / 4) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
            Complex.normSq (antisymmetrizedIntegral ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) i j a b) /
              (ε i + ε j - ε a - ε b) ≤ 0 := by
  obtain ⟨w, hw, hmin, -, hmin', -, -⟩ := hartreeFock_min_rotated h V g.val
  exact ⟨w, hw, hmin, fun ε haufbau => moller_plesset_of_hartreeFock_min_rsEnergy _ _ ε g
    (isHermitian_ham_rotate hw hHerm) haufbau hmin'⟩

end Coelestis.Correlation
