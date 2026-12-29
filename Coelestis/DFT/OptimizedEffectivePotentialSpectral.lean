import Coelestis.DFT.OptimizedEffectivePotentialFock
import CoelestisShared.SimpleEigenpairBranch
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# DF-20 · Exchange-only lattice OEP from simple occupied eigenvalues

The Kohn–Sham Hamiltonian is the real symmetric matrix `H₀ + diag v`; `v` includes
the Hartree and exchange parts of the local potential. At the reference potential
an orthonormal eigenbasis is partitioned into occupied and virtual states. Each
occupied energy is distinct from the energy of every other basis vector. Virtual
energies may repeat. The interaction kernel `U` is symmetric.

Simple-eigenvalue perturbation theory constructs the normalized occupied
eigenpair branches through the reference eigenbasis. Their energies remain
distinct locally, so the occupied orbitals remain orthogonal. Completeness of
the reference basis and differentiation of the explicit Hartree–Fock energy
then give the lattice OEP equation at any local minimum of this branch energy.

The theorem addresses fixed occupations continued from the reference basis.
Existence of a local minimum, degenerate occupied eigenspaces, complex or
multiple spin channels, and the continuum equation are outside this version.
-/

set_option autoImplicit false

open Filter
open scoped BigOperators ContDiff InnerProductSpace Matrix.Norms.Elementwise Topology

namespace Coelestis.DFT

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]
    [DecidableEq S] [DecidableEq O]

set_option maxHeartbeats 400000 in
/-- A symmetric lattice Hamiltonian with simple occupied levels determines a locally
orthonormal, differentiable occupied branch. A local minimum of its Hartree–Fock
energy satisfies the exchange-only OEP equation. -/
theorem oep_equation_of_simple_occupied (H₀ U : Matrix S S ℝ)
    (hSym : ∀ x y, H₀ x y = H₀ y x) (hUSym : ∀ x y, U x y = U y x)
    (v : S → ℝ) (b : OrthonormalBasis (O ⊕ A) ℝ (EuclideanSpace ℝ S))
    (e : O ⊕ A → ℝ)
    (hEig : ∀ j x, (∑ y, H₀ x y * b j y) + v x * b j x = e j * b j x)
    (hSimple : ∀ (i : O) (j : O ⊕ A), j ≠ Sum.inl i → e j ≠ e (Sum.inl i)) :
    ∃ (Φ : (S → ℝ) → O → S → ℝ) (Λ : (S → ℝ) → O → ℝ),
      (∀ i x, Φ v i x = b (Sum.inl i) x) ∧
      (∀ i, Λ v i = e (Sum.inl i)) ∧
      (∀ i x, ContDiffAt ℝ 1 (fun u => Φ u i x) v) ∧
      (∀ i, ContDiffAt ℝ 1 (fun u => Λ u i) v) ∧
      (∀ᶠ u in 𝓝 v, (∀ i x, (∑ y, H₀ x y * Φ u i y) + u x * Φ u i x = Λ u i * Φ u i x) ∧
        ∀ i j, ∑ x, Φ u i x * Φ u j x = if i = j then 1 else 0) ∧
      (IsLocalMin (fun u => oepFockEnergy H₀ U (Φ u)) v →
        ∀ x, ∑ y, oepKernel (fun i a z => b (Sum.inl i) z * b (Sum.inr a) z)
            (fun i => e (Sum.inl i)) (fun a => e (Sum.inr a)) x y * v y =
          oepExchangeSource (fun i a z => b (Sum.inl i) z * b (Sum.inr a) z)
            (fun i => e (Sum.inl i)) (fun a => e (Sum.inr a))
            (oepHxElement U (fun i x => b (Sum.inl i) x) (fun a x => b (Sum.inr a) x)) x) := by
  classical
  let matrixToOperator : Matrix S S ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  let H := fun u : S → ℝ => matrixToOperator (H₀ + Matrix.diagonal u)
  have hH : ContDiffAt ℝ 1 H v := by
    have hDiag : ContDiff ℝ 1 (fun u : S → ℝ => Matrix.diagonal u) :=
      (Matrix.diagonalLinearMap S ℝ ℝ).toContinuousLinearMap.contDiff
    exact (matrixToOperator.toContinuousLinearMap.contDiff.comp (contDiff_const.add hDiag)).contDiffAt
  have hApply (u : S → ℝ) (f : EuclideanSpace ℝ S) (x : S) :
      H u f x = (∑ y, H₀ x y * f y) + u x * f x := by
    change ((H₀ + Matrix.diagonal u).toEuclideanLin f) x = _
    rw [Matrix.toLpLin_apply]
    change (Matrix.mulVec (H₀ + Matrix.diagonal u) (WithLp.ofLp f)) x = _
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    rfl
  have hHerm : H₀.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.IsSymm.ext_iff.mpr fun x y => hSym y x)
  have hSymH (u : S → ℝ) (f g : EuclideanSpace ℝ S) :
      ⟪H u f, g⟫_ℝ = ⟪f, H u g⟫_ℝ :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (hHerm.add (Matrix.isHermitian_diagonal u))) f g
  have hBase (j : O ⊕ A) : H v (b j) = e j • b j := by
    refine PiLp.ext fun x => ?_
    exact (hApply v (b j) x).trans (hEig j x)
  have hLineEigenspace (i : O) (f : EuclideanSpace ℝ S)
      (hf : H v f = e (Sum.inl i) • f) : ∃ c : ℝ, f = c • b (Sum.inl i) := by
    refine ⟨⟪b (Sum.inl i), f⟫_ℝ, ?_⟩
    have hz (j : O ⊕ A) (hj : j ≠ Sum.inl i) : ⟪b j, f⟫_ℝ = 0 := by
      have h := hSymH v (b j) f
      rw [hBase, hf, real_inner_smul_left, real_inner_smul_right] at h
      apply (mul_eq_zero.mp (_ : (e j - e (Sum.inl i)) * ⟪b j, f⟫_ℝ = 0)).resolve_left
        (sub_ne_zero.mpr (hSimple i j hj))
      rw [sub_mul, sub_eq_zero]
      exact h
    calc
      f = ∑ j, ⟪b j, f⟫_ℝ • b j := (b.sum_repr' f).symm
      _ = ⟪b (Sum.inl i), f⟫_ℝ • b (Sum.inl i) := by
        refine Finset.sum_eq_single _ (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ _)).elim)
        rw [hz j hj, zero_smul]
  have hBranch (i : O) := Coelestis.Shared.exists_simple_unit_eigenpair_branch
    (one_ne_zero : (1 : ℕ∞ω) ≠ 0) hH (b.orthonormal.norm_eq_one (Sum.inl i))
      (hSymH v) (hBase (Sum.inl i)) (hLineEigenspace i)
  choose φ Λ hφBase hΛBase hSmooth hΛ hBranch using hBranch
  let Φ : (S → ℝ) → O → S → ℝ := fun u i x => φ i u x
  have hΦ (i : O) (x : S) : ContDiffAt ℝ 1 (fun u => Φ u i x) v :=
    (contDiffAt_piLp 2).mp (hSmooth i) x
  have hΦBase (i : O) (x : S) : Φ v i x = b (Sum.inl i) x := by
    exact congrArg (fun f : EuclideanSpace ℝ S => f x) (hφBase i)
  have hDistinct : ∀ᶠ u in 𝓝 v, ∀ i j, i ≠ j → Λ i u ≠ Λ j u := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    · refine (((hΛ i).continuousAt.sub (hΛ j).continuousAt).eventually_ne ?_).mono
        fun u hu _ => sub_ne_zero.mp hu
      change Λ i v - Λ j v ≠ 0
      rw [hΛBase i, hΛBase j]
      exact sub_ne_zero.mpr (hSimple j _ (fun h => hij (Sum.inl.inj h)))
  have hNearbyEig : ∀ᶠ u in 𝓝 v, ∀ i x,
      (∑ y, H₀ x y * Φ u i y) + u x * Φ u i x = Λ i u * Φ u i x := by
    filter_upwards [eventually_all.mpr hBranch] with u hu i x
    exact (hApply u (φ i u) x).symm.trans
      (congrArg (fun f : EuclideanSpace ℝ S => f x) (hu i).1)
  have hNearbyOrtho : ∀ᶠ u in 𝓝 v, ∀ i j,
      ∑ x, Φ u i x * Φ u j x = if i = j then 1 else 0 := by
    filter_upwards [eventually_all.mpr hBranch, hDistinct] with u hu hDistinct i j
    have hPair : ⟪φ i u, φ j u⟫_ℝ = ∑ x, Φ u i x * Φ u j x := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Φ, mul_comm]
    rw [← hPair]
    split_ifs with hij
    · subst j
      simp [(hu i).2]
    · have h := hSymH u (φ i u) (φ j u)
      rw [(hu i).1, (hu j).1, real_inner_smul_left, real_inner_smul_right] at h
      exact (mul_eq_zero.mp (by rw [sub_mul, sub_eq_zero]; exact h :
        (Λ i u - Λ j u) * ⟪φ i u, φ j u⟫_ℝ = 0)).resolve_left
          (sub_ne_zero.mpr (hDistinct i j hij))
  refine ⟨Φ, fun u i => Λ i u, hΦBase, hΛBase, hΦ, hΛ,
    hNearbyEig.and hNearbyOrtho, ?_⟩
  intro hmin
  let ψ : A → S → ℝ := fun a x => b (Sum.inr a) x
  have hComplete (x y : S) :
      (∑ i, Φ v i x * Φ v i y) + (∑ a, ψ a x * ψ a y) = if x = y then 1 else 0 := by
    rw [← (EuclideanSpace.basisFun S ℝ).inner_eq_ite,
      ← b.sum_inner_mul_inner, Fintype.sum_sum_type]
    simp only [EuclideanSpace.basisFun_inner, EuclideanSpace.inner_basisFun_real, hΦBase, ψ]
  have hLine (w : S → ℝ) : ContDiffAt ℝ 1 (fun t : ℝ => v + t • w) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul_const w)
  have hLineBase (w : S → ℝ) : v + (0 : ℝ) • w = v := by simp
  have hTendsto (w : S → ℝ) : Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) := by
    have h : Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 (v + (0 : ℝ) • w)) :=
      (hLine w).continuousAt
    rwa [hLineBase] at h
  have hAlongΦ (w : S → ℝ) (i : O) (x : S) :
      DifferentiableAt ℝ (fun t : ℝ => Φ (v + t • w) i x) 0 := by
    have hf := (hΦ i x).differentiableAt (by decide)
    exact (show DifferentiableAt ℝ (fun u => Φ u i x) (v + (0 : ℝ) • w) by
      rwa [hLineBase]).comp 0 ((hLine w).differentiableAt (by decide))
  have hAlongΛ (w : S → ℝ) (i : O) :
      DifferentiableAt ℝ (fun t : ℝ => Λ i (v + t • w)) 0 := by
    have hf := (hΛ i).differentiableAt (by decide)
    exact (show DifferentiableAt ℝ (Λ i) (v + (0 : ℝ) • w) by
      rwa [hLineBase]).comp 0 ((hLine w).differentiableAt (by decide))
  have hGap (i : O) (a : A) : Λ i v - e (Sum.inr a) ≠ 0 := by
    rw [hΛBase]
    exact sub_ne_zero.mpr (hSimple i (Sum.inr a) (by simp)).symm
  have hOEP := oep_equation_of_fockEnergy H₀ U hSym hUSym v ψ
    (fun a => e (Sum.inr a)) (fun a => hEig (Sum.inr a)) Φ (fun u i => Λ i u)
    (fun w i x => deriv (fun t : ℝ => Φ (v + t • w) i x) 0)
    (fun w i => deriv (fun t : ℝ => Λ i (v + t • w)) 0)
    (fun w => (hTendsto w).eventually hNearbyEig)
    (fun w => (hTendsto w).eventually hNearbyOrtho) hComplete
    (fun w i x => (hAlongΦ w i x).hasDerivAt) (fun w i => (hAlongΛ w i).hasDerivAt) hmin hGap
  have hΦReference : Φ v = fun i x => b (Sum.inl i) x := funext fun i => funext (hΦBase i)
  simpa only [hΦReference, hΛBase, ψ] using hOEP

end Coelestis.DFT
