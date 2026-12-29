import Coelestis.AdvancedQuantum.LandauSchwartzCore
import Hilbert6.Spectral.Unbounded.Spectrum
import Hilbert6.Operators.LpDiagonal

/-!
# QA-19 · Landau levels: domain and spectrum of the closure of the Landau Hamiltonian

Spinless particle of charge `e > 0` and mass `m > 0` in the plane, uniform field `B > 0`, Landau
gauge (QA-37 conventions). `LandauSchwartzCore` shows that the differential Landau Hamiltonian with
domain `𝓢(ℝ²)` is essentially self-adjoint and that its closure equals the closure of the operator
defined diagonal in the planar Landau basis `Ψ_{n,j}` with eigenvalues `ħω_c(n + 1/2)`.

This module computes that closure and its spectrum as a set.

* **Closure of a diagonal operator (general Hilbert basis `b`, real eigenvalues `λᵢ`).** The
  closure equals the adjoint. Its domain is exactly the vectors `x` with `(λᵢ ⟨bᵢ, x⟩)ᵢ ∈ ℓ²`, and
  on it the closure acts by `⟨bᵢ, A x⟩ = λᵢ ⟨bᵢ, x⟩`.
* **Spectrum of the closure.** With the spectrum of an unbounded operator from the vendored
  Hilbert6 library (`pmapSpectrum`: `z` is in the resolvent set when `A − z` has a bounded
  two-sided inverse defined on all of `H` and landing in the domain), the spectrum of the closure
  is the closure in `ℂ` of the set of eigenvalues `{λᵢ}`. Off it the inverse is built
  coordinatewise from the gap `inf_i |λᵢ − z| > 0`. On it, a bounded inverse `R` would give
  `1 = ‖bᵢ‖ ≤ ‖R‖ |λᵢ − z|` for all `i`, which is impossible near an eigenvalue.
* **Landau Hamiltonian.** The Landau levels are spaced by `ħω_c > 0`, so their set is closed, and
  the spectrum of the closure of the differential Landau Hamiltonian on Schwartz space is exactly
  `{ħω_c(n + 1/2) : n ∈ ℕ}`. Its domain is described in every planar Landau basis.

Assumptions: `m, e, B > 0`; the auxiliary oscillator `Q'` labelling the degeneracy index is
arbitrary. Not covered: the degeneracy count `eB/h` per unit area on a torus, the core
`C_c^∞(ℝ²)`, and magnetic translations as unitaries commuting with the closure.

Catalogue: QA-19 (spectrum of the closure as a set).
-/

set_option autoImplicit false

open scoped InnerProductSpace ENNReal
open MeasureTheory LinearPMap

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension Constants
open Hilbert6.Spectral.Unbounded (pmapSpectrum IsResolvent)

section DiagonalClosure

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The span of a Hilbert basis, the domain of the diagonal operator, is dense. -/
theorem diagonalOperator_dense (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    Dense ((diagonalOperator b lam).domain : Set H) := by
  rw [diagonalOperator_domain]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span

/-- The closure of a diagonal operator with real eigenvalues equals its adjoint. -/
theorem diagonalOperator_closure_eq_adjoint (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    (diagonalOperator b lam).closure = (diagonalOperator b lam)† := by
  have hESA := diagonalOperator_isEssentiallySelfAdjoint b lam
  have hSA : IsSelfAdjoint (diagonalOperator b lam).closure := hESA
  rw [← hESA.isUnbounded.adjoint_closure_eq_adjoint]
  exact (isSelfAdjoint_def.mp hSA).symm

/-- On the domain of the adjoint, the coordinates are multiplied by the eigenvalues. -/
theorem diagonalOperator_adjoint_repr (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam)†.domain) (i : ι) :
    b.repr ((diagonalOperator b lam)† x) i = (lam i : ℂ) * b.repr x i := by
  have h := adjoint_isFormalAdjoint (diagonalOperator_dense b lam) x
    ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
  rw [diagonalOperator_apply_basis, inner_smul_right] at h
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    ← inner_conj_symm (b i) ((diagonalOperator b lam)† x)]
  change (starRingEnd ℂ) ⟪(diagonalOperator b lam)† x, b i⟫_ℂ = _
  rw [h, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- A vector whose coordinates multiplied by the eigenvalues are those of some `w` lies in the
domain of the adjoint, which maps it to `w`. -/
theorem diagonalOperator_mem_adjoint_domain (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (x w : H)
    (hw : ∀ i, b.repr w i = (lam i : ℂ) * b.repr x i) :
    ∃ hx : x ∈ (diagonalOperator b lam)†.domain, (diagonalOperator b lam)† ⟨x, hx⟩ = w := by
  have hInner : ∀ y : (diagonalOperator b lam).domain,
      ⟪w, (y : H)⟫_ℂ = ⟪x, diagonalOperator b lam y⟫_ℂ := by
    intro y
    rw [← b.tsum_inner_mul_inner w y, ← b.tsum_inner_mul_inner x]
    refine tsum_congr fun i => ?_
    have h1 := diagonalOperator_unitary b lam y i
    have h2 := hw i
    simp only [HilbertBasis.repr_apply_apply] at h1 h2
    rw [h1, ← inner_conj_symm w (b i), ← inner_conj_symm x (b i), h2, map_mul,
      Complex.conj_ofReal]
    ring
  have hx : x ∈ (diagonalOperator b lam)†.domain := mem_adjoint_domain_of_exists x ⟨w, hInner⟩
  exact ⟨hx, adjoint_apply_eq (diagonalOperator_dense b lam) ⟨x, hx⟩ hInner⟩

/-- **Action of the closure.** On the domain of the closure of a diagonal operator, the
coordinates are multiplied by the eigenvalues: `⟨bᵢ, A x⟩ = λᵢ ⟨bᵢ, x⟩`. -/
theorem diagonalOperator_closure_repr (b : HilbertBasis ι ℂ H) (lam : ι → ℝ)
    (x : (diagonalOperator b lam).closure.domain) (i : ι) :
    b.repr ((diagonalOperator b lam).closure x) i = (lam i : ℂ) * b.repr x i := by
  obtain ⟨hdom, happ⟩ := LinearPMap.ext_iff.mp (diagonalOperator_closure_eq_adjoint b lam)
  have hx : (x : H) ∈ (diagonalOperator b lam)†.domain := hdom ▸ x.2
  rw [show (diagonalOperator b lam).closure x =
      (diagonalOperator b lam)† ⟨x, hx⟩ from happ (x := (x : H)) (hf := x.2) (hg := hx)]
  exact diagonalOperator_adjoint_repr b lam ⟨x, hx⟩ i

/-- A vector whose coordinates multiplied by the eigenvalues are those of some `w` lies in the
domain of the closure, which maps it to `w`. -/
theorem diagonalOperator_closure_mem_domain (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (x w : H)
    (hw : ∀ i, b.repr w i = (lam i : ℂ) * b.repr x i) :
    ∃ hx : x ∈ (diagonalOperator b lam).closure.domain,
      (diagonalOperator b lam).closure ⟨x, hx⟩ = w := by
  obtain ⟨hdom, happ⟩ := LinearPMap.ext_iff.mp (diagonalOperator_closure_eq_adjoint b lam)
  obtain ⟨hx, hxw⟩ := diagonalOperator_mem_adjoint_domain b lam x w hw
  have hx' : x ∈ (diagonalOperator b lam).closure.domain := hdom ▸ hx
  exact ⟨hx', (happ (hf := hx') (hg := hx)).trans hxw⟩

/-- **Domain of the closure.** A vector lies in the domain of the closure of a diagonal operator
exactly when its coordinates multiplied by the eigenvalues are square summable. -/
theorem diagonalOperator_closure_domain (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) (x : H) :
    x ∈ (diagonalOperator b lam).closure.domain ↔
      Memℓp (fun i => (lam i : ℂ) * b.repr x i) 2 := by
  constructor
  · intro hx
    have h := lp.memℓp (b.repr ((diagonalOperator b lam).closure ⟨x, hx⟩))
    have hfun : (⇑(b.repr ((diagonalOperator b lam).closure ⟨x, hx⟩)) : ι → ℂ) =
        fun i => (lam i : ℂ) * b.repr x i :=
      funext fun i => diagonalOperator_closure_repr b lam ⟨x, hx⟩ i
    rwa [hfun] at h
  · intro hmem
    obtain ⟨hx, -⟩ := diagonalOperator_closure_mem_domain b lam x
      (b.repr.symm ⟨_, hmem⟩) (fun i => by rw [LinearIsometryEquiv.apply_symm_apply])
    exact hx

/-- **Spectrum of the closure of a diagonal operator.** For any Hilbert basis and real
eigenvalues, the spectrum of the closure is the closure in `ℂ` of the set of eigenvalues. -/
theorem diagonalOperator_closure_pmapSpectrum (b : HilbertBasis ι ℂ H) (lam : ι → ℝ) :
    pmapSpectrum (diagonalOperator b lam).closure = closure (Set.range fun i => (lam i : ℂ)) := by
  ext z
  constructor
  · intro hz
    by_contra hcl
    apply hz
    obtain ⟨ε, hε, hgap⟩ : ∃ ε > 0, ∀ i, ε ≤ ‖(lam i : ℂ) - z‖ := by
      rw [Metric.mem_closure_iff] at hcl
      push Not at hcl
      obtain ⟨ε, hε, h⟩ := hcl
      exact ⟨ε, hε, fun i => by
        have := h _ ⟨i, rfl⟩
        rwa [dist_eq_norm, norm_sub_rev] at this⟩
    have hne : ∀ i, (lam i : ℂ) - z ≠ 0 := fun i h => by
      have := hgap i
      rw [h, norm_zero] at this
      linarith
    let D : ∀ _ : ι, ℂ →L[ℂ] ℂ := fun i => ((lam i : ℂ) - z)⁻¹ • ContinuousLinearMap.id ℂ ℂ
    have hD : ∀ i, ‖D i‖ ≤ ε⁻¹ := by
      intro i
      refine (norm_smul_le ((lam i : ℂ) - z)⁻¹ (ContinuousLinearMap.id ℂ ℂ)).trans ?_
      calc ‖((lam i : ℂ) - z)⁻¹‖ * ‖ContinuousLinearMap.id ℂ ℂ‖
          ≤ ‖((lam i : ℂ) - z)⁻¹‖ * 1 := by
            gcongr
            exact ContinuousLinearMap.norm_id_le
        _ ≤ ε⁻¹ := by
            rw [mul_one, norm_inv]
            exact inv_anti₀ hε (hgap i)
    let R := Hilbert6.lpDiag D (inv_nonneg.mpr hε.le) hD
    let Bop : H →L[ℂ] H :=
      (b.repr.symm.toContinuousLinearEquiv : lp (fun _ : ι => ℂ) 2 →L[ℂ] H) ∘L R ∘L
        (b.repr.toContinuousLinearEquiv : H →L[ℂ] lp (fun _ : ι => ℂ) 2)
    have hB : ∀ ψ i, b.repr (Bop ψ) i = ((lam i : ℂ) - z)⁻¹ * b.repr ψ i := by
      intro ψ i
      simp [Bop, R, D]
    have hmem : ∀ ψ, ∃ hx : Bop ψ ∈ (diagonalOperator b lam).closure.domain,
        (diagonalOperator b lam).closure ⟨Bop ψ, hx⟩ = ψ + z • Bop ψ := fun ψ =>
      diagonalOperator_closure_mem_domain b lam (Bop ψ) (ψ + z • Bop ψ) (fun i => by
        rw [_root_.map_add, _root_.map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, hB,
          smul_eq_mul]
        field_simp [hne i]
        ring)
    refine ⟨Bop, fun ψ => (hmem ψ).1, fun ψ => ?_, fun φ => ?_⟩
    · rw [(hmem ψ).2]
      abel
    · apply b.repr.injective
      ext i
      rw [hB, _root_.map_sub, _root_.map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, diagonalOperator_closure_repr]
      field_simp [hne i]
  · classical
    intro hz hres
    obtain ⟨Bop, hB⟩ := hres
    have hbound : ∀ i, 1 ≤ ‖Bop‖ * ‖(lam i : ℂ) - z‖ := by
      intro i
      obtain ⟨hx, hAx⟩ := diagonalOperator_closure_mem_domain b lam (b i) ((lam i : ℂ) • b i)
        (fun j => by
          rw [_root_.map_smul, HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          rcases eq_or_ne j i with rfl | h
          · rfl
          · simp [lp.single_apply, h])
      have h := hB.leftInverse ⟨b i, hx⟩
      simp only at h
      rw [hAx, ← sub_smul, _root_.map_smul] at h
      have hn := congrArg norm h
      rw [norm_smul, b.orthonormal.1 i] at hn
      calc (1 : ℝ) = ‖(lam i : ℂ) - z‖ * ‖Bop (b i)‖ := hn.symm
        _ ≤ ‖(lam i : ℂ) - z‖ * (‖Bop‖ * ‖b i‖) := by
            gcongr
            exact Bop.le_opNorm _
        _ = ‖Bop‖ * ‖(lam i : ℂ) - z‖ := by
            rw [b.orthonormal.1 i]
            ring
    rw [Metric.mem_closure_iff] at hz
    obtain ⟨w, ⟨i, rfl⟩, hi⟩ := hz (‖Bop‖ + 1)⁻¹ (by positivity)
    rw [dist_eq_norm, norm_sub_rev] at hi
    have h2 : ‖Bop‖ * ‖(lam i : ℂ) - z‖ ≤ ‖Bop‖ * (‖Bop‖ + 1)⁻¹ := by
      gcongr
    have h3 : ‖Bop‖ * (‖Bop‖ + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    linarith [hbound i]

end DiagonalClosure

/-- The Landau levels are spaced by `ħω_c > 0`, so their set is closed in `ℂ`. -/
theorem landauLevel_range_isClosed (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) : IsClosed (Set.range fun n : ℕ => (landauLevel m e B n : ℂ)) := by
  have hω : 0 < (ℏ : ℝ) * cyclotronFrequency m e B := by
    have := ℏ_pos
    unfold cyclotronFrequency
    positivity
  refine Metric.isClosed_of_pairwise_le_dist hω ?_
  rintro _ ⟨n, rfl⟩ _ ⟨k, rfl⟩ hnk
  have hne : n ≠ k := fun h => hnk (by rw [h])
  have hdiff : (landauLevel m e B n : ℂ) - landauLevel m e B k =
      (((ℏ : ℝ) * cyclotronFrequency m e B * ((n : ℝ) - k) : ℝ) : ℂ) := by
    unfold landauLevel
    push_cast
    ring
  have hone : (1 : ℝ) ≤ |(n : ℝ) - k| := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
  rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hω]
  nlinarith

/-- **Domain of the closed Landau Hamiltonian.** In every planar Landau basis, a vector of
`L²(ℝ²)` lies in the domain of the closure of the differential Landau Hamiltonian on Schwartz
space exactly when its coordinates multiplied by the Landau levels are square summable. -/
theorem landauSchwartzHamiltonian_closure_domain (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    f ∈ (landauSchwartzHamiltonian m e B).closure.domain ↔
      Memℓp (fun i : ℕ × ℕ => (landauLevel m e B i.1 : ℂ) *
        (landauPlanarBasis m e B hMass hCharge hField Q').repr f i) 2 := by
  have h := diagonalOperator_closure_domain (landauPlanarBasis m e B hMass hCharge hField Q')
    (fun i : ℕ × ℕ => landauLevel m e B i.1) f
  have hdom := (LinearPMap.ext_iff.mp
    (landauSchwartzHamiltonian_closure_eq m e B hMass hCharge hField Q')).1
  rw [hdom]
  exact h

/-- **Action of the closed Landau Hamiltonian.** On its domain, the closure multiplies the
coordinate of `Ψ_{n,j}` by `ħω_c(n + 1/2)`. -/
theorem landauSchwartzHamiltonian_closure_repr (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator)
    (f : (landauSchwartzHamiltonian m e B).closure.domain) (i : ℕ × ℕ) :
    (landauPlanarBasis m e B hMass hCharge hField Q').repr
        ((landauSchwartzHamiltonian m e B).closure f) i =
      (landauLevel m e B i.1 : ℂ) * (landauPlanarBasis m e B hMass hCharge hField Q').repr f i := by
  obtain ⟨hdom, happ⟩ := LinearPMap.ext_iff.mp
    (landauSchwartzHamiltonian_closure_eq m e B hMass hCharge hField Q')
  have hf : (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∈
      (landauPlanarHamiltonian m e B hMass hCharge hField Q').closure.domain := by
    rw [← hdom]
    exact f.2
  have hEq := happ (x := (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) (hf := f.2) (hg := hf)
  simp only [Subtype.coe_eta] at hEq
  rw [hEq]
  exact diagonalOperator_closure_repr (landauPlanarBasis m e B hMass hCharge hField Q')
    (fun i : ℕ × ℕ => landauLevel m e B i.1) ⟨f, hf⟩ i

/-- **Spectrum of the Landau Hamiltonian (QA-19).** The spectrum of the closure of the
differential Landau Hamiltonian on Schwartz space is exactly the set of Landau levels
`{ħω_c(n + 1/2) : n ∈ ℕ}`. -/
theorem landauSchwartzHamiltonian_closure_pmapSpectrum (m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) :
    pmapSpectrum (landauSchwartzHamiltonian m e B).closure =
      Set.range fun n : ℕ => (landauLevel m e B n : ℂ) := by
  rw [landauSchwartzHamiltonian_closure_eq m e B hMass hCharge hField
      (cyclotronOscillator m e B hMass hCharge hField), landauPlanarHamiltonian,
    diagonalOperator_closure_pmapSpectrum]
  have hrange : (Set.range fun i : ℕ × ℕ => ((landauLevel m e B i.1 : ℝ) : ℂ)) =
      Set.range fun n : ℕ => (landauLevel m e B n : ℂ) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(n, 0), rfl⟩
  rw [hrange, (landauLevel_range_isClosed m e B hMass hCharge hField).closure_eq]

end Coelestis.AdvancedQuantum
