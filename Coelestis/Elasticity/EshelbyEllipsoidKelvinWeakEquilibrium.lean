import Coelestis.Elasticity.EshelbyKelvinDipoleWeakPairing
import Coelestis.Elasticity.EshelbyCompactVolumeKernelFubini
import Coelestis.Elasticity.EshelbyKelvinVolumeKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# EA-14 · Weak interface equilibrium for the physical Kelvin volume displacement

For the isotropic equal-modulus ellipsoidal inclusion, the exact Kelvin
volume displacement has distributional Navier source equal to the
divergence of the constant eigenstress multiplied by the ellipsoid
indicator. The proof pairs each translated Kelvin dipole with a test
and integrates the resulting source identity over the actual ellipsoid.
See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Metric Physlib.Distribution Set WithLp
open scoped ContDiff SchwartzMap Space Topology

namespace Coelestis.Elasticity

private abbrev X₃ := Space 3
private abbrev I := Fin 3
private noncomputable abbrev e := (Space.basis (d := 3)).repr

private theorem distBounded_locallyIntegrable {f : X₃ → ℝ} (hf : Space.IsDistBounded f) :
    LocallyIntegrable f := by
  intro x
  let b : ContDiffBump x := ⟨1, 2, by norm_num, by norm_num⟩
  let η : 𝓢(X₃, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  refine ⟨ball x 1, isOpen_ball.mem_nhds (mem_ball_self zero_lt_one), ?_⟩
  apply (hf.integrable_space_mul η).integrableOn.congr_fun _ measurableSet_ball
  intro y hy
  change b y * f y = f y
  rw [b.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

private theorem transport_locallyIntegrable {f : X₃ → ℝ} (hf : LocallyIntegrable f) :
    LocallyIntegrable (fun p : Position => f (e.symm p)) := by
  intro p
  obtain ⟨S, hS, hI⟩ := hf (e.symm p)
  refine ⟨e.symm ⁻¹' S, e.symm.continuous.continuousAt.preimage_mem_nhds hS, ?_⟩
  exact ((Space.basis (d := 3)).measurePreserving_repr_symm.integrableOn_comp_preimage
    e.symm.toHomeomorph.measurableEmbedding).mpr hI

private theorem shift_integrableOn (K : Set Position) (hK : IsCompact K)
    {f : Position → ℝ} (hf : LocallyIntegrable f) (x : Position) :
    IntegrableOn (fun y : Position => f (x - y)) K := by
  let m := Homeomorph.subLeft x
  have hLocal : IntegrableOn f (m '' K) := hf.integrableOn_isCompact (hK.image m.continuous)
  have h := (((volume : Measure Position).measurePreserving_sub_left x).integrableOn_comp_preimage
    m.measurableEmbedding).mpr hLocal
  rw [show (fun y : Position => x - y) ⁻¹' (m '' K) = K from preimage_image_eq _ m.injective] at h
  exact h

private noncomputable def jet (μ ν : ℝ) (p : I × I) (r : I) (y : Position) (x : X₃) : ℝ :=
  kelvinPartial (fun z => kelvinDisplacement μ ν (Pi.single p.1 1) z r) p.2 (x - e.symm y).val

private noncomputable def jet₀ (μ ν : ℝ) (p : I × I) (r : I) (x : Position) : ℝ :=
  kelvinPartial (fun z => kelvinDisplacement μ ν (Pi.single p.1 1) z r) p.2 (ofLp x)

private theorem jet_eq (μ ν : ℝ) (p : I × I) (r : I) (y : Position) (x : X₃) :
    jet μ ν p r y x = jet₀ μ ν p r (e x - y) := by
  rfl

private theorem jet_locallyIntegrable (μ lam ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (p : I × I) (r : I) :
    LocallyIntegrable (jet₀ μ ν p r) := by
  obtain ⟨hG, _⟩ := eshelby_kelvin_dipole_distributional_navier μ lam ν (Pi.single p.1 1) hμ hν hLam p.2
  have hEq : (fun x : Position => kelvinPartial
      (fun z => kelvinDisplacement μ ν (Pi.single p.1 1) z r) p.2 (e.symm x).val) = jet₀ μ ν p r := by
    rfl
  exact hEq ▸ transport_locallyIntegrable (distBounded_locallyIntegrable (hG r))

private theorem jet_joint_integrable (K : Set Position) (hK : IsCompact K)
    (μ ν : ℝ) (p : I × I) (r : I) (hf : LocallyIntegrable (jet₀ μ ν p r))
    (φ : X₃ → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun q : X₃ × Position => φ q.1 * jet μ ν p r q.2 q.1)
      (volume.prod (volume.restrict K)) := by
  let g (x : Position) := φ (e.symm x)
  have hgc : HasCompactSupport g := hφc.comp_homeomorph e.symm.toHomeomorph
  have hJ := eshelby_compact_volume_kernel_test_integrable K hK (jet₀ μ ν p r) g hf
    (hφ.comp e.symm.continuous) hgc
  have H : MeasurePreserving (Prod.map e (id : Position → Position))
      ((volume : Measure X₃).prod (volume.restrict K))
      ((volume : Measure Position).prod (volume.restrict K)) :=
    (Space.basis (d := 3)).measurePreserving_repr.prod (MeasurePreserving.id _)
  have h := H.integrable_comp_of_integrable hJ
  have hEq : (fun q : X₃ × Position =>
      jet₀ μ ν p r ((Prod.map e id q).1 - (Prod.map e id q).2) * g (Prod.map e id q).1) =
      fun q : X₃ × Position => φ q.1 * jet μ ν p r q.2 q.1 := by
    funext q
    simp only [g, jet_eq μ ν p r]
    exact mul_comm _ _
  exact hEq ▸ h

private theorem test_volume_pair (K : Set Position) (hK : IsCompact K)
    (μ ν : ℝ) (c : I × I → ℝ) (r : I)
    (hf : ∀ p, LocallyIntegrable (jet₀ μ ν p r))
    (φ : X₃ → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∫ x : X₃, φ x * (∫ y in K, ∑ p, c p * jet μ ν p r y x)) =
      ∑ p, c p * ∫ y in K, ∫ x : X₃, φ x * jet μ ν p r y x := by
  let β := (volume : Measure Position).restrict K
  let J (p : I × I) (q : X₃ × Position) := φ q.1 * jet μ ν p r q.2 q.1
  have hJ (p : I × I) : Integrable (J p) (volume.prod β) :=
    jet_joint_integrable K hK μ ν p r (hf p) φ hφ hφc
  have hXY (p : I × I) : Integrable (fun x : X₃ => ∫ y, J p (x, y) ∂β) :=
    (hJ p).integral_prod_left
  have hEq (x : X₃) :
      φ x * (∫ y in K, ∑ p, c p * jet μ ν p r y x) =
        ∑ p, c p * ∫ y, J p (x, y) ∂β := by
    have hY (p : I × I) : Integrable (fun y => jet μ ν p r y x) β := by
      simp_rw [jet_eq]
      exact shift_integrableOn K hK (hf p) (e x)
    rw [integral_finsetSum _ (fun p _ => (hY p).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [J, integral_const_mul]
    ring
  simp_rw [hEq]
  rw [integral_finsetSum _ (fun p _ => (hXY p).const_mul _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, ← integral_prod _ (hJ p), integral_prod_symm _ (hJ p)]

/-- The physical Kelvin volume field satisfies the weak Lamé equation with the divergence of the inclusion eigenstress. -/
theorem eshelby_ellipsoid_kelvin_weak_equilibrium (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (E : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (η : 𝓢(Space 3, ℝ))
    (hηc : HasCompactSupport (η : Space 3 → ℝ)) :
    μ * (∑ j : Fin 3, ∫ x : Space 3, Space.deriv j (Space.deriv j (η : Space 3 → ℝ)) x *
      eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (Space.basis.repr x) i) +
    (lam + μ) * (∑ j : Fin 3, ∫ x : Space 3, Space.deriv j (Space.deriv i (η : Space 3 → ℝ)) x *
      eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (Space.basis.repr x) j) =
      -∑ k : Fin 3, eshelbyIsotropicEigenstress lam μ E i k *
        ∫ y in eshelbyEllipsoidRegion a, Space.deriv k (η : Space 3 → ℝ) (Space.basis.repr.symm y) := by
  let K := eshelbyEllipsoidRegion a
  let β := (volume : Measure Position).restrict K
  let u (r : I) (x : X₃) := eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (e x) r
  let c (p : I × I) := -eshelbyIsotropicEigenstress lam μ E p.1 p.2
  let A (j : I) := Space.deriv j (Space.deriv j (η : X₃ → ℝ))
  let B (j : I) := Space.deriv j (Space.deriv i (η : X₃ → ℝ))
  let L (p : I × I) (j : I) (y : Position) := ∫ x : X₃, A j x * jet μ ν p i y x
  let R (p : I × I) (j : I) (y : Position) := ∫ x : X₃, B j x * jet μ ν p j y x
  have hK := isCompact_eshelby_ellipsoid_region a ha
  have hF (p : I × I) (r : I) := jet_locallyIntegrable μ lam ν hμ hν hLam p r
  have hU (r : I) (x : X₃) : u r x = ∫ y in K, ∑ p, c p * jet μ ν p r y x := by
    simp only [u, eshelbyEllipsoidKelvinVolumeDisplacement, c, Fintype.sum_prod_type,
      neg_mul, Finset.sum_neg_distrib, integral_neg, jet_eq, jet₀, K]
  have hSmooth (j k : I) : Continuous (Space.deriv j (Space.deriv k (η : X₃ → ℝ))) := by
    have hOne : ContDiff ℝ ∞ (Space.deriv k (η : X₃ → ℝ)) :=
      (η.smooth'.fderiv_right (by simp)).clm_apply contDiff_const
    have hTwo : ContDiff ℝ ∞ (Space.deriv j (Space.deriv k (η : X₃ → ℝ))) :=
      (hOne.fderiv_right (by simp)).clm_apply contDiff_const
    exact hTwo.continuous
  have hCompact (j k : I) : HasCompactSupport (Space.deriv j (Space.deriv k (η : X₃ → ℝ))) :=
    HasCompactSupport.fderiv_apply ℝ (HasCompactSupport.fderiv_apply ℝ hηc (Space.basis k)) (Space.basis j)
  have hL (p : I × I) (j : I) : Integrable (L p j) β :=
    (jet_joint_integrable K hK μ ν p i (hF p i) (A j) (hSmooth j j) (hCompact j j)).swap.integral_prod_left
  have hR (p : I × I) (j : I) : Integrable (R p j) β :=
    (jet_joint_integrable K hK μ ν p j (hF p j) (B j) (hSmooth j i) (hCompact j i)).swap.integral_prod_left
  have hPL (j : I) : (∫ x : X₃, A j x * u i x) = ∑ p, c p * ∫ y, L p j y ∂β := by
    simp_rw [hU i]
    exact test_volume_pair K hK μ ν c i (fun p => hF p i) (A j) (hSmooth j j) (hCompact j j)
  have hPR (j : I) : (∫ x : X₃, B j x * u j x) = ∑ p, c p * ∫ y, R p j y ∂β := by
    simp_rw [hU j]
    exact test_volume_pair K hK μ ν c j (fun p => hF p j) (B j) (hSmooth j i) (hCompact j i)
  have hPair (p : I × I) :
      μ * (∑ j, ∫ y, L p j y ∂β) + (lam + μ) * (∑ j, ∫ y, R p j y ∂β) =
        (Pi.single p.1 (1 : ℝ) : I → ℝ) i *
          ∫ y, Space.deriv p.2 (η : X₃ → ℝ) (e.symm y) ∂β := by
    let J (y : Position) := μ * (∑ j, L p j y) + (lam + μ) * (∑ j, R p j y)
    have hJL : Integrable (fun y => μ * ∑ j, L p j y) β :=
      (integrable_finsetSum Finset.univ fun j _ => hL p j).const_mul μ
    have hJR : Integrable (fun y => (lam + μ) * ∑ j, R p j y) β :=
      (integrable_finsetSum Finset.univ fun j _ => hR p j).const_mul (lam + μ)
    calc
      _ = ∫ y, J y ∂β := by
        simp only [J, integral_add hJL hJR, integral_const_mul,
          integral_finsetSum Finset.univ (fun j _ => hL p j),
          integral_finsetSum Finset.univ (fun j _ => hR p j)]
      _ = ∫ y, (Pi.single p.1 (1 : ℝ) : I → ℝ) i *
           Space.deriv p.2 (η : X₃ → ℝ) (e.symm y) ∂β := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y =>
          eshelby_kelvin_dipole_translated_weak_pairing μ lam ν (Pi.single p.1 1) hμ hν hLam y i p.2 η
      _ = _ := integral_const_mul _ _
  change μ * (∑ j, ∫ x : X₃, A j x * u i x) + (lam + μ) * (∑ j, ∫ x : X₃, B j x * u j x) = _
  simp_rw [hPL, hPR]
  rw [Finset.sum_comm (f := fun j p => c p * ∫ y, L p j y ∂β),
    Finset.sum_comm (f := fun j p => c p * ∫ y, R p j y ∂β)]
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ p, c p * (μ * (∑ j, ∫ y, L p j y ∂β) + (lam + μ) * (∑ j, ∫ y, R p j y ∂β)) := by
      exact Finset.sum_congr rfl fun p _ => by ring
    _ = -∑ k : I, eshelbyIsotropicEigenstress lam μ E i k *
          ∫ y in K, Space.deriv k (η : X₃ → ℝ) (e.symm y) := by
      simp_rw [hPair]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp [c, Pi.single_eq_same, neg_mul, Finset.sum_neg_distrib, β]
      · intro j _ hj
        refine Finset.sum_eq_zero fun k _ => ?_
        simp only [Pi.single_eq_of_ne hj.symm, zero_mul, mul_zero]
      · simp

end Coelestis.Elasticity
