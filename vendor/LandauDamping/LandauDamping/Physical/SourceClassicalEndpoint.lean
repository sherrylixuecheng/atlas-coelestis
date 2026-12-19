import LandauDamping.Physical.SourceClassicalRegularity
import LandauDamping.Physical.SourceEndpointDerivativeContinuity
import LandauDamping.Limit.EpsilonLimit.JointRegularity
import AnalysisBase.Analysis.ContDiffClosure
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Right-endpoint regularity for the physical solution -/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Geometry PeriodicSynthesis Set Filter
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-- Spatial derivative of the full physical solution, with time frozen. -/
def EpsilonLimitEquationSetup.classicalSolutionSpaceFDeriv {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  let px := ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))
  let pv := ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))
  (fourierModeNormalization d : ℂ)⁻¹ •
    ((profileReconstructionFDeriv (D.toEpsilonLimitSetup.f0 0) ((0 : X d), p.2.2)).comp
        ((0 : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] X d).prod pv) +
      (profileReconstructionFDeriv (D.toEpsilonLimitSetup.limitCoeffRep p.1)
        (p.2.1 - p.1 • euclideanToX p.2.2, p.2.2)).comp
        ((px - p.1 • ((euclideanToXL d).comp pv)).prod pv))

/-- The named spatial operator is the derivative of the physical solution at frozen time. -/
theorem EpsilonLimitEquationSetup.hasFDerivAt_classicalSolution_space
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) D.toEpsilonLimitSetup.T)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) =>
      D.classicalSolution t q.1 q.2)
      (D.classicalSolutionSpaceFDeriv (t, x, v)) (x, v) := by
  let px := ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))
  let pv := ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))
  have he := D.hasMixedGevreyDecay_f0.hasFDerivAt_profileReconstruction
    ((0 : X d), v)
  have hemap : HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) =>
      ((0 : X d), q.2)) ((0 : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] X d).prod pv)
      (x, v) := by
    fun_prop
  have hp := (D.toEpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep ht)
    |>.hasFDerivAt_profileReconstruction (x - t • euclideanToX v, v)
  have hpmap : HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) =>
      (q.1 - t • euclideanToXL d q.2, q.2)) ((px - t • ((euclideanToXL d).comp pv)).prod pv)
      (x, v) := by
    fun_prop
  change HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) =>
      (fourierModeNormalization d : ℂ)⁻¹ *
        (profileReconstruction (D.toEpsilonLimitSetup.f0 0) (0 : X d) q.2 +
          profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep t)
            (q.1 - t • euclideanToX q.2) q.2)) _ (x, v)
  simpa only [EpsilonLimitEquationSetup.classicalSolutionSpaceFDeriv, px, pv,
    euclideanToXL_apply, Pi.smul_def, Pi.add_def, smul_eq_mul, Function.comp_apply] using!
    ((he.comp (x, v) hemap).add (hp.comp (x, v) hpmap)).const_smul
      ((fourierModeNormalization d : ℂ)⁻¹)

/-- The time derivative forced by the physical Vlasov equation from the spatial derivative. -/
def EpsilonLimitEquationSetup.physicalEndpointTimeDeriv {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) : ℂ :=
  -D.classicalSolutionSpaceFDeriv p
      (euclideanToX p.2.2, (0 : EuclideanSpace ℝ (Fin d))) -
    ∑ j : Fin d,
      physicalField D.toEpsilonLimitSetup.W (D.toEpsilonLimitSetup.limitCoeffRep p.1)
          p.1 p.2.1 j *
        D.classicalSolutionSpaceFDeriv p
          ((0 : X d), EuclideanSpace.single j (1 : ℝ))

/-- Candidate full derivative at the forward endpoint, formed only from spatial derivatives and
the physical field. -/
def EpsilonLimitEquationSetup.physicalEndpointFDeriv {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    (ℝ × X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ (X d × EuclideanSpace ℝ (Fin d))).smulRight
      (D.physicalEndpointTimeDeriv p) +
    (D.classicalSolutionSpaceFDeriv p).comp ((posProj d).prod (velProj d))

theorem EpsilonLimitEquationSetup.classicalSolution_eq_endpointFormula
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) :
    D.classicalSolution p.1 p.2.1 p.2.2 =
      (fourierModeNormalization d : ℂ)⁻¹ *
        (profileReconstruction (D.toEpsilonLimitSetup.f0 0) (0 : X d) p.2.2 +
          profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep p.1)
            (p.2.1 - p.1 • euclideanToX p.2.2) p.2.2) := rfl

/-- The profile term in the closed-slab solution formula is continuous after the free-transport
pullback. -/
theorem EpsilonLimitEquationSetup.continuousOn_endpointProfileTerm
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P) :
    ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep p.1)
        (p.2.1 - p.1 • euclideanToX p.2.2) p.2.2)
      (Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  let S := Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
    (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))
  have hmap : ContinuousOn (freeTransportMap d) S := by
    change ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      (p.1, p.2.1 - p.1 • euclideanToXL d p.2.2, p.2.2)) S
    fun_prop
  have h := D.toEpsilonLimitSetup.continuousOn_classicalReconstruction.comp hmap
    (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  simpa only [EpsilonLimitSetup.classicalReconstruction, freeTransportMap,
    euclideanToXL_apply, Function.comp_def] using! h

set_option maxHeartbeats 400000 in
-- The proof elaborates several operator-valued compositions at once.
/-- The spatial derivative of the physical solution is continuous through the time endpoints. -/
theorem EpsilonLimitEquationSetup.continuousOn_classicalSolutionSpaceFDeriv
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P) :
    ContinuousOn D.classicalSolutionSpaceFDeriv
      (Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  let S := Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
    (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))
  let A := fun q : X d × EuclideanSpace ℝ (Fin d) =>
    profileReconstructionFDeriv (D.toEpsilonLimitSetup.f0 0) q
  let B := fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      profileReconstructionFDeriv (D.toEpsilonLimitSetup.limitCoeffRep p.1)
        (p.2.1 - p.1 • euclideanToX p.2.2, p.2.2)
  have hA : Continuous A :=
    D.hasMixedGevreyDecay_f0.continuous_profileReconstructionFDeriv
  have hB : ContinuousOn B S := by
    have hmap : ContinuousOn (freeTransportMap d) S := by
      change ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        (p.1, p.2.1 - p.1 • euclideanToXL d p.2.2, p.2.2)) S
      fun_prop
    have hbase := D.toEpsilonLimitSetup.continuousOn_classicalReconstructionFDeriv
    have hcomp := hbase.comp hmap (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    simpa only [B, freeTransportMap, euclideanToXL_apply, Function.comp_def] using! hcomp
  have h := continuousOn_endpointSpaceDerivativeFormula A B hA hB
    (fourierModeNormalization d : ℂ)⁻¹
  simpa only [classicalSolutionSpaceFDeriv, endpointSpaceDerivativeFormula, A, B] using! h

set_option maxHeartbeats 400000 in
-- Operator-valued finite sums make elaboration of the bundled continuity statement expensive.
/-- The physical PDE candidate for the full derivative is continuous on the closed slab. -/
theorem EpsilonLimitEquationSetup.continuousOn_physicalEndpointFDeriv
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    (hT : 0 < D.toEpsilonLimitSetup.T) :
    ContinuousOn D.physicalEndpointFDeriv
      (Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  let S := Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
    (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))
  have hL : ContinuousOn D.classicalSolutionSpaceFDeriv S :=
    D.continuousOn_classicalSolutionSpaceFDeriv
  let u := fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
    (euclideanToX p.2.2, (0 : EuclideanSpace ℝ (Fin d)))
  let z := fun j : Fin d =>
    ((0 : X d), EuclideanSpace.single j (1 : ℝ))
  let E := fun j : Fin d => fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
    physicalField D.toEpsilonLimitSetup.W
      (D.toEpsilonLimitSetup.limitCoeffRep p.1) p.1 p.2.1 j
  have hu : ContinuousOn u S := by
    change ContinuousOn (fun p => (euclideanToXL d p.2.2,
      (0 : EuclideanSpace ℝ (Fin d)))) S
    fun_prop
  have hE (j : Fin d) : ContinuousOn (E j) S := by
    have htx : Continuous (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        (p.1, p.2.1)) := continuous_fst.prodMk continuous_snd.fst
    have hj := (D.continuousOn_physicalField_closed hT j).comp htx.continuousOn
      (fun (p : ℝ × X d × EuclideanSpace ℝ (Fin d)) (hp : p ∈ S) =>
        ⟨hp.1, Set.mem_univ _⟩)
    simpa only [E, Function.comp_def] using! hj
  have h := continuousOn_endpointFullDerivativeFormula
    D.classicalSolutionSpaceFDeriv u z E hL hu hE
  simpa only [physicalEndpointFDeriv, physicalEndpointTimeDeriv, u, z, E] using! h

set_option maxHeartbeats 400000 in
-- The proof compares two bundled derivatives by uniqueness and linear decomposition.
/-- On positive times the derivative supplied by the physical equation agrees with the
already constructed joint derivative. -/
theorem EpsilonLimitEquationSetup.physicalEndpointFDeriv_eq_classicalSolutionFDeriv
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) D.toEpsilonLimitSetup.T)
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    D.physicalEndpointFDeriv (t, x, v) = D.classicalSolutionFDeriv (t, x, v) := by
  let iSpace : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
    (0 : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))).prod
        (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))))
  have hfull := D.hasFDerivAt_classicalSolution (p := (t, x, v)) ht
  have hinsert : HasFDerivAt
      (fun q : X d × EuclideanSpace ℝ (Fin d) =>
        ((t, q.1, q.2) : ℝ × X d × EuclideanSpace ℝ (Fin d))) iSpace (x, v) := by
    fun_prop
  have hrestricted := hfull.comp (x, v) hinsert
  have hspace := D.hasFDerivAt_classicalSolution_space
    (Set.Ioo_subset_Icc_self ht) x v
  have hspaceEq : D.classicalSolutionSpaceFDeriv (t, x, v) =
      (D.classicalSolutionFDeriv (t, x, v)).comp iSpace :=
    hspace.unique hrestricted
  have hspace_apply (q : X d × EuclideanSpace ℝ (Fin d)) :
      D.classicalSolutionSpaceFDeriv (t, x, v) q =
        D.classicalSolutionFDeriv (t, x, v) ((0 : ℝ), q.1, q.2) := by
    rw [hspaceEq]
    rfl
  have hvlasov := D.vlasov_everywhere ht x v hfull
  have htime : D.physicalEndpointTimeDeriv (t, x, v) =
      D.classicalSolutionFDeriv (t, x, v)
        ((1 : ℝ), (0 : X d), (0 : EuclideanSpace ℝ (Fin d))) := by
    rw [EpsilonLimitEquationSetup.physicalEndpointTimeDeriv,
      hspace_apply (euclideanToX v, (0 : EuclideanSpace ℝ (Fin d)))]
    simp_rw [hspace_apply]
    have hadd : D.classicalSolutionFDeriv (t, x, v)
        ((1 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d))) =
      D.classicalSolutionFDeriv (t, x, v)
          ((1 : ℝ), (0 : X d), (0 : EuclideanSpace ℝ (Fin d))) +
        D.classicalSolutionFDeriv (t, x, v)
          ((0 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d))) := by
      simpa using (map_add (D.classicalSolutionFDeriv (t, x, v))
        ((1 : ℝ), (0 : X d), (0 : EuclideanSpace ℝ (Fin d)))
        ((0 : ℝ), euclideanToX v, (0 : EuclideanSpace ℝ (Fin d))))
    rw [hadd] at hvlasov
    linear_combination -hvlasov
  apply ContinuousLinearMap.ext
  intro q
  change q.1 • D.physicalEndpointTimeDeriv (t, x, v) +
      D.classicalSolutionSpaceFDeriv (t, x, v) q.2 =
    D.classicalSolutionFDeriv (t, x, v) q
  rw [htime, hspace_apply]
  rw [← map_smul, ← map_add]
  congr
  rcases q with ⟨qt, qx, qv⟩
  simp

set_option maxHeartbeats 400000 in
-- The direct closed-slab reconstruction continuity expands two joint Fourier syntheses.
/-- The physical solution itself is continuous on the closed horizon slab. -/
theorem EpsilonLimitEquationSetup.continuousOn_classicalSolution_closed
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P) :
    ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      D.classicalSolution p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  let S := Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
    (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))
  let A := fun q : X d × EuclideanSpace ℝ (Fin d) =>
    profileReconstruction (D.toEpsilonLimitSetup.f0 0) q.1 q.2
  let B := fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
    profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep p.1)
      (p.2.1 - p.1 • euclideanToX p.2.2) p.2.2
  have hA : Continuous A :=
    D.hasMixedGevreyDecay_f0.contDiff_one_profileReconstruction.continuous
  have hB' : ContinuousOn B S := by
    simpa only [B] using D.continuousOn_endpointProfileTerm
  have h := continuousOn_endpointSolutionFormula A B hA hB'
    (fourierModeNormalization d : ℂ)⁻¹
  exact h.congr fun p _ => by
    simpa only [A, B] using D.classicalSolution_eq_endpointFormula p

set_option maxHeartbeats 400000 in
-- Closure elaborates the derivative extension over a nested product slab.
/-- The physical solution is jointly `C¹` through the right-time endpoint, with the derivative at
the boundary supplied by the physical Vlasov equation. -/
theorem EpsilonLimitEquationSetup.contDiffOn_one_classicalSolution_closed
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    (hT : 0 < D.toEpsilonLimitSetup.T) :
    ContDiffOn ℝ 1 (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      D.classicalSolution p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  let s := Ioo (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
    (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))
  have hsopen : IsOpen s := isOpen_Ioo.prod isOpen_univ
  have hsconv : Convex ℝ s := (convex_Ioo 0 D.toEpsilonLimitSetup.T).prod convex_univ
  have hclosure : closure s = Icc (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
      (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))) := by
    simp only [s, closure_prod_eq, closure_Ioo hT.ne, closure_univ]
  have hud : UniqueDiffOn ℝ (closure s) := by
    rw [hclosure]
    apply uniqueDiffOn_convex
      ((convex_Icc (0 : ℝ) D.toEpsilonLimitSetup.T).prod convex_univ)
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact (nonempty_Ioo.mpr hT).prod Set.univ_nonempty
  have hderiv : ∀ p ∈ s, HasFDerivAt
      (fun q : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        D.classicalSolution q.1 q.2.1 q.2.2)
      (D.physicalEndpointFDeriv p) p := by
    intro p hp
    rw [D.physicalEndpointFDeriv_eq_classicalSolutionFDeriv hp.1 p.2.1 p.2.2]
    exact D.hasFDerivAt_classicalSolution hp.1
  have hclosed := Analysis.contDiffOn_one_closure_of_continuous_derivative
    (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      D.classicalSolution p.1 p.2.1 p.2.2)
    D.physicalEndpointFDeriv hsopen hsconv hud
    (by simpa only [hclosure] using D.continuousOn_classicalSolution_closed)
    (by simpa only [hclosure] using D.continuousOn_physicalEndpointFDeriv hT)
    hderiv
  simpa only [hclosure] using hclosed

/-- Forward-time endpoint form: the constructed physical solution is `C¹` on every half-open
subslab of its horizon. -/
theorem EpsilonLimitEquationSetup.contDiffOn_one_classicalSolution_Ico
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    (hT : 0 < D.toEpsilonLimitSetup.T) :
    ContDiffOn ℝ 1 (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      D.classicalSolution p.1 p.2.1 p.2.2)
      (Ico (0 : ℝ) D.toEpsilonLimitSetup.T ×ˢ
        (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
  (D.contDiffOn_one_classicalSolution_closed hT).mono
    (Set.prod_mono Ico_subset_Icc_self Subset.rfl)

end

end LandauDamping.Limit
