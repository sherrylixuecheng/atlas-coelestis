import Coelestis.SoftMatter.FrankEnergyAssembly
import Mathlib.Geometry.Manifold.PartitionOfUnity
import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction
import PDE.Spaces.Sobolev.Boundary.Flux.GaussGreen.Scalar

/-!
# Frank saddle-splay boundary flux on a C¹ region (PS-15)

For a director field of class C² near the closure of a bounded open region
with C¹ graph boundary, the volume integral of the saddle-splay density
equals the outward flux of its current. The gradient is the actual Cartesian
derivative of the director. For a unit director and a transverse orthogonally
invariant quadratic density, this yields the integrated Frank energy with
three bulk terms and the saddle-splay surface term.

A smooth cutoff extends the director to a globally C² representative. Mixed
partial symmetry gives the pointwise divergence identity. PDEAtlas's
`SobolevSpace.Boundary.Flux.integral_fderiv_eq_normalFlux` uses codimension-one
Hausdorff surface measure and an outward unit normal independent of the choice of
boundary atlas. The graph hypothesis supplies that atlas via
`HasC1GraphBoundary.c1ExtensionAtlas`.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set
open scoped Manifold Topology
open SobolevSpace.Boundary SobolevSpace.Boundary.Geometry.SurfaceMeasure
open SobolevSpace.Trace.C1

namespace Coelestis.SoftMatter

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Actual Cartesian director gradient on Euclidean three-space. -/
noncomputable def frankRegionGradient (n : E → Fin 3 → ℝ) (x : E) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (fun y => n y i) x (EuclideanSpace.single j 1)

/-- The flux through the boundary with its intrinsic surface measure and outward orientation. -/
noncomputable def frankRegionFlux {Ω : Set E} (hOpen : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω) (hGraph : HasC1GraphBoundary Ω)
    (n : E → Fin 3 → ℝ) : ℝ :=
  letI := hGraph.c1ExtensionAtlas hOpen hBounded
  ∫ x, normalFlux (Ω := Ω)
    (fun y => WithLp.toLp 2 (frankSaddleSplayCurrent (n y) (frankRegionGradient n y))) x
    ∂surfaceMeasure Ω

private theorem frank_region_gradient_contDiff (n : E → Fin 3 → ℝ)
    (hn : ContDiff ℝ 2 n) (i j : Fin 3) :
    ContDiff ℝ 1 (fun x => frankRegionGradient n x i j) :=
  ((contDiff_pi.mp hn i).fderiv_right (by decide)).clm_apply contDiff_const

private theorem frank_region_current_contDiff (n : E → Fin 3 → ℝ)
    (hn : ContDiff ℝ 2 n) (j : Fin 3) :
    ContDiff ℝ 1 (fun x => frankSaddleSplayCurrent (n x) (frankRegionGradient n x) j) := by
  have hComponent (i : Fin 3) : ContDiff ℝ 1 (fun x => n x i) :=
    (contDiff_pi.mp hn i).of_le (by decide)
  unfold frankSaddleSplayCurrent
  exact ((hComponent j).mul (ContDiff.sum fun i _ =>
    frank_region_gradient_contDiff n hn i i)).sub (ContDiff.sum fun i _ =>
      (hComponent i).mul (frank_region_gradient_contDiff n hn j i))

private theorem frank_region_current_divergence (n : E → Fin 3 → ℝ)
    (hn : ContDiff ℝ 2 n) (x : E) :
    (∑ j : Fin 3, fderiv ℝ
      (fun y => frankSaddleSplayCurrent (n y) (frankRegionGradient n y) j)
      x (EuclideanSpace.single j 1)) = frankSaddleDensity (frankRegionGradient n x) := by
  let A := frankRegionGradient n
  let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  let F := fun j y => frankSaddleSplayCurrent (n y) (A y) j
  let B := fun i j k => fderiv ℝ (fun y => A y i j) x (e k)
  let path := fun j (t : ℝ) => x + t • e j
  have hComponent (i : Fin 3) : ContDiff ℝ 2 (fun y => n y i) := contDiff_pi.mp hn i
  have hMixed (i j k : Fin 3) : B i j k = B i k j := by
    have hDiff : DifferentiableAt ℝ (fderiv ℝ (fun y => n y i)) x :=
      ((hComponent i).fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x
    have hSecond (j k : Fin 3) :
        B i j k = fderiv ℝ (fderiv ℝ (fun y => n y i)) x (e k) (e j) := by
      simp [B, A, frankRegionGradient, e, fderiv_clm_apply hDiff (differentiableAt_const _)]
    rw [hSecond, hSecond]
    exact ((hComponent i).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hpath0 (j : Fin 3) : path j 0 = x := by simp [path]
  have hpath (j : Fin 3) : HasDerivAt (path j) (e j) 0 := by
    simpa only [one_smul, id_eq, path] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x)
  have hn' (i j : Fin 3) : HasDerivAt (fun t => n (path j t) i) (A x i j) 0 :=
    ((hComponent i).differentiable (by decide) x).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hpath j) (hpath0 j).symm
  have hA' (i j k : Fin 3) : HasDerivAt (fun t => A (path k t) i j) (B i j k) 0 :=
    ((frank_region_gradient_contDiff n hn i j).differentiable one_ne_zero
      x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hpath k) (hpath0 k).symm
  have hF' (j : Fin 3) : HasDerivAt (fun t => F j (path j t))
      (fderiv ℝ (F j) x (e j)) 0 :=
    ((frank_region_current_contDiff n hn j).differentiable one_ne_zero
      x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hpath j) (hpath0 j).symm
  have h := frank_saddleSplay_divergence (n x) (A x) B
    (fun j i t => n (path j t) i) (fun k i j t => A (path k t) i j)
    (by simp [hpath0]) (by simp [hpath0]) hn' hA' hMixed
  change (∑ j, deriv (fun t => F j (path j t)) 0) = _ at h
  simp_rw [(hF' _).deriv] at h
  simpa only [frankSaddleDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    mul_comm] using h

private theorem frank_saddleSplay_region_flux_global {Ω : Set E}
    (hOpen : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (hGraph : HasC1GraphBoundary Ω) (n : E → Fin 3 → ℝ) (hn : ContDiff ℝ 2 n) :
    (∫ x in Ω, frankSaddleDensity (frankRegionGradient n x)) =
      frankRegionFlux hOpen hBounded hGraph n := by
  let := hGraph.c1ExtensionAtlas hOpen hBounded
  let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  let F := fun j x => frankSaddleSplayCurrent (n x) (frankRegionGradient n x) j
  have hF (j : Fin 3) : ContDiff ℝ 1 (F j) := frank_region_current_contDiff n hn j
  have hDerivInt (j : Fin 3) : IntegrableOn (fun x => fderiv ℝ (F j) x (e j)) Ω :=
    (((hF j).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      |>.integrableOn_compact hBounded.isCompact_closure |>.mono_set subset_closure
  have hFluxInt (j : Fin 3) :
      Integrable (normalFlux (Ω := Ω) (fun x => F j x • e j)) (surfaceMeasure Ω) :=
    integrable_normalFlux ((hF j).continuous.smul continuous_const).continuousOn
  have hSum (x : E) : (∑ j, F j x • e j) = WithLp.toLp 2 (fun j => F j x) := by
    ext i
    simp [e]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  calc
    _ = ∫ x in Ω, ∑ j, fderiv ℝ (F j) x (e j) :=
      setIntegral_congr_fun hOpen.measurableSet (fun x _ => (frank_region_current_divergence n hn x).symm)
    _ = ∑ j, ∫ x in Ω, fderiv ℝ (F j) x (e j) :=
      integral_finsetSum _ (fun j _ => hDerivInt j)
    _ = ∑ j, ∫ x, normalFlux (Ω := Ω) (fun y => F j y • e j) x ∂surfaceMeasure Ω := by
      exact Finset.sum_congr rfl fun j _ =>
        SobolevSpace.Boundary.Flux.integral_fderiv_eq_normalFlux hGraph (hF j) (e j)
    _ = ∫ x, ∑ j, normalFlux (Ω := Ω) (fun y => F j y • e j) x ∂surfaceMeasure Ω :=
      (integral_finsetSum _ (fun j _ => hFluxInt j)).symm
    _ = _ := by
      have hFlux := normalFlux_sum (Ω := Ω) (fun j : Fin 3 => fun y => F j y • e j)
      rw [show (fun x => ∑ j, normalFlux (Ω := Ω) (fun y => F j y • e j) x) = _ from hFlux.symm]
      simp only [hSum, frankRegionFlux, F]

private theorem frank_region_global_representative {Ω U : Set E}
    (hU : IsOpen U) (hClosure : closure Ω ⊆ U)
    (n : E → Fin 3 → ℝ) (hn : ContDiffOn ℝ 2 n U) :
    ∃ g : E → Fin 3 → ℝ, ContDiff ℝ 2 g ∧
      ∀ x ∈ closure Ω, n =ᶠ[𝓝 x] g := by
  obtain ⟨V, hV, hΩV, hVU⟩ := normal_exists_closure_subset isClosed_closure hU hClosure
  obtain ⟨φ, hOne, hZero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, E)) (n := 2)
      isClosed_closure (t := closure V) (hΩV.trans (hV.subset_interior_closure))
  let g : E → Fin 3 → ℝ := fun x => φ x • n x
  have hφ : ContDiff ℝ 2 φ := contMDiff_iff_contDiff.mp φ.contMDiff
  refine ⟨g, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hφ.contDiffAt.smul (hn.contDiffAt (hU.mem_nhds hx))
    · have hg : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
          (show x ∉ closure V from fun h => hx (hVU h))] with y hy
        simp [g, hZero y hy]
      exact contDiffAt_const.congr_of_eventuallyEq hg
  · filter_upwards [hOne.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [g, hy]

private theorem frank_region_gradient_congr {n g : E → Fin 3 → ℝ} {x : E}
    (h : n =ᶠ[𝓝 x] g) : frankRegionGradient n x = frankRegionGradient g x := by
  ext i j
  have hi : (fun y => n y i) =ᶠ[𝓝 x] fun y => g y i :=
    h.mono fun _ heq => congrFun heq i
  unfold frankRegionGradient
  rw [hi.fderiv_eq]

private theorem frank_surfaceIntegral_congr {Ω : Set E} [C1ExtensionAtlas 3 Ω]
    {F G : E → E} (h : EqOn F G (frontier Ω)) :
    (∫ x, normalFlux (Ω := Ω) F x ∂surfaceMeasure Ω) =
      ∫ x, normalFlux (Ω := Ω) G x ∂surfaceMeasure Ω := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  rw [normalFlux_eq_inner _ hx, normalFlux_eq_inner _ hx, h hx]

set_option maxHeartbeats 450000 in
/-- The Frank saddle-splay density integrates to the oriented boundary flux on a bounded
open region with C¹ graph boundary. -/
theorem frank_saddleSplay_region_flux {Ω U : Set E}
    (hOpen : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (hGraph : HasC1GraphBoundary Ω) (hU : IsOpen U) (hClosure : closure Ω ⊆ U)
    (n : E → Fin 3 → ℝ) (hn : ContDiffOn ℝ 2 n U) :
    (∫ x in Ω, frankSaddleDensity (frankRegionGradient n x)) =
      frankRegionFlux hOpen hBounded hGraph n := by
  obtain ⟨g, hg, hEq⟩ := frank_region_global_representative hU hClosure n hn
  calc
    _ = ∫ x in Ω, frankSaddleDensity (frankRegionGradient g x) :=
      setIntegral_congr_fun hOpen.measurableSet fun x hx => by
        rw [frank_region_gradient_congr (hEq x (subset_closure hx))]
    _ = frankRegionFlux hOpen hBounded hGraph g :=
      frank_saddleSplay_region_flux_global hOpen hBounded hGraph g hg
    _ = _ := by
      let := hGraph.c1ExtensionAtlas hOpen hBounded
      apply frank_surfaceIntegral_congr
      intro x hx
      have hx' := frontier_subset_closure hx
      have hv : n x = g x := (hEq x hx').eq_of_nhds
      have hA := frank_region_gradient_congr (hEq x hx')
      simp only [hv, hA]

private theorem frank_region_unit_tangent {Ω U : Set E} (hOpen : IsOpen Ω)
    (hU : IsOpen U) (hClosure : closure Ω ⊆ U)
    (n : E → Fin 3 → ℝ) (hn : ContDiffOn ℝ 2 n U)
    (hUnit : ∀ x ∈ Ω, n x ⬝ᵥ n x = 1) {x : E} (hx : x ∈ Ω) :
    n x ᵥ* frankRegionGradient n x = 0 := by
  let d := fun i => fderiv ℝ (fun y => n y i) x
  have hnAt : ContDiffAt ℝ 2 n x := hn.contDiffAt (hU.mem_nhds (hClosure (subset_closure hx)))
  have hDeriv (i : Fin 3) : HasFDerivAt (fun y => n y i) (d i) x :=
    ((contDiffAt_pi.mp hnAt i).differentiableAt (by decide)).hasFDerivAt
  have hSum : HasFDerivAt (fun y => ∑ i, n y i * n y i)
      (∑ i, (n x i • d i + n x i • d i)) x :=
    HasFDerivAt.fun_sum fun i _ => (hDeriv i).mul (hDeriv i)
  have hConst : (fun y => ∑ i, n y i * n y i) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact hUnit y hy
  have hZero := (hasFDerivAt_const (1 : ℝ) x).unique (hSum.congr_of_eventuallyEq hConst.symm)
  funext j
  have hj := congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hZero
  simp only [zero_apply, sum_apply, add_apply, smul_apply, smul_eq_mul] at hj
  change 0 = ∑ i, (n x i * frankRegionGradient n x i j +
    n x i * frankRegionGradient n x i j) at hj
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  rw [Finset.sum_add_distrib] at hj
  linarith

/-- Integrated Frank energy on a bounded open region with C¹ graph boundary.
An aligned orthogonal frame field exists for the unit director. Every such frame gives the
same integral, with bulk coefficients K₁ = q.ss + q.xx, K₂ = q.tt + q.xx and K₃ = q.ee,
and flux coefficient −2 q.xx. -/
theorem frank_energy_region {Ω U : Set E}
    (hOpen : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (hGraph : HasC1GraphBoundary Ω) (hU : IsOpen U) (hClosure : closure Ω ⊆ U)
    (n : E → Fin 3 → ℝ) (hn : ContDiffOn ℝ 2 n U)
    (hUnit : ∀ x ∈ Ω, n x ⬝ᵥ n x = 1)
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q) :
    (∃ R : E → Matrix (Fin 3) (Fin 3) ℝ,
      ∀ x ∈ Ω, R x * (R x)ᵀ = 1 ∧ R x *ᵥ Pi.single 2 1 = n x) ∧
    ∀ R : E → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ x ∈ Ω, R x * (R x)ᵀ = 1 ∧ R x *ᵥ Pi.single 2 1 = n x) →
      (∫ x in Ω, frankAlignedDensity q ((R x)ᵀ * frankRegionGradient n x * R x)) =
        (∫ x in Ω, (q.ss + q.xx) * (frankRegionGradient n x).trace ^ 2 +
          (q.tt + q.xx) * frankTwistSq (n x) (frankRegionGradient n x) +
          q.ee * frankBendSq (n x) (frankRegionGradient n x)) -
        2 * q.xx * frankRegionFlux hOpen hBounded hGraph n := by
  classical
  have hExists (x : E) (hx : x ∈ Ω) := frank_director_frame_exists (n x) (hUnit x hx)
  refine ⟨⟨fun x => if hx : x ∈ Ω then Classical.choose (hExists x hx) else 1, ?_⟩, ?_⟩
  · intro x hx
    simpa only [dif_pos hx] using Classical.choose_spec (hExists x hx)
  intro R hFrame
  let A := frankRegionGradient n
  let bulk := fun v (B : Matrix (Fin 3) (Fin 3) ℝ) => (q.ss + q.xx) * B.trace ^ 2 +
    (q.tt + q.xx) * frankTwistSq v B + q.ee * frankBendSq v B
  have hPoint (x : E) (hx : x ∈ Ω) :
      frankAlignedDensity q ((R x)ᵀ * A x * R x) =
        bulk (n x) (A x) - 2 * q.xx * frankSaddleDensity (A x) :=
    frank_orthogonal_classification_in_frame (R x) (A x) (n x)
      (hFrame x hx).1 (hFrame x hx).2
      (frank_region_unit_tangent hOpen hU hClosure n hn hUnit hx) q hInvariant
  obtain ⟨g, hg, hEq⟩ := frank_region_global_representative hU hClosure n hn
  have hGradient : Continuous (frankRegionGradient g) := by
    exact continuous_matrix fun i j => (frank_region_gradient_contDiff g hg i j).continuous
  have hSaddle : Continuous (fun x => frankSaddleDensity (frankRegionGradient g x)) := by
    unfold frankSaddleDensity
    fun_prop
  have hBulk : Continuous (fun x => bulk (g x) (frankRegionGradient g x)) := by
    have hg' := hg.continuous
    unfold bulk frankTwistSq frankBendSq
    fun_prop
  have hEqGrad (x : E) (hx : x ∈ Ω) : A x = frankRegionGradient g x :=
    frank_region_gradient_congr (hEq x (subset_closure hx))
  have hIntSaddle : IntegrableOn (fun x => frankSaddleDensity (A x)) Ω :=
    ((hSaddle.continuousOn.integrableOn_compact hBounded.isCompact_closure).mono_set
      subset_closure).congr_fun (fun x hx => by rw [hEqGrad x hx]) hOpen.measurableSet
  have hIntBulk : IntegrableOn (fun x => bulk (n x) (A x)) Ω :=
    ((hBulk.continuousOn.integrableOn_compact hBounded.isCompact_closure).mono_set
      subset_closure).congr_fun (fun x hx => by
        rw [hEqGrad x hx, (hEq x (subset_closure hx)).eq_of_nhds]) hOpen.measurableSet
  change (∫ x in Ω, frankAlignedDensity q ((R x)ᵀ * A x * R x)) =
    (∫ x in Ω, bulk (n x) (A x)) - 2 * q.xx * _
  rw [setIntegral_congr_fun hOpen.measurableSet hPoint,
    integral_sub hIntBulk (hIntSaddle.const_mul (2 * q.xx)), integral_const_mul]
  rw [show A = frankRegionGradient n from rfl,
    frank_saddleSplay_region_flux hOpen hBounded hGraph hU hClosure n hn]

end Coelestis.SoftMatter
