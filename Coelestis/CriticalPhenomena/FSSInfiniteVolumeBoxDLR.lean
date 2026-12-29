import Coelestis.CriticalPhenomena.FSSInfiniteVolumeLimit
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolume
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolumeBox
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# CP-18 · DLR equation in every finite volume for the infinite-volume O(N) limit

**Theory.** Fröhlich–Simon–Spencer (1976) construct the infinite-volume O(N) state as a limit of
periodic Gibbs states. A Gibbs (DLR) state of the nearest-neighbour model satisfies, for every
finite volume `Λ ⊂ ℤ^d` and every bounded measurable observable `F`, the DLR equation
`∫ F dμ = ∫ γ_Λ F dμ`, where `γ_Λ` is the Gibbs specification in `Λ` with boundary condition
outside `Λ`. This file proves that every weak limit of the periodically extended torus states
satisfies these equations. It extends the single-site equation of CP-18.8–CP-18.9 to all finite
volumes and to bounded measurable observables.

**Setting and assumptions.** As in `FSSInfiniteVolumeLimit`: a single-spin space `S` with a
finite nonzero a priori measure `μ₀`, a measurable spin map `σ : S → ℝ^N` with values on the unit
sphere (`hUnit`), the nearest-neighbour torus coupling `fssUniTorusCoupling β` with `β ≥ 0`. The
specification `fssIVBoxKernel μ₀ σ β Λ` (in `CoelestisShared/CriticalPhenomena/FSSInfiniteVolumeBox`)
uses the bond energy `fssIVBoxEnergy β Λ`, i.e. `(β/2)` times the sum of `|η_u - η_v|²` over the
nearest-neighbour bonds meeting `Λ`, and the product a priori measure `fssIVBoxPrior μ₀ σ Λ`.
The limit hypothesis is the same as in CP-18.9: weak convergence along a strictly monotone
subsequence of sides `2 φ(n) + 4`; no other property of the limit is used.

**Results.**
* `fssIVTorusGibbs_boxDLR` (CP-18.12): on the torus, `E_L[f ∘ ext] = E_L[(γ_Λ f) ∘ ext]` for a
  bounded continuous `f` depending only on the sites in `Δ`, when reduction mod `L` is injective
  on `Δ` together with `Λ` and its neighbours.
* `fssIVLimit_boxDLR` (CP-18.13): every weak limit satisfies `∫ f dμ = ∫ γ_Λ f dμ` for every
  finite `Λ` and every local bounded continuous `f`.
* `fssIVLimit_boxDLR_measurable` (CP-18.14): the same for every bounded measurable `F`.

**Proof sketch.** On the torus the Gibbs density factorises as `e^{-H_Λ} · e^{-(rest)}`, where
the rest does not depend on the spins at the image of `Λ`; integrating out those spins
(`lintegral_eq_of_lmarginal_eq`) and transporting the product measure on the image of `Λ` to
`fssIVBoxPrior` gives the identity. The limit passes because `γ_Λ f` is again bounded,
continuous and local. For bounded measurable `F`, the measure
`ν = ((μ ⊗ ν^Λ) with density e^{-H_Λ}/Z_Λ).map (updateFinset · Λ ·)` satisfies
`∫ F dν = ∫ γ_Λ F dμ`; by the continuous case its finite-dimensional marginals agree with those
of `μ` (bounded continuous functions determine finite Borel measures), so `ν = μ` by the
π-system of measurable cylinders.

**Not covered.** The DLR property of the symmetry-broken state `μ(·|A)` of CP-18.11 and the
independence of the subsequence.

Catalogue: CP-18.12–CP-18.14.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

/-! ### The neighbourhood of a finite volume -/

private theorem fssBox_subset_nbhd (Λ : Finset (Fin d → ℤ)) : Λ ⊆ fssIVBoxNbhd Λ :=
  fun x hx => Finset.mem_biUnion.mpr ⟨x, hx, fssIV_mem_nbhd.mpr fun i => by simp⟩

private theorem fssBox_add_single_mem {Λ : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ Λ)
    (i : Fin d) : x + Pi.single i 1 ∈ fssIVBoxNbhd Λ :=
  Finset.mem_biUnion.mpr ⟨x, hx, fssIV_mem_nbhd.mpr fun j => by
    simpa using fssIV_single_abs_le i j⟩

private theorem fssBox_sub_single_mem {Λ : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ Λ)
    (i : Fin d) : x - Pi.single i 1 ∈ fssIVBoxNbhd Λ :=
  Finset.mem_biUnion.mpr ⟨x, hx, fssIV_mem_nbhd.mpr fun j => by
    simpa [abs_neg] using fssIV_single_abs_le i j⟩

private theorem fssBox_torusCoupling_symm (β : ℝ) (u v : Fin d → ZMod L) :
    fssUniTorusCoupling β u v = fssUniTorusCoupling β v u := by
  unfold fssUniTorusCoupling
  simp only [or_comm]

private theorem fssBox_latticeCoupling_symm (β : ℝ) (u v : Fin d → ℤ) :
    fssIVLatticeCoupling β u v = fssIVLatticeCoupling β v u := by
  unfold fssIVLatticeCoupling
  simp only [or_comm]

/-- For a bond with one end in `Λ` and the other in its neighbourhood, the torus coupling of the
periodic images is the lattice coupling. -/
private theorem fssBox_coupling_left (β : ℝ) {Λ : Finset (Fin d → ℤ)}
    (hinj : Set.InjOn (fssIVTorusSite L) (fssIVBoxNbhd Λ : Set (Fin d → ℤ)))
    {u v : Fin d → ℤ} (hu : u ∈ Λ) (hv : v ∈ fssIVBoxNbhd Λ) :
    fssUniTorusCoupling β (fssIVTorusSite L u) (fssIVTorusSite L v) =
      fssIVLatticeCoupling β u v := by
  have key1 : ∀ i : Fin d, fssIVTorusSite L v - fssIVTorusSite L u = Pi.single i 1 ↔
      v - u = Pi.single i 1 := by
    intro i
    constructor
    · intro h
      have hs : fssIVTorusSite L v = fssIVTorusSite L (u + Pi.single i 1) := by
        rw [fssIV_site_add, fssIV_site_single, ← h]; abel
      rw [hinj hv (fssBox_add_single_mem hu i) hs]; abel
    · intro h
      rw [← fssIV_site_sub, h, fssIV_site_single]
  have key2 : ∀ i : Fin d, fssIVTorusSite L u - fssIVTorusSite L v = Pi.single i 1 ↔
      u - v = Pi.single i 1 := by
    intro i
    constructor
    · intro h
      have hs : fssIVTorusSite L v = fssIVTorusSite L (u - Pi.single i 1) := by
        rw [fssIV_site_sub, fssIV_site_single, ← h]; abel
      rw [hinj hv (fssBox_sub_single_mem hu i) hs]; abel
    · intro h
      rw [← fssIV_site_sub, h, fssIV_site_single]
  unfold fssUniTorusCoupling fssIVLatticeCoupling
  have hiff : (∃ i, fssIVTorusSite L v - fssIVTorusSite L u = Pi.single i 1 ∨
      fssIVTorusSite L u - fssIVTorusSite L v = Pi.single i 1) ↔
      (∃ i, v - u = Pi.single i 1 ∨ u - v = Pi.single i 1) := by
    simp only [key1, key2]
  by_cases h : ∃ i, v - u = Pi.single i 1 ∨ u - v = Pi.single i 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- The torus energy of the bonds meeting the image of `Λ` is four times the lattice energy
`H_Λ` of the extended configuration. -/
private theorem fssBox_torus_sum [NeZero L] {N : ℕ} {S : Type*}
    {σ : S → Fin N → ℝ} (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) (β : ℝ) (Λ : Finset (Fin d → ℤ))
    (hinj : Set.InjOn (fssIVTorusSite L) (fssIVBoxNbhd Λ : Set (Fin d → ℤ)))
    (ω : (Fin d → ZMod L) → S) :
    (∑ u, ∑ v, if u ∈ Λ.image (fssIVTorusSite L) ∨ v ∈ Λ.image (fssIVTorusSite L) then
        fssUniTorusCoupling β u v * ∑ k, (σ (ω u) k - σ (ω v) k) ^ 2 else 0) =
      4 * fssIVBoxEnergy β Λ (fssIVExtend σ ω) := by
  have hcv : ∀ s j, (fssIVClamp (σ s j) : ℝ) = σ s j :=
    fun s j => fssIV_clamp_val (fssIV_abs_le_one hUnit s j)
  set T := Λ.image (fssIVTorusSite L) with hT
  set I := (fssIVBoxNbhd Λ).image (fssIVTorusSite L) with hI
  have hTI : T ⊆ I := Finset.image_subset_image (fssBox_subset_nbhd Λ)
  have hnb : ∀ u ∈ T, ∀ v, fssUniTorusCoupling β u v ≠ 0 → v ∈ I := by
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    unfold fssUniTorusCoupling at hv
    by_cases h : ∃ i, v - fssIVTorusSite L x = Pi.single i 1 ∨
        fssIVTorusSite L x - v = Pi.single i 1
    · obtain ⟨i, hi | hi⟩ := h
      · refine Finset.mem_image.mpr ⟨x + Pi.single i 1, fssBox_add_single_mem hx i, ?_⟩
        rw [fssIV_site_add, fssIV_site_single, ← hi]; abel
      · refine Finset.mem_image.mpr ⟨x - Pi.single i 1, fssBox_sub_single_mem hx i, ?_⟩
        rw [fssIV_site_sub, fssIV_site_single, ← hi]; abel
    · exact absurd (ite_eq_right h) hv
  let F : (Fin d → ZMod L) → (Fin d → ZMod L) → ℝ := fun u v =>
    if u ∈ T ∨ v ∈ T then fssUniTorusCoupling β u v * ∑ k, (σ (ω u) k - σ (ω v) k) ^ 2 else 0
  have hF : ∀ u v, u ∉ I ∨ v ∉ I → F u v = 0 := by
    intro u v huv
    simp only [F]
    split_ifs with h
    · rcases h with hu | hv
      · have hv' : v ∉ I := huv.resolve_left (not_not.mpr (hTI hu))
        by_contra hne
        exact hv' (hnb u hu v (left_ne_zero_of_mul hne))
      · have hu' : u ∉ I := huv.resolve_right (not_not.mpr (hTI hv))
        by_contra hne
        exact hu' (hnb v hv u (by
          rw [fssBox_torusCoupling_symm]; exact left_ne_zero_of_mul hne))
    · rfl
  have h1 : ∀ u, ∑ v, F u v = ∑ v ∈ I, F u v := fun u =>
    (Finset.sum_subset (Finset.subset_univ I) fun v _ hv => hF u v (Or.inr hv)).symm
  have h2 : ∑ u, ∑ v ∈ I, F u v = ∑ u ∈ I, ∑ v ∈ I, F u v :=
    (Finset.sum_subset (Finset.subset_univ I) fun u _ hu =>
      Finset.sum_eq_zero fun v _ => hF u v (Or.inl hu)).symm
  have hmem : ∀ w ∈ fssIVBoxNbhd Λ, fssIVTorusSite L w ∈ T ↔ w ∈ Λ := by
    intro w hw
    constructor
    · intro h
      obtain ⟨y, hy, hyw⟩ := Finset.mem_image.mp h
      rw [← hinj (fssBox_subset_nbhd Λ hy) hw hyw]
      exact hy
    · exact fun h => Finset.mem_image_of_mem _ h
  show ∑ u, ∑ v, F u v = _
  rw [Finset.sum_congr rfl fun u _ => h1 u, h2, hI, Finset.sum_image hinj]
  unfold fssIVBoxEnergy
  rw [show ∀ X : ℝ, 4 * (1 / 4 * X) = X from fun X => by ring]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hiff : (fssIVTorusSite L u ∈ T ∨ fssIVTorusSite L v ∈ T) ↔ (u ∈ Λ ∨ v ∈ Λ) := by
    rw [hmem u hu, hmem v hv]
  simp only [F]
  by_cases h : u ∈ Λ ∨ v ∈ Λ
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    have hJ : fssUniTorusCoupling β (fssIVTorusSite L u) (fssIVTorusSite L v) =
        fssIVLatticeCoupling β u v := by
      rcases h with hu' | hv'
      · exact fssBox_coupling_left β hinj hu' hv
      · rw [fssBox_torusCoupling_symm, fssBox_latticeCoupling_symm]
        exact fssBox_coupling_left β hinj hv' hu
    rw [hJ]
    simp only [fssIVExtend, hcv]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-! ### The specification in `Λ`: continuity, positivity, locality -/

private theorem fssBox_energy_congr {N : ℕ} (β : ℝ) (Λ : Finset (Fin d → ℤ))
    {η η' : fssIVConfig d N} (h : ∀ z ∈ fssIVBoxNbhd Λ, η z = η' z) :
    fssIVBoxEnergy β Λ η = fssIVBoxEnergy β Λ η' := by
  unfold fssIVBoxEnergy
  congr 1
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  rw [h u hu, h v hv]

theorem fssBox_energy_continuous {N : ℕ} (β : ℝ) (Λ : Finset (Fin d → ℤ)) :
    Continuous (fssIVBoxEnergy (N := N) β Λ) := by
  have hcoord : ∀ u k, Continuous fun η : fssIVConfig d N => (η u k : ℝ) := fun u k =>
    continuous_subtypeVal.comp ((continuous_apply k).comp (continuous_apply u))
  have hterm : ∀ u v, Continuous fun η : fssIVConfig d N =>
      if u ∈ Λ ∨ v ∈ Λ then
        fssIVLatticeCoupling β u v * ∑ k, ((η u k : ℝ) - (η v k : ℝ)) ^ 2
      else 0 := by
    intro u v
    have hsum : Continuous fun η : fssIVConfig d N => ∑ k, ((η u k : ℝ) - (η v k : ℝ)) ^ 2 :=
      continuous_finsetSum _ fun k _ => ((hcoord u k).sub (hcoord v k)).pow 2
    exact continuous_if_const _ (fun _ => continuous_const.mul hsum) (fun _ => continuous_const)
  unfold fssIVBoxEnergy
  exact continuous_const.mul
    (continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => hterm u v)

theorem fssBox_continuous_update {N : ℕ} (Λ : Finset (Fin d → ℤ)) :
    Continuous fun q : fssIVConfig d N × ((z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1) =>
      Function.updateFinset q.1 Λ q.2 := by
  refine continuous_pi fun z => ?_
  by_cases hz : z ∈ Λ
  · simp only [Function.updateFinset, dite_eq_left hz]
    exact (continuous_apply _).comp continuous_snd
  · simp only [Function.updateFinset, dite_eq_right hz]
    exact (continuous_apply z).comp continuous_fst

theorem fssBox_prior_finite {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ) (Λ : Finset (Fin d → ℤ)) :
    IsFiniteMeasure (fssIVBoxPrior μ₀ σ Λ) := by
  have := fssIV_singleSite_finite μ₀ σ
  unfold fssIVBoxPrior
  infer_instance

private theorem fssBox_prior_neZero {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (Λ : Finset (Fin d → ℤ)) : NeZero (fssIVBoxPrior μ₀ σ Λ) := by
  have := fssIV_singleSite_finite μ₀ σ
  have hne : fssIVSingleSite μ₀ σ Set.univ ≠ 0 := fun h0 => by
    rw [fssIVSingleSite, Measure.map_apply (fssIV_measurable_clampSpin hσm)
      MeasurableSet.univ, Set.preimage_univ] at h0
    exact NeZero.ne μ₀ (Measure.measure_univ_eq_zero.mp h0)
  refine ⟨fun h0 => ?_⟩
  have h1 : fssIVBoxPrior μ₀ σ Λ Set.univ = 0 := by simp [h0]
  rw [fssIVBoxPrior, Measure.pi_univ] at h1
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hne) h1

theorem fssBox_prior_integrable {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ) (Λ : Finset (Fin d → ℤ))
    {g : ((z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1) → ℝ} (hg : Continuous g) :
    Integrable g (fssIVBoxPrior μ₀ σ Λ) := by
  have := fssBox_prior_finite μ₀ σ Λ
  exact (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩).integrable (μ := fssIVBoxPrior μ₀ σ Λ)

theorem fssBox_den_pos {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (β : ℝ) (Λ : Finset (Fin d → ℤ)) (η : fssIVConfig d N) :
    0 < ∫ b, Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b))
      ∂fssIVBoxPrior μ₀ σ Λ := by
  have := fssBox_prior_neZero μ₀ hσm Λ
  refine integral_exp_pos (fssBox_prior_integrable μ₀ σ Λ ?_)
  exact Real.continuous_exp.comp ((fssBox_energy_continuous β Λ).comp
    ((fssBox_continuous_update Λ).comp (continuous_const.prodMk continuous_id))).neg

/-- The partition function `Z_Λ(η)` is continuous in the boundary condition. -/
theorem fssBox_den_continuous {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] (σ : S → Fin N → ℝ) (β : ℝ)
    (Λ : Finset (Fin d → ℤ)) :
    Continuous fun η : fssIVConfig d N =>
      ∫ b, Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)) ∂fssIVBoxPrior μ₀ σ Λ := by
  have := fssBox_prior_finite μ₀ σ Λ
  have h := continuous_parametric_integral_of_continuous (μ := fssIVBoxPrior μ₀ σ Λ)
    (f := fun η b => Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)))
    (Real.continuous_exp.comp
      ((fssBox_energy_continuous β Λ).comp (fssBox_continuous_update Λ)).neg) isCompact_univ
  simpa only [Measure.restrict_univ] using h

/-- The specification of a continuous observable is continuous. -/
private theorem fssBox_kernel_continuous {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (β : ℝ) (Λ : Finset (Fin d → ℤ)) {h : fssIVConfig d N → ℝ} (hc : Continuous h) :
    Continuous (fssIVBoxKernel μ₀ σ β Λ h) := by
  have := fssBox_prior_finite μ₀ σ Λ
  have hU := fssBox_continuous_update (N := N) Λ
  have hnum := continuous_parametric_integral_of_continuous (μ := fssIVBoxPrior μ₀ σ Λ)
    (f := fun η b => h (Function.updateFinset η Λ b) *
      Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)))
    (by exact (hc.comp hU).mul (Real.continuous_exp.comp
      ((fssBox_energy_continuous β Λ).comp hU).neg)) isCompact_univ
  simp only [Measure.restrict_univ] at hnum
  exact hnum.div (fssBox_den_continuous μ₀ σ β Λ) fun η => (fssBox_den_pos μ₀ hσm β Λ η).ne'

private theorem fssBox_kernel_congr {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) (σ : S → Fin N → ℝ) (β : ℝ) (Λ Δ : Finset (Fin d → ℤ))
    {h : fssIVConfig d N → ℝ} (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → h ω = h ω')
    {η η' : fssIVConfig d N} (hηη : ∀ z ∈ Δ ∪ fssIVBoxNbhd Λ, z ∉ Λ → η z = η' z) :
    fssIVBoxKernel μ₀ σ β Λ h η = fssIVBoxKernel μ₀ σ β Λ h η' := by
  have hup : ∀ b, ∀ z ∈ Δ ∪ fssIVBoxNbhd Λ,
      Function.updateFinset η Λ b z = Function.updateFinset η' Λ b z := by
    intro b z hz
    by_cases hzΛ : z ∈ Λ
    · simp only [Function.updateFinset, dite_eq_left hzΛ]
    · simp only [Function.updateFinset, dite_eq_right hzΛ]
      exact hηη z hz hzΛ
  have hE : ∀ b, fssIVBoxEnergy β Λ (Function.updateFinset η Λ b) =
      fssIVBoxEnergy β Λ (Function.updateFinset η' Λ b) := fun b =>
    fssBox_energy_congr β Λ fun z hz => hup b z (Finset.mem_union_right _ hz)
  have hh : ∀ b, h (Function.updateFinset η Λ b) = h (Function.updateFinset η' Λ b) := fun b =>
    hloc _ _ fun z hz => hup b z (Finset.mem_union_left _ hz)
  unfold fssIVBoxKernel
  simp only [hE, hh]

/-- The product of the a priori measures over the image of `Λ` on the torus, read through the
clamped spin map, is the product a priori measure over `Λ`. -/
private theorem fssBox_map_pi {N : ℕ} {S : Type*} [MeasurableSpace S] (μ₀ : Measure S)
    [IsFiniteMeasure μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ) (Λ : Finset (Fin d → ℤ))
    (hinj : Set.InjOn (fssIVTorusSite L) (Λ : Set (Fin d → ℤ))) :
    (Measure.pi fun _ : Λ.image (fssIVTorusSite L) => μ₀).map
      (fun (y : (t : Λ.image (fssIVTorusSite L)) → S) (z : Λ) (k : Fin N) =>
        fssIVClamp (σ (y ⟨fssIVTorusSite L z, Finset.mem_image_of_mem _ z.2⟩) k)) =
      fssIVBoxPrior μ₀ σ Λ := by
  let c : S → Fin N → Set.Icc (-1 : ℝ) 1 := fun a k => fssIVClamp (σ a k)
  have hcm : Measurable c := fssIV_measurable_clampSpin hσm
  let g : Λ → Λ.image (fssIVTorusSite L) := fun z =>
    ⟨fssIVTorusSite L z, Finset.mem_image_of_mem _ z.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      exact Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
    · rintro ⟨t, ht⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨⟨z, hz⟩, rfl⟩
  let e := Equiv.ofBijective g hg
  have hΦm : Measurable fun (y : (t : Λ.image (fssIVTorusSite L)) → S) (z : Λ) => c (y (g z)) :=
    measurable_pi_iff.mpr fun z => hcm.comp (measurable_pi_apply _)
  have := fssIV_singleSite_finite μ₀ σ
  show Measure.map (fun (y : (t : Λ.image (fssIVTorusSite L)) → S) (z : Λ) => c (y (g z)))
    (Measure.pi fun _ : Λ.image (fssIVTorusSite L) => μ₀) = Measure.pi fun _ => fssIVSingleSite μ₀ σ
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hΦm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (y : (t : Λ.image (fssIVTorusSite L)) → S) (z : Λ) => c (y (g z))) ⁻¹'
      Set.univ.pi s = Set.univ.pi fun t => c ⁻¹' s (e.symm t) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h t
      have := h (e.symm t)
      rwa [show g (e.symm t) = t from e.apply_symm_apply t] at this
    · intro h z
      have := h (g z)
      rwa [show e.symm (g z) = z from e.symm_apply_apply z] at this
  rw [hpre, Measure.pi_pi]
  refine (Fintype.prod_equiv e _ _ fun z => ?_).symm
  rw [fssIVSingleSite, Measure.map_apply hcm (hs z)]
  rw [show e.symm (e z) = z from e.symm_apply_apply z]

/-! ### The DLR identity on the torus -/

/-- Torus DLR identity in `Λ` for a nonnegative continuous local observable. -/
private theorem fssBox_torus_nonneg [NeZero L] {N : ℕ} {S : Type*}
    [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) (β : ℝ)
    (Λ Δ : Finset (Fin d → ℤ))
    (hinj : Set.InjOn (fssIVTorusSite L) ((Δ ∪ fssIVBoxNbhd Λ : Finset _) : Set (Fin d → ℤ)))
    {h : fssIVConfig d N → ℝ} (hc : Continuous h) (hnn : ∀ η, 0 ≤ h η)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → h ω = h ω') :
    ∫ ω : (Fin d → ZMod L) → S, h (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, fssIVBoxKernel μ₀ σ β Λ h (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  set J := fssUniTorusCoupling (d := d) (L := L) β with hJdef
  set Z := fssUniGibbsIntegral μ₀ σ J 0 with hZdef
  have hZ : 0 ≤ Z := integral_nonneg fun _ => (Real.exp_pos _).le
  set ρ : ((Fin d → ZMod L) → S) → ENNReal := fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) / Z) with hρ
  have hρm : Measurable ρ := by
    refine ENNReal.measurable_ofReal.comp (Measurable.div_const ?_ _)
    refine Real.measurable_exp.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (((measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply x))).sub
      ((measurable_pi_apply k).comp (hσm.comp (measurable_pi_apply y)))).pow_const 2
  have hρlt : ∀ᵐ ω ∂(Measure.pi fun _ : Fin d → ZMod L => μ₀), ρ ω < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hμ : fssUniGibbsMeasure μ₀ σ J = (Measure.pi fun _ => μ₀).withDensity ρ := rfl
  have hkc := fssBox_kernel_continuous μ₀ hσm β Λ hc
  have hext := fssIV_measurable_extend (d := d) hσm L
  have hcs := fssIV_measurable_clampSpin hσm
  have hden := fssBox_den_pos μ₀ hσm β Λ
  have hPfin := fssBox_prior_finite μ₀ σ Λ
  have hknn : ∀ η, 0 ≤ fssIVBoxKernel μ₀ σ β Λ h η := fun η =>
    div_nonneg (integral_nonneg fun b => mul_nonneg (hnn _) (Real.exp_pos _).le) (hden η).le
  rw [hμ, integral_withDensity_eq_integral_toReal_smul hρm hρlt,
    integral_withDensity_eq_integral_toReal_smul hρm hρlt]
  have hF1 : Measurable fun ω : (Fin d → ZMod L) → S => (ρ ω).toReal • h (fssIVExtend σ ω) :=
    hρm.ennreal_toReal.smul (hc.measurable.comp hext)
  have hF2 : Measurable fun ω : (Fin d → ZMod L) → S =>
      (ρ ω).toReal • fssIVBoxKernel μ₀ σ β Λ h (fssIVExtend σ ω) :=
    hρm.ennreal_toReal.smul (hkc.measurable.comp hext)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => smul_nonneg ENNReal.toReal_nonneg (hnn _))
      hF1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => smul_nonneg ENNReal.toReal_nonneg (hknn _))
      hF2.aestronglyMeasurable]
  congr 1
  refine lintegral_eq_of_lmarginal_eq (Λ.image (fssIVTorusSite L))
    (ENNReal.measurable_ofReal.comp hF1) (ENNReal.measurable_ofReal.comp hF2) ?_
  funext ω
  simp only [lmarginal]
  set T := Λ.image (fssIVTorusSite L) with hT
  set η := fssIVExtend σ ω with hη
  let c : S → Fin N → Set.Icc (-1 : ℝ) 1 := fun a k => fssIVClamp (σ a k)
  let Φ : ((t : T) → S) → ((z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1) := fun y z =>
    c (y ⟨fssIVTorusSite L z, Finset.mem_image_of_mem _ z.2⟩)
  have hΦm : Measurable Φ :=
    measurable_pi_iff.mpr fun z => hcs.comp (measurable_pi_apply _)
  let e : ((z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1) → ℝ := fun b =>
    Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b))
  have hinjN : Set.InjOn (fssIVTorusSite L) (fssIVBoxNbhd Λ : Set (Fin d → ℤ)) :=
    hinj.mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have hΛK : ∀ z ∈ Λ, z ∈ Δ ∪ fssIVBoxNbhd Λ := fun z hz =>
    Finset.mem_union_right _ (fssBox_subset_nbhd Λ hz)
  have hupd : ∀ y, ∀ z ∈ Δ ∪ fssIVBoxNbhd Λ,
      fssIVExtend σ (Function.updateFinset ω T y) z = Function.updateFinset η Λ (Φ y) z := by
    intro y z hz
    by_cases hzΛ : z ∈ Λ
    · have hzT : fssIVTorusSite L z ∈ T := Finset.mem_image_of_mem _ hzΛ
      funext k
      simp only [fssIVExtend, Function.updateFinset, dite_eq_left hzT, dite_eq_left hzΛ, Φ, c]
    · have hzT : fssIVTorusSite L z ∉ T := by
        intro hm
        obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hm
        exact hzΛ (by rw [← hinj (hΛK w hw) hz hwz]; exact hw)
      funext k
      simp only [fssIVExtend, Function.updateFinset, dite_eq_right hzT, dite_eq_right hzΛ, hη]
  -- energy split
  let SP : ((Fin d → ZMod L) → S) → ℝ := fun ω' => ∑ u, ∑ v,
    if u ∈ T ∨ v ∈ T then J u v * ∑ k, (σ (ω' u) k - σ (ω' v) k) ^ 2 else 0
  let RP : ((Fin d → ZMod L) → S) → ℝ := fun ω' => ∑ u, ∑ v,
    if u ∈ T ∨ v ∈ T then 0 else J u v * ∑ k, (σ (ω' u) k - σ (ω' v) k) ^ 2
  have hsplit : ∀ ω', (∑ u, ∑ v, J u v * ∑ k, (σ (ω' u) k - σ (ω' v) k) ^ 2) =
      SP ω' + RP ω' := by
    intro ω'
    simp only [SP, RP, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have hRP : ∀ y, RP (Function.updateFinset ω T y) = RP ω := by
    intro y
    simp only [RP]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs with huv
    · rfl
    · push Not at huv
      simp only [Function.updateFinset, dite_eq_right huv.1, dite_eq_right huv.2]
  have hSP : ∀ y, SP (Function.updateFinset ω T y) =
      4 * fssIVBoxEnergy β Λ (Function.updateFinset η Λ (Φ y)) := by
    intro y
    have hA := fssBox_torus_sum hUnit β Λ hinjN (Function.updateFinset ω T y)
    have hcong := fssBox_energy_congr (N := N) β Λ
      (η := fssIVExtend σ (Function.updateFinset ω T y))
      (η' := Function.updateFinset η Λ (Φ y))
      fun z hz => hupd y z (Finset.mem_union_right _ hz)
    rw [← hcong]
    exact hA
  set K := Real.exp (-(1 / 4 : ℝ) * RP ω) / Z with hK
  have hKnn : 0 ≤ K := div_nonneg (Real.exp_pos _).le hZ
  have hρa : ∀ y, (ρ (Function.updateFinset ω T y)).toReal = e (Φ y) * K := by
    intro y
    simp only [hρ]
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ), hsplit, hSP, hRP]
    simp only [e, hK]
    rw [show -(1 / 4 : ℝ) * (4 * fssIVBoxEnergy β Λ (Function.updateFinset η Λ (Φ y)) + RP ω) =
      -fssIVBoxEnergy β Λ (Function.updateFinset η Λ (Φ y)) + -(1 / 4 : ℝ) * RP ω by ring,
      Real.exp_add]
    ring
  have hha : ∀ y, h (fssIVExtend σ (Function.updateFinset ω T y)) =
      h (Function.updateFinset η Λ (Φ y)) :=
    fun y => hloc _ _ fun z hz => hupd y z (Finset.mem_union_left _ hz)
  have hka : ∀ y, fssIVBoxKernel μ₀ σ β Λ h (fssIVExtend σ (Function.updateFinset ω T y)) =
      fssIVBoxKernel μ₀ σ β Λ h η := by
    intro y
    refine fssBox_kernel_congr μ₀ σ β Λ Δ hloc fun z hz hzΛ => ?_
    rw [hupd y z hz]
    simp only [Function.updateFinset, dite_eq_right hzΛ]
  have hU : Continuous fun b : (z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1 =>
      Function.updateFinset η Λ b :=
    (fssBox_continuous_update Λ).comp (continuous_const.prodMk continuous_id)
  have heC : Continuous e := Real.continuous_exp.comp
    ((fssBox_energy_continuous β Λ).comp hU).neg
  have hhC : Continuous fun b => h (Function.updateFinset η Λ b) := hc.comp hU
  set γ := fssIVBoxKernel μ₀ σ β Λ h η with hγ
  have hγden : γ * ∫ b, e b ∂fssIVBoxPrior μ₀ σ Λ =
      ∫ b, h (Function.updateFinset η Λ b) * e b ∂fssIVBoxPrior μ₀ σ Λ := by
    simp only [hγ, fssIVBoxKernel, e]
    exact div_mul_cancel₀ _ (hden η).ne'
  have hG1 : Continuous fun b => K * (h (Function.updateFinset η Λ b) * e b) :=
    continuous_const.mul (hhC.mul heC)
  have hG2 : Continuous fun b => K * γ * e b := continuous_const.mul heC
  have hmap := fssBox_map_pi μ₀ hσm Λ (hinj.mono (fun z hz => hΛK z hz))
  calc ∫⁻ y, ENNReal.ofReal ((ρ (Function.updateFinset ω T y)).toReal •
          h (fssIVExtend σ (Function.updateFinset ω T y))) ∂(Measure.pi fun _ : T => μ₀)
      = ∫⁻ y, (fun b => ENNReal.ofReal (K * (h (Function.updateFinset η Λ b) * e b))) (Φ y)
          ∂(Measure.pi fun _ : T => μ₀) := by
        refine lintegral_congr fun y => ?_
        show _ = ENNReal.ofReal (K * (h (Function.updateFinset η Λ (Φ y)) * e (Φ y)))
        rw [hρa, hha, smul_eq_mul]
        congr 1
        ring
    _ = ∫⁻ b, ENNReal.ofReal (K * (h (Function.updateFinset η Λ b) * e b))
          ∂fssIVBoxPrior μ₀ σ Λ := by
        rw [← hmap]
        exact (lintegral_map (ENNReal.measurable_ofReal.comp hG1.measurable) hΦm).symm
    _ = ENNReal.ofReal (∫ b, K * (h (Function.updateFinset η Λ b) * e b)
          ∂fssIVBoxPrior μ₀ σ Λ) :=
        (ofReal_integral_eq_lintegral_ofReal (fssBox_prior_integrable μ₀ σ Λ hG1)
          (Filter.Eventually.of_forall fun b =>
            mul_nonneg hKnn (mul_nonneg (hnn _) (Real.exp_pos _).le))).symm
    _ = ENNReal.ofReal (∫ b, K * γ * e b ∂fssIVBoxPrior μ₀ σ Λ) := by
        rw [integral_const_mul, integral_const_mul, mul_assoc, hγden]
    _ = ∫⁻ b, ENNReal.ofReal (K * γ * e b) ∂fssIVBoxPrior μ₀ σ Λ :=
        ofReal_integral_eq_lintegral_ofReal (fssBox_prior_integrable μ₀ σ Λ hG2)
          (Filter.Eventually.of_forall fun b =>
            mul_nonneg (mul_nonneg hKnn (hknn η)) (Real.exp_pos _).le)
    _ = ∫⁻ y, (fun b => ENNReal.ofReal (K * γ * e b)) (Φ y) ∂(Measure.pi fun _ : T => μ₀) := by
        rw [← hmap]
        exact lintegral_map (ENNReal.measurable_ofReal.comp hG2.measurable) hΦm
    _ = ∫⁻ y, ENNReal.ofReal ((ρ (Function.updateFinset ω T y)).toReal •
          fssIVBoxKernel μ₀ σ β Λ h (fssIVExtend σ (Function.updateFinset ω T y)))
          ∂(Measure.pi fun _ : T => μ₀) := by
        refine lintegral_congr fun y => ?_
        show ENNReal.ofReal (K * γ * e (Φ y)) = _
        rw [hρa, hka, smul_eq_mul]
        congr 1
        ring

/-- **CP-18.12.** DLR identity in a finite volume `Λ` on the torus: for a bounded continuous
observable `f` depending only on the sites in `Δ`, if the reduction mod `L` is injective on `Δ`
together with `Λ` and its nearest neighbours, then `E_L[f ∘ ext] = E_L[(γ_Λ f) ∘ ext]`. -/
theorem fssIVTorusGibbs_boxDLR [NeZero L] {N : ℕ} {S : Type*}
    [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ}
    (hβ : 0 ≤ β) (Λ Δ : Finset (Fin d → ℤ))
    (hinj : Set.InjOn (fssIVTorusSite L) ((Δ ∪ fssIVBoxNbhd Λ : Finset _) : Set (Fin d → ℤ)))
    (f : fssIVConfig d N →ᵇ ℝ)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → f ω = f ω') :
    ∫ ω : (Fin d → ZMod L) → S, f (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) =
      ∫ ω : (Fin d → ZMod L) → S, fssIVBoxKernel μ₀ σ β Λ f (fssIVExtend σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling β)) := by
  set μL := fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := L) β) with hμL
  have : IsProbabilityMeasure μL :=
    fssGDGibbsMeasure_isProbability μ₀ hσm _ (fssIV_coupling_nonneg hβ)
  set C := ‖f‖ with hC
  let h : fssIVConfig d N → ℝ := fun η => f η + C
  have hc : Continuous h := f.continuous.add continuous_const
  have hnn : ∀ η, 0 ≤ h η := fun η => by
    have := (abs_le.mp ((Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm η)).1
    simp only [h]; linarith
  have hloch : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → h ω = h ω' :=
    fun ω ω' hw => by simp only [h, hloc ω ω' hw]
  have hU : ∀ η : fssIVConfig d N, Continuous fun b : (z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1 =>
      Function.updateFinset η Λ b := fun η =>
    (fssBox_continuous_update Λ).comp (continuous_const.prodMk continuous_id)
  have hker : ∀ η, fssIVBoxKernel μ₀ σ β Λ h η = fssIVBoxKernel μ₀ σ β Λ f η + C := by
    intro η
    have heC : Continuous fun b =>
        Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)) :=
      Real.continuous_exp.comp ((fssBox_energy_continuous β Λ).comp (hU η)).neg
    have hden := (fssBox_den_pos μ₀ hσm β Λ η).ne'
    unfold fssIVBoxKernel
    simp only [h, add_mul]
    rw [integral_add (fssBox_prior_integrable μ₀ σ Λ
        (g := fun b => f (Function.updateFinset η Λ b) *
          Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)))
        ((f.continuous.comp (hU η)).mul heC))
      (fssBox_prior_integrable μ₀ σ Λ
        (g := fun b => C * Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)))
        (continuous_const.mul heC)), integral_const_mul,
      add_div, mul_div_cancel_right₀ _ hden]
  have hext := fssIV_measurable_extend (d := d) hσm L
  have hkc := fssBox_kernel_continuous μ₀ hσm β Λ f.continuous
  have hI1 : Integrable (fun ω : (Fin d → ZMod L) → S => f (fssIVExtend σ ω)) μL :=
    Integrable.of_bound (f.continuous.measurable.comp hext).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => f.norm_coe_le_norm _)
  have hbnd : ∀ η, ‖fssIVBoxKernel μ₀ σ β Λ f η‖ ≤ ‖(BoundedContinuousFunction.mkOfCompact
      ⟨fssIVBoxKernel μ₀ σ β Λ f, hkc⟩)‖ := fun η =>
    (BoundedContinuousFunction.mkOfCompact ⟨fssIVBoxKernel μ₀ σ β Λ f, hkc⟩).norm_coe_le_norm η
  have hI2 : Integrable (fun ω : (Fin d → ZMod L) → S =>
      fssIVBoxKernel μ₀ σ β Λ f (fssIVExtend σ ω)) μL :=
    Integrable.of_bound (hkc.measurable.comp hext).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun ω => hbnd _)
  have hmain := fssBox_torus_nonneg μ₀ hσm hUnit β Λ Δ hinj hc hnn hloch
  simp only [hker, h] at hmain
  rw [integral_add hI1 (integrable_const C), integral_add hI2 (integrable_const C)] at hmain
  linarith

/-- **CP-18.13.** DLR equation in every finite volume for the infinite-volume limit: for every
weak limit `μ` of the extended torus states along sides tending to infinity, every finite volume
`Λ` and every bounded continuous `f` depending only on the sites in a finite set `Δ`,
`∫ f dμ = ∫ γ_Λ f dμ`, where `γ_Λ` is the nearest-neighbour O(N) Gibbs specification in `Λ`
(`fssIVBoxKernel`). -/
theorem fssIVLimit_boxDLR {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (Λ Δ : Finset (Fin d → ℤ)) (f : fssIVConfig d N →ᵇ ℝ)
    (hloc : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → f ω = f ω') :
    ∫ ω, f ω ∂μ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ f ω ∂μ := by
  have hkc := fssBox_kernel_continuous μ₀ hσm β Λ f.continuous
  let G : fssIVConfig d N →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fssIVBoxKernel μ₀ σ β Λ f, hkc⟩
  set K := Δ ∪ fssIVBoxNbhd Λ with hK
  set n0 := ∑ z ∈ K, ∑ i, (z i).natAbs
  have hev : (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β))) =ᶠ[atTop]
      fun n => ∫ ω, G (fssIVExtend (L := fssIVSide (φ n)) σ ω)
        ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)) := by
    refine Filter.eventually_atTop.2 ⟨n0, fun n hn => ?_⟩
    have hφn : n ≤ φ n := hφ.id_le n
    have hinj : Set.InjOn (fssIVTorusSite (fssIVSide (φ n))) (K : Set (Fin d → ℤ)) :=
      fssIV_injOn K (by simp only [fssIVSide]; omega)
    exact fssIVTorusGibbs_boxDLR μ₀ hσm hUnit hβ Λ Δ hinj f hloc
  exact tendsto_nhds_unique_of_eventuallyEq (hconv f) (hconv G) hev

/-! ### From local continuous to bounded measurable observables -/

/-- A probability measure satisfying the DLR equation in `Λ` for local bounded continuous
observables satisfies it for bounded measurable observables. -/
private theorem fssBox_DLR_measurable {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (β : ℝ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ] (Λ : Finset (Fin d → ℤ))
    (hDLR : ∀ (Δ : Finset (Fin d → ℤ)) (f : fssIVConfig d N →ᵇ ℝ),
      (∀ ω ω' : fssIVConfig d N, (∀ z ∈ Δ, ω z = ω' z) → f ω = f ω') →
      ∫ ω, f ω ∂μ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ f ω ∂μ)
    {F : fssIVConfig d N → ℝ} (hFm : Measurable F) (C : ℝ) (hFC : ∀ ω, |F ω| ≤ C) :
    ∫ ω, F ω ∂μ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ := by
  set P := fssIVBoxPrior μ₀ σ Λ with hP
  have := fssBox_prior_finite μ₀ σ Λ
  let U : fssIVConfig d N × ((z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1) → fssIVConfig d N :=
    fun p => Function.updateFinset p.1 Λ p.2
  have hUc : Continuous U := fssBox_continuous_update Λ
  have hUm : Measurable U := measurable_updateFinset'
  let Zf : fssIVConfig d N → ℝ := fun η =>
    ∫ b, Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b)) ∂P
  have hZc : Continuous Zf := fssBox_den_continuous μ₀ σ β Λ
  have hZpos : ∀ η, 0 < Zf η := fssBox_den_pos μ₀ hσm β Λ
  let W : fssIVConfig d N × ((z : Λ) → Fin N → Set.Icc (-1 : ℝ) 1) → ℝ :=
    fun p => Real.exp (-fssIVBoxEnergy β Λ (U p)) / Zf p.1
  have hWc : Continuous W :=
    (Real.continuous_exp.comp ((fssBox_energy_continuous β Λ).comp hUc).neg).div
      (hZc.comp continuous_fst) fun p => (hZpos p.1).ne'
  have hWm : Measurable W := hWc.measurable
  have hWnn : ∀ p, 0 ≤ W p := fun p => div_nonneg (Real.exp_pos _).le (hZpos p.1).le
  let Wb := BoundedContinuousFunction.mkOfCompact ⟨W, hWc⟩
  have hWbnd : ∀ p, ‖W p‖ ≤ ‖Wb‖ := fun p => Wb.norm_coe_le_norm p
  have hWint : Integrable W (μ.prod P) :=
    Integrable.of_bound hWm.aestronglyMeasurable ‖Wb‖ (Filter.Eventually.of_forall hWbnd)
  set ν' : Measure (fssIVConfig d N) :=
    ((μ.prod P).withDensity fun p => ENNReal.ofReal (W p)).map U with hν'
  have hdm : Measurable fun p => ENNReal.ofReal (W p) := ENNReal.measurable_ofReal.comp hWm
  -- the measure `ν'` integrates every bounded measurable observable like `μ γ_Λ`
  have hA : ∀ G : fssIVConfig d N → ℝ, Measurable G → ∀ C' : ℝ, (∀ ω, |G ω| ≤ C') →
      ∫ ω, G ω ∂ν' = ∫ ω, fssIVBoxKernel μ₀ σ β Λ G ω ∂μ := by
    intro G hGm C' hGC
    rw [hν', integral_map hUm.aemeasurable hGm.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hdm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hint : Integrable (fun p => (ENNReal.ofReal (W p)).toReal • G (U p)) (μ.prod P) := by
      refine Integrable.of_bound (hdm.ennreal_toReal.smul (hGm.comp hUm)).aestronglyMeasurable
        (‖Wb‖ * C') (Filter.Eventually.of_forall fun p => ?_)
      rw [ENNReal.toReal_ofReal (hWnn p), smul_eq_mul, norm_mul, Real.norm_eq_abs (G _)]
      exact mul_le_mul (hWbnd p) (hGC _) (abs_nonneg _) (norm_nonneg _)
    rw [integral_prod _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    show ∫ b, (ENNReal.ofReal (W (η, b))).toReal • G (U (η, b)) ∂P = _
    unfold fssIVBoxKernel
    rw [← hP, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    show (ENNReal.ofReal (W (η, b))).toReal • G (U (η, b)) = _
    rw [ENNReal.toReal_ofReal (hWnn _), smul_eq_mul]
    simp only [W, U, Zf]
    ring
  have hfin1 : IsFiniteMeasure ((μ.prod P).withDensity fun p => ENNReal.ofReal (W p)) :=
    isFiniteMeasure_withDensity_ofReal hWint.hasFiniteIntegral
  have hfin : IsFiniteMeasure ν' := by
    rw [hν']
    infer_instance
  -- finite-dimensional marginals agree
  have hmarg : ∀ s : Finset (Fin d → ℤ), μ.map s.restrict = ν'.map s.restrict := by
    intro s
    have hr : Measurable (s.restrict : fssIVConfig d N → _) := Finset.measurable_restrict s
    have hrc : Continuous (s.restrict : fssIVConfig d N → _) :=
      continuous_pi fun i => continuous_apply _
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map hr.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hr.aemeasurable g.continuous.aestronglyMeasurable]
    let g' : fssIVConfig d N →ᵇ ℝ := g.compContinuous ⟨s.restrict, hrc⟩
    have hloc' : ∀ ω ω' : fssIVConfig d N, (∀ z ∈ s, ω z = ω' z) → g' ω = g' ω' := by
      intro ω ω' hw
      show g (s.restrict ω) = g (s.restrict ω')
      congr 1
      funext i
      exact hw i i.2
    refine (hDLR s g' hloc').trans (hA (fun ω => g' ω) g'.continuous.measurable ‖g'‖
      fun ω => ?_).symm
    rw [← Real.norm_eq_abs]
    exact g'.norm_coe_le_norm ω
  have hνeq : μ = ν' := by
    refine ext_of_generate_finite (measurableCylinders _)
      (generateFrom_measurableCylinders (α := fun _ : Fin d → ℤ =>
        Fin N → Set.Icc (-1 : ℝ) 1)).symm isPiSystem_measurableCylinders
      (fun t ht => ?_) ?_
    · obtain ⟨s, S', hS', rfl⟩ := (mem_measurableCylinders t).mp ht
      have hr : Measurable (s.restrict : fssIVConfig d N → ((i : s) → Fin N → Set.Icc (-1 : ℝ) 1)) :=
        Finset.measurable_restrict s
      have h1 := congrArg (fun m : Measure ((i : s) → Fin N → Set.Icc (-1 : ℝ) 1) => m S') (hmarg s)
      rw [Measure.map_apply hr hS', Measure.map_apply hr hS'] at h1
      exact h1
    · have h1 := congrArg (fun m : Measure _ => m Set.univ) (hmarg ∅)
      simp only [Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ,
        Set.preimage_univ] at h1
      exact h1
  calc ∫ ω, F ω ∂μ = ∫ ω, F ω ∂ν' := by rw [← hνeq]
    _ = _ := hA F hFm C hFC

/-- **CP-18.14.** DLR equation in every finite volume for bounded measurable observables: for
every weak limit `μ` of the extended torus states along sides tending to infinity, every finite
volume `Λ` and every bounded measurable `F`, `∫ F dμ = ∫ γ_Λ F dμ`. -/
theorem fssIVLimit_boxDLR_measurable {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀] {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) {β : ℝ} (hβ : 0 ≤ β)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ]
    (hconv : ∀ f : fssIVConfig d N →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, f (fssIVExtend (L := fssIVSide (φ n)) σ ω)
          ∂(fssUniGibbsMeasure μ₀ σ (fssUniTorusCoupling (d := d) (L := fssIVSide (φ n)) β)))
        atTop (𝓝 (∫ ω, f ω ∂μ)))
    (Λ : Finset (Fin d → ℤ)) {F : fssIVConfig d N → ℝ} (hFm : Measurable F) (C : ℝ)
    (hFC : ∀ ω, |F ω| ≤ C) :
    ∫ ω, F ω ∂μ = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ := by
  exact fssBox_DLR_measurable μ₀ hσm β μ Λ
    (fun Δ f hloc => fssIVLimit_boxDLR μ₀ hσm hUnit hβ φ hφ μ hconv Λ Δ f hloc) hFm C hFC

end Coelestis.CriticalPhenomena
