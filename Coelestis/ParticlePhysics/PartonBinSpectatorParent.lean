import Coelestis.ParticlePhysics.PartonImpulseDensityParent

/-!
# PP-22 · Finite momentum-bin marginal from a tagged spectator state

For a finite product of momentum bins, the initial amplitude may be an
entangled superposition. An outgoing tag retains the struck bin and all
spectator bins. A one-body insertion cannot populate a different
coordinate, and only one initial configuration reaches each resolved
outgoing label. Thus bin weights arise by summing squared amplitudes.
Supplied conditional densities smear the bins, retaining this marginal
in the regulated tagged response. No continuum hadron wavefunction or
parton density is derived here. PP-22.11–13.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology Lorentz.Vector
open Coelestis.QuantumFieldTheory

namespace Coelestis.ParticlePhysics

/-- The full outgoing label keeps the struck bin as well as all spectator bins.
The final spin is an argument of the supplied active vertex. -/
noncomputable def partonBinTaggedCurrent {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] [Fintype σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ) (v : σ → ℂ)
    (i : ι) (g : ι → σ) : ℂ :=
  let lift : (ι → σ) → (ι → σ ⊕ σ) := fun b j => Sum.inl (b j)
  let J : ι → (σ ⊕ σ) → (σ ⊕ σ) → ℂ := fun _ out inp =>
    match out, inp with
    | .inr r, .inl s => if s = r then v r else 0
    | _, _ => 0
  let label : ι → σ ⊕ σ := fun j => if j = i then Sum.inr (g j) else Sum.inl (g j)
  partonImpulseCurrent (Finset.univ.image lift) (Function.extend lift ψ 0) e J label

/-- The ordinary finite-bin marginal of the squared initial amplitude. -/
noncomputable def partonBinWeight {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (ψ : (ι → σ) → ℂ) (i : ι) (r : σ) : ℝ :=
  ∑ g, if g i = r then Complex.normSq (ψ g) else 0

/-- Orthogonality of the full outgoing labels isolates the active bin and
the unique incoming configuration, even for superposed initial states. -/
theorem parton_bin_tagged_current_eq {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] [Fintype σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ) (v : σ → ℂ)
    (i : ι) (g : ι → σ) :
    partonBinTaggedCurrent e ψ v i g = (e i : ℂ) * (ψ g * v (g i)) := by
  classical
  let lift : (ι → σ) → (ι → σ ⊕ σ) := fun b j => Sum.inl (b j)
  let J : ι → (σ ⊕ σ) → (σ ⊕ σ) → ℂ := fun _ out inp =>
    match out, inp with
    | .inr r, .inl s => if s = r then v r else 0
    | _, _ => 0
  let label : ι → σ ⊕ σ := fun j => if j = i then Sum.inr (g j) else Sum.inl (g j)
  have hl : Function.Injective lift := fun b b' h => funext fun k =>
    Sum.inl.inj (congrFun h k)
  change partonImpulseCurrent (Finset.univ.image lift) (Function.extend lift ψ 0) e J label = _
  have hAmp (j : ι) :
      partonImpulseAmplitude (Finset.univ.image lift) (Function.extend lift ψ 0) J label j =
        if j = i then ψ g * v (g i) else 0 := by
    unfold partonImpulseAmplitude
    rw [Finset.sum_image (fun b _ b' _ h => hl h)]
    simp_rw [hl.extend_apply]
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, Finset.sum_eq_single g]
      · have hSpectator : (∏ k ∈ Finset.univ.erase i,
            if label k = lift g k then (1 : ℂ) else 0) = 1 := by
          apply Finset.prod_eq_one
          intro k hk
          simp [lift, label, (Finset.mem_erase.mp hk).1]
        simp [partonImpulseMatrixElement, hSpectator, J, label, lift]
      · intro b _ hb
        by_cases hBin : b i = g i
        · have hOther : ∃ k, k ≠ i ∧ b k ≠ g k := by
            by_contra h
            apply hb
            funext k
            by_cases hk : k = i
            · simpa [hk] using hBin
            · exact not_not.mp (fun hne => h ⟨k, hk, hne⟩)
          obtain ⟨k, hk, hne⟩ := hOther
          have hSpectator : (∏ k' ∈ Finset.univ.erase i,
              if label k' = lift b k' then (1 : ℂ) else 0) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
            simp [label, lift, hk, Ne.symm hne]
          simp [partonImpulseMatrixElement, hSpectator]
        · simp [partonImpulseMatrixElement, J, lift, label, hBin]
      · simp
    · rw [ite_eq_right hj]
      apply Finset.sum_eq_zero
      intro b _
      simp [partonImpulseMatrixElement, J, lift, label, hj]
  simp only [partonImpulseCurrent, hAmp, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem parton_bin_weight_nonneg {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (ψ : (ι → σ) → ℂ) (i : ι) (r : σ) :
    0 ≤ partonBinWeight ψ i r := by
  apply Finset.sum_nonneg
  intro g _
  split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

private theorem parton_bin_weight_sum {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (ψ : (ι → σ) → ℂ) (i : ι) :
    ∑ r, partonBinWeight ψ i r = ∑ g, Complex.normSq (ψ g) := by
  unfold partonBinWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  simp

/-- The inclusive product against any observable of the struck bin is
weighted by its square-amplitude marginal. The bin identity keeps the
relative phases inside the original amplitudes and uses no independence. -/
theorem parton_bin_tagged_observable {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq σ] [Fintype σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ) (v w O : σ → ℂ)
    (i : ι) :
    (∑ g, O (g i) * (star (partonBinTaggedCurrent e ψ v i g) * partonBinTaggedCurrent e ψ w i g)) =
      (e i : ℂ) ^ 2 * ∑ r, (partonBinWeight ψ i r : ℂ) * (O r * (star (v r) * w r)) := by
  classical
  have hTerm (g : ι → σ) :
      O (g i) * (star (partonBinTaggedCurrent e ψ v i g) * partonBinTaggedCurrent e ψ w i g) =
        (e i : ℂ) ^ 2 * ((Complex.normSq (ψ g) : ℂ) * (O (g i) * (star (v (g i)) * w (g i)))) := by
    simp only [parton_bin_tagged_current_eq, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.normSq_eq_conj_mul_self]
    ring
  simp_rw [hTerm, ← Finset.mul_sum]
  congr 1
  unfold partonBinWeight
  have hCast (g : ι → σ) (r : σ) :
      ((if g i = r then Complex.normSq (ψ g) else 0 : ℝ) : ℂ) =
        if g i = r then (Complex.normSq (ψ g) : ℂ) else 0 := by
    split <;> simp_all
  simp only [Complex.ofReal_sum, hCast, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (g i)]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

/-- Smear each resolved bin with its supplied conditional fraction density. -/
noncomputable def partonBinDensity {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (ψ : (ι → σ) → ℂ) (κ : ι → σ → ℝ → ℝ)
    (i : ι) (ξ : ℝ) : ℝ :=
  ∑ r, partonBinWeight ψ i r * κ i r ξ

/-- The actual resolved-spin and resolved-bin hadronic response. -/
noncomputable def partonBinHadronicResponse {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ)
    (κ : ι → σ → ℝ → ℝ) (v w : ℝ → Fin 2 → Fin 2 → ℂ)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (ε : ℝ) : ℂ :=
  (Complex.I / (4 * Real.pi)) * ∫ ξ : ℝ,
    scalarPropagatorJump (disDot (fun k => ξ * P k + q k) (fun k => ξ * P k + q k)) ε *
      ((∑ i, ((∑ s, ∑ t, ∑ g, ((κ i (g i) ξ / ξ : ℝ) : ℂ) *
        (star (partonBinTaggedCurrent e ψ (fun _ => v ξ s t) i g) *
          partonBinTaggedCurrent e ψ (fun _ => w ξ s t) i g)) / 2).re : ℝ) : ℂ)

private theorem parton_bin_hadronic_response_eq {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ)
    (κ : ι → σ → ℝ → ℝ) (v w : ℝ → Fin 2 → Fin 2 → ℂ)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (ε : ℝ) :
    partonBinHadronicResponse e ψ κ v w P q ε =
      partonImpulseHadronicResponse e (fun i ξ => partonBinDensity ψ κ i ξ / ξ) v w P q ε := by
  unfold partonBinHadronicResponse partonImpulseHadronicResponse
  apply congrArg (fun z : ℂ => (Complex.I / (4 * Real.pi)) * z)
  apply integral_congr_ae
  exact ae_of_all volume fun ξ => by
    dsimp only
    apply congrArg (fun z : ℝ => scalarPropagatorJump _ ε * (z : ℂ))
    rw [parton_impulse_tagged_spin_response]
    unfold partonImpulseSpinResponse
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hSpin (s t : Fin 2) :
        (∑ g, ((κ i (g i) ξ / ξ : ℝ) : ℂ) *
          (star (partonBinTaggedCurrent e ψ (fun _ => v ξ s t) i g) *
            partonBinTaggedCurrent e ψ (fun _ => w ξ s t) i g)) =
          ((e i ^ 2 * (partonBinDensity ψ κ i ξ / ξ) : ℝ) : ℂ) *
            (star (v ξ s t) * w ξ s t) := by
      rw [parton_bin_tagged_observable e ψ (fun _ => v ξ s t) (fun _ => w ξ s t)
        (fun r => ((κ i r ξ / ξ : ℝ) : ℂ)) i]
      have hMix : (∑ r, (partonBinWeight ψ i r : ℂ) * ((κ i r ξ / ξ : ℝ) : ℂ)) =
          ((partonBinDensity ψ κ i ξ / ξ : ℝ) : ℂ) := by
        rw [partonBinDensity, Finset.sum_div, Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [mul_div_assoc, Complex.ofReal_mul]
      simp_rw [← mul_assoc _ _ (star (v ξ s t) * w ξ s t)]
      rw [← Finset.sum_mul, hMix, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp_rw [hSpin, ← Finset.mul_sum]
    rw [mul_div_assoc, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] <;> ring

/-- Normalized finite-bin conditional densities generate the density of the
actual label-resolved hadronic response and its Bjorken and Callan–Gross
limit. The finite state may be a superposition with correlated bins. -/
theorem parton_bin_density_hadronic_scaling {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (e : ι → ℝ) (ψ : (ι → σ) → ℂ)
    (hψ : ∑ g, Complex.normSq (ψ g) = 1) (κ : ι → σ → ℝ → ℝ)
    (hInt : ∀ i r, Integrable (κ i r)) (hPos : ∀ i r ξ, 0 ≤ κ i r ξ)
    (hMass : ∀ i r, ∫ ξ, κ i r ξ = 1) (hSupport : ∀ i r ξ, ξ ≤ 0 → κ i r ξ = 0)
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (hP : disDot P P = 0)
    (hPq : 0 < disDot P q) (hq : disDot q q < 0) (hEnergy : 0 < P (Sum.inl 0))
    (hExit : 0 < (-disDot q q / (2 * disDot P q)) * P (Sum.inl 0) + q (Sum.inl 0))
    (d : ℝ) (hd : 0 < d)
    (hLocal : let x := -disDot q q / (2 * disDot P q)
      ∀ i r, ContinuousOn (κ i r) (Icc (x - 2 * d) (x + 2 * d))) :
    let x := -disDot q q / (2 * disDot P q)
    let p : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k)
    let p' : Lorentz.Vector := (Lorentz.Vector.valLinearEquiv 3).symm (fun k => x * P k + q k)
    let ρ := fun ξ : ℝ => ∑ i, e i ^ 2 * partonBinDensity ψ κ i ξ
    (∀ i, Integrable (partonBinDensity ψ κ i) ∧ (∀ ξ, 0 ≤ partonBinDensity ψ κ i ξ) ∧
      (∫ ξ, partonBinDensity ψ κ i ξ) = 1) ∧
    ∃ U V : Matrix (Fin 4) (Fin 2) ℂ,
      PartonMasslessSpinPair p U ∧ PartonMasslessSpinPair p' V ∧
      (∀ μ ν, Tendsto (partonBinHadronicResponse e ψ κ
        (partonRayCurrent x U V μ) (partonRayCurrent x U V ν) P q)
        (𝓝[>] 0) (𝓝 ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ))) ∧
      x * ρ x = 2 * x * (ρ x / 2) := by
  intro x p p' ρ
  have hMInt (i : ι) : Integrable (partonBinDensity ψ κ i) :=
    integrable_finsetSum _ (fun r _ => (hInt i r).const_mul _)
  refine ⟨fun i => ⟨hMInt i, ?_, ?_⟩, ?_⟩
  · intro ξ
    exact Finset.sum_nonneg fun r _ => mul_nonneg (parton_bin_weight_nonneg ψ i r) (hPos i r ξ)
  · unfold partonBinDensity
    rw [integral_finsetSum _ (fun r _ => (hInt i r).const_mul _)]
    simp_rw [integral_const_mul, hMass, mul_one]
    rw [parton_bin_weight_sum, hψ]
  · have hMSupport (i : ι) (ξ : ℝ) (hξ : ξ ≤ 0) : partonBinDensity ψ κ i ξ = 0 := by
      simp [partonBinDensity, hSupport, hξ]
    have hMCont (i : ι) : ContinuousOn (partonBinDensity ψ κ i) (Icc (x - 2 * d) (x + 2 * d)) :=
      continuousOn_finsetSum _ (fun r _ => continuousOn_const.mul (hLocal i r))
    obtain ⟨U, V, hU, hV, hLim, hCG⟩ := parton_impulse_integrable_density_scaling
      e (partonBinDensity ψ κ) hMInt hMSupport P q hP hPq hq hEnergy hExit d hd hMCont
    refine ⟨U, V, hU, hV, fun μ ν => ?_, hCG⟩
    exact (hLim μ ν).congr (fun ε => (parton_bin_hadronic_response_eq e ψ κ _ _ P q ε).symm)

end Coelestis.ParticlePhysics
