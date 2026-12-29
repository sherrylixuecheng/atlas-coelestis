import Coelestis.ParticlePhysics.PartonImpulseIncoherence
import Coelestis.ParticlePhysics.NaivePartonConvolution

/-!
# PP-22 · The inclusive one-body current in the massless parton model

A finite family of labelled constituents starts in a fixed product configuration.
The outgoing channel records the struck coordinate and its outgoing spin, and
spectators remain in their incoming state. The initial spin is averaged and the
outgoing spin is summed. For the real symmetric unpolarized tensor, a common
free spin-1/2 current is supplied at each constituent. Its on-shell spin response
has the usual free-current normalization. The fractional flux weights are
continuous and compactly supported, and the ordinary density is the fraction
times the flux weight. These assumptions yield the inclusive hadronic tensor
by the outgoing null-shell limit for a null reference momentum and spacelike
transfer. The structure coefficients depend on the Bjorken fraction and obey
the Callan–Gross identity.

This is a finite spectator model for the naive impulse approximation. It leaves
the derivation of this channel model, its one-body spin normalization, and its
fraction densities from a continuum hadron as separate steps. Catalogue PP-22.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction BigOperators
open Coelestis.QuantumFieldTheory

namespace Coelestis.ParticlePhysics

/-- The initial product has no outgoing tag. Only the struck coordinate carries an outgoing spin. -/
noncomputable def partonImpulseTaggedCurrent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (v : Fin 2 → ℂ) (i : ι) (t : Fin 2) : ℂ :=
  partonImpulseCurrent ({fun _ : ι => (none : Option (Fin 2))}) (fun _ => 1) e
    (fun _ f _ => f.elim 0 v) (fun j => if j = i then some t else none)

/-- The real symmetric part of the free-current spin product with initial spin averaging. -/
noncomputable def partonImpulseSpinResponse (v₁ v₂ : Fin 2 → Fin 2 → ℂ) : ℝ :=
  ((∑ s, ∑ t, star (v₁ s t) * v₂ s t) / 2).re

/-- The regulated inclusive response, summed over these exclusive spectator channels and spins. -/
noncomputable def partonImpulseHadronicResponse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (w : ι → ℝ → ℝ)
    (v₁ v₂ : ℝ → Fin 2 → Fin 2 → ℂ) (P q : Fin 1 ⊕ Fin 3 → ℝ) (ε : ℝ) : ℂ :=
  (Complex.I / (4 * Real.pi)) * ∫ ξ : ℝ,
    scalarPropagatorJump (disDot (fun k => ξ * P k + q k) (fun k => ξ * P k + q k)) ε *
      ((∑ i, w i ξ *
        ((∑ s, ∑ t, star (partonImpulseTaggedCurrent e (v₁ ξ s) i t) *
          partonImpulseTaggedCurrent e (v₂ ξ s) i t) / 2).re : ℝ) : ℂ)

/-- The inclusive spin sum of the actual one-body currents is charge-diagonal in these channels. -/
theorem parton_impulse_tagged_spin_response {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e w : ι → ℝ) (v₁ v₂ : Fin 2 → Fin 2 → ℂ) :
    (∑ i, w i * ((∑ s, ∑ t, star (partonImpulseTaggedCurrent e (v₁ s) i t) *
      partonImpulseTaggedCurrent e (v₂ s) i t) / 2).re) =
      (∑ i, e i ^ 2 * w i) * partonImpulseSpinResponse v₁ v₂ := by
  classical
  have hTagged (u₁ u₂ : Fin 2 → ℂ) (i : ι) (t : Fin 2) :
      star (partonImpulseTaggedCurrent e u₁ i t) * partonImpulseTaggedCurrent e u₂ i t =
        (e i : ℂ) ^ 2 * (star (u₁ t) * u₂ t) := by
    let g : ι → Option (Fin 2) := fun _ => none
    let f : ι → Option (Fin 2) := fun j => if j = i then some t else none
    let J : (Fin 2 → ℂ) → ι → Option (Fin 2) → Option (Fin 2) → ℂ :=
      fun u _ o _ => o.elim 0 u
    change star (partonImpulseCurrent {g} (fun _ => 1) e (J u₁) f) *
      partonImpulseCurrent {g} (fun _ => 1) e (J u₂) f = _
    have hAmplitude (u : Fin 2 → ℂ) (j : ι) :
        partonImpulseAmplitude {g} (fun _ => 1) (J u) f j =
          if j = i then u t else 0 := by
      simp only [partonImpulseAmplitude, Finset.sum_singleton, one_mul, partonImpulseMatrixElement]
      by_cases hj : j = i
      · subst j
        have hProduct : (∏ k ∈ Finset.univ.erase i, if f k = g k then (1 : ℂ) else 0) = 1 := by
          apply Finset.prod_eq_one
          intro k hk
          simp [f, g, (Finset.mem_erase.mp hk).1]
        rw [hProduct, mul_one, ite_eq_left rfl]
        simp [J, f]
      · simp [J, f, hj]
    rw [parton_impulse_current_product {g} (fun _ => 1) e (J u₁) (J u₂) f]
    · rw [Finset.sum_eq_single i]
      · simp [hAmplitude]
      · intro j _ hj
        simp [hAmplitude, hj]
      · simp
    · refine ⟨i, ?_⟩
      intro y hy
      rw [Finset.mem_singleton.mp hy]
      simp [f, g]
  unfold partonImpulseSpinResponse
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hSpinSum :
      (∑ s, ∑ t, star (partonImpulseTaggedCurrent e (v₁ s) i t) *
        partonImpulseTaggedCurrent e (v₂ s) i t) =
        (e i : ℂ) ^ 2 * ∑ s, ∑ t, star (v₁ s t) * v₂ s t := by
    simp_rw [hTagged, ← Finset.mul_sum]
  rw [hSpinSum, mul_div_assoc, ← Complex.ofReal_pow, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem parton_impulse_shell_normalization (G d : ℝ) (hd : 0 < d) :
    (Complex.I / (4 * Real.pi)) * ((↑(-2 * Real.pi * G / (2 * d)) : ℂ) * Complex.I) =
      ((G / (4 * d) : ℝ) : ℂ) := by
  have hPi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hD : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

set_option maxHeartbeats 600000 in
/-- The inclusive current-product shell limit gives Bjorken scaling and Callan–Gross. -/
theorem parton_impulse_hadronic_scaling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (w : ι → ℝ → ℝ) (v₁ v₂ : ℝ → Fin 2 → Fin 2 → ℂ)
    (a b : ℝ) (hw : ∀ i, Continuous (w i))
    (hSupport : ∀ i ξ, ξ ∉ Set.Icc a b → w i ξ = 0)
    (hv₁ : ∀ s t, Continuous (fun ξ => v₁ ξ s t))
    (hv₂ : ∀ s t, Continuous (fun ξ => v₂ ξ s t))
    (P q : Fin 1 ⊕ Fin 3 → ℝ) (hP : disDot P P = 0)
    (hPq : 0 < disDot P q) (hq : disDot q q < 0) (μ ν : Fin 1 ⊕ Fin 3)
    (hSpin : let x := -disDot q q / (2 * disDot P q)
      partonImpulseSpinResponse (v₁ x) (v₂ x) =
        2 * spinHalfPartonNumerator (fun k => x * P k) (fun k => x * P k + q k) μ ν) :
    let x := -disDot q q / (2 * disDot P q)
    let ρ := fun ξ : ℝ => ∑ i, e i ^ 2 * (ξ * w i ξ)
    Tendsto (partonImpulseHadronicResponse e w v₁ v₂ P q) (𝓝[>] 0)
      (𝓝 ((transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℝ) : ℂ)) ∧
    x * ρ x = 2 * x * (ρ x / 2) := by
  intro x ρ
  let r : ℝ → ℝ := fun ξ => ∑ i, e i ^ 2 * w i ξ
  let G : ℝ → ℝ := fun ξ => r ξ * partonImpulseSpinResponse (v₁ ξ) (v₂ ξ)
  have hR : Continuous r :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hw i)
  have hS : Continuous (fun ξ => partonImpulseSpinResponse (v₁ ξ) (v₂ ξ)) := by
    unfold partonImpulseSpinResponse
    apply Complex.continuous_re.comp
    apply Continuous.div_const
    exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      (continuous_star.comp (hv₁ s t)).mul (hv₂ s t)
  have hG : Continuous G := hR.mul hS
  have hCompact : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) ?_
    intro ξ hξ
    have hZero (i : ι) : w i ξ = 0 := hSupport i ξ hξ
    simp [G, r, hZero]
  obtain ⟨C, hC⟩ := hG.bounded_above_of_compact_support hCompact
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup G hG C hC
  have hg (ξ : ℝ) : g ξ = G ξ := rfl
  have hOut : disDot (fun k => x * P k + q k) (fun k => x * P k + q k) = 0 := by
    rw [naive_parton_shell P q x hP hPq]
    change 2 * disDot P q * (x - x) = 0
    ring
  have hTensor := spin_half_parton_tensor_decomposition P q x ρ hP hPq hq hOut
  have hAt := congrArg (fun A : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ => A μ ν) hTensor.1
  change (ρ x / (2 * x * disDot P q)) *
    spinHalfPartonNumerator (fun k => x * P k) (fun k => x * P k + q k) μ ν = _ at hAt
  have hRho : ρ x = x * r x := by
    dsimp [ρ, r]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hX : x ≠ 0 := (div_pos (neg_pos.mpr hq) (by positivity)).ne'
  have hVal : (Complex.I / (4 * Real.pi)) *
      ((↑(-2 * Real.pi * g x / (2 * disDot P q)) : ℂ) * Complex.I) =
      (transverseDISTensor P q (ρ x / 2) (x * ρ x) μ ν : ℂ) := by
    rw [parton_impulse_shell_normalization (g x) (disDot P q) hPq, hg, ← hAt]
    congr 1
    let N := spinHalfPartonNumerator (fun k => x * P k) (fun k => x * P k + q k) μ ν
    have hSpinAt : partonImpulseSpinResponse (v₁ x) (v₂ x) = 2 * N := hSpin
    change (r x * partonImpulseSpinResponse (v₁ x) (v₂ x)) / (4 * disDot P q) =
      (ρ x / (2 * x * disDot P q)) * N
    rw [hSpinAt, hRho]
    field_simp [hX, hPq.ne'] <;> ring
  have hLimit := (parton_affine_shell_jump g x (2 * disDot P q) (by positivity)).const_mul
    (Complex.I / (4 * Real.pi))
  rw [hVal] at hLimit
  refine ⟨hLimit.congr' (Eventually.of_forall fun ε => ?_), hTensor.2⟩
  unfold partonImpulseHadronicResponse
  apply congrArg (fun z : ℂ => (Complex.I / (4 * Real.pi)) * z)
  apply integral_congr_ae
  exact ae_of_all volume fun ξ => by
    dsimp only
    simp only [naive_parton_shell P q ξ hP hPq, hg, parton_impulse_tagged_spin_response, G, r, x]

end Coelestis.ParticlePhysics
