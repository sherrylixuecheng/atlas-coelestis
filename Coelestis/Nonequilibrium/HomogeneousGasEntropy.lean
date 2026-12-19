import Coelestis.Nonequilibrium.MaxwellDissipationRigidity

/-!
# NE-19 · Homogeneous H-theorem on an open time interval

Start from the weak collision equation, not an entropy balance. Assume
a positive smooth solution with locally dominated entropy derivative,
microscopic reversibility, full support and positive collision rate
almost everywhere. The velocity integral uses Lebesgue measure.
Existence and extension through vacuum are outside this statement.
-/

set_option autoImplicit false
open MeasureTheory BoltzmannGaussian Filter Set Topology
namespace Coelestis.Nonequilibrium

noncomputable def gasH (f : ℝ → Velocity3 → ℝ) (t : ℝ) : ℝ :=
  ∫ v, f t v * Real.log (f t v)

/-- Symmetry laws of the collision measure and weak evolution of the density. -/
structure GasEvolution (μ : Measure GasCollision) (K : GasCollision → ℝ)
    (s : Set ℝ) (f df : ℝ → Velocity3 → ℝ) where
  swap : GasCollision ≃ᵐ GasCollision
  rev : GasCollision ≃ᵐ GasCollision
  swap_pres : MeasurePreserving swap μ μ
  rev_pres : MeasurePreserving rev μ μ
  swap_rate : ∀ p, K (swap p) = K p
  rev_rate : ∀ p, K (rev p) = K p
  positive : ∀ᵐ p ∂μ, 0 < K p
  regular : ∀ t ∈ s, GasRegular (f t)
  swap_left : ∀ p, (swap p).1 = p.2.1
  swap_right : ∀ p, (swap p).2.1 = p.1
  swap_out : ∀ t ∈ s, ∀ p, gasOutgoing (f t) (swap p) = gasOutgoing (f t) p
  rev_in : ∀ t ∈ s, ∀ p, gasIncoming (f t) (rev p) = gasOutgoing (f t) p
  rev_out : ∀ t ∈ s, ∀ p, gasOutgoing (f t) (rev p) = gasIncoming (f t) p
  kinetic : ∀ t ∈ s, ∀ ψ : Velocity3 → ℝ,
    Integrable (fun v => df t v * ψ v) →
    Integrable (fun p => K p * (gasOutgoing (f t) p - gasIncoming (f t) p) * ψ p.1) μ →
    (∫ v, df t v * ψ v) =
      ∫ p, K p * (gasOutgoing (f t) p - gasIncoming (f t) p) * ψ p.1 ∂μ
  time : ∀ t ∈ s, ∀ v, HasDerivAt (fun r => f r v) (df t v) t
  entropy : ∀ t ∈ s, Integrable (fun v => f t v * Real.log (f t v))
  measurable : ∀ t ∈ s, AEStronglyMeasurable (fun v => df t v * (1 + Real.log (f t v))) volume
  domination : ∀ t ∈ s, ∃ U ∈ 𝓝 t, ∃ b : Velocity3 → ℝ, Integrable b ∧
    ∀ᵐ v ∂volume, ∀ r ∈ U, ‖df r v * (1 + Real.log (f r v))‖ ≤ b v
  tagged : ∀ t ∈ s, Integrable (taggedH K (gasIncoming (f t)) (gasOutgoing (f t))
    (fun p => f t p.1)) μ
  diss : ∀ t ∈ s, Integrable (fun p => K p *
    collisionEntropyPair (gasIncoming (f t) p) (gasOutgoing (f t) p)) μ

variable {μ : Measure GasCollision} {K : GasCollision → ℝ} {s : Set ℝ}
  {f df : ℝ → Velocity3 → ℝ}

/-- Differentiate H and apply the collision equation to the frozen log test. -/
theorem gasH_derivative (A : GasEvolution μ K s f df) (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (gasH f) (-collisionEntropyDissipation μ K (gasIncoming (f t))
      (gasOutgoing (f t))) t := by
  let test (r : ℝ) (v : Velocity3) := 1 + Real.log (f r v)
  have pointwise (v : Velocity3) (r : ℝ) (hr : r ∈ s) :
      HasDerivAt (fun u => f u v * Real.log (f u v)) (df r v * test r v) r := by
    have htime := A.time r hr v
    have hn := ((A.regular r hr).pos v).ne'
    refine (htime.mul (htime.log hn)).congr_deriv ?_
    dsimp [test]
    field_simp [hn]
    ring
  obtain ⟨U, hU, b, hb, hbound⟩ := A.domination t ht
  have hsNear : ∀ᶠ r in 𝓝 t, r ∈ s := hs.mem_nhds ht
  have hmeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun v => f r v * Real.log (f r v)) volume :=
    hsNear.mono fun r hr => (A.entropy r hr).aestronglyMeasurable
  obtain ⟨hInt, hDerivative⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r v => f r v * Real.log (f r v)) (F' := fun r v => df r v * test r v)
    (inter_mem hU (hs.mem_nhds ht)) hmeas (A.entropy t ht) (A.measurable t ht)
    (hbound.mono fun v hv r hr => hv r hr.1) hb
    (Eventually.of_forall fun v r hr => pointwise v r hr.2)
  have hpositive := (A.regular t ht).pos
  refine hDerivative.congr_deriv ?_
  calc
    (∫ v, df t v * test t v) =
        ∫ p, taggedH K (gasIncoming (f t)) (gasOutgoing (f t)) (fun p => f t p.1) p ∂μ :=
      A.kinetic t ht (test t) hInt (A.tagged t ht)
    _ = _ := by
      exact collision_symmetrization μ A.swap A.rev A.swap_pres A.rev_pres K
        (fun p => f t p.1) (fun p => f t p.2.1) (gasOutgoing (f t))
        (fun p => hpositive p.1) (fun p => hpositive p.2.1)
        A.swap_rate A.rev_rate (fun p => congrArg (f t) (A.swap_left p))
        (fun p => congrArg (f t) (A.swap_right p)) (A.swap_out t ht)
        (A.rev_in t ht) (A.rev_out t ht) (A.tagged t ht)

/-- Entropy is nonincreasing and is constant exactly on intervals of
Maxwellian snapshots. No assumption of zero bulk velocity is made. -/
theorem homogeneous_gas_H_theorem [μ.IsOpenPosMeasure]
    (A : GasEvolution μ K s f df) (hs : IsOpen s) (hc : Convex ℝ s) :
    AntitoneOn (gasH f) s ∧
      ((∀ t ∈ s, ∀ u ∈ s, gasH f t = gasH f u) ↔ ∀ t ∈ s, GasMaxwellian (f t)) := by
  let dissipation (t : ℝ) :=
    collisionEntropyDissipation μ K (gasIncoming (f t)) (gasOutgoing (f t))
  have derivative (t : ℝ) (ht : t ∈ s) : HasDerivAt (gasH f) (-dissipation t) t :=
    gasH_derivative A hs ht
  have dissipationNonneg (t : ℝ) (ht : t ∈ s) : 0 ≤ dissipation t := by
    have hpos := (A.regular t ht).pos
    exact collisionEntropyDissipation_nonneg μ K _ _
      (A.positive.mono fun _ hp => hp.le)
      (Eventually.of_forall fun p => mul_pos (hpos p.1) (hpos p.2.1))
      (Eventually.of_forall fun p => mul_pos (hpos _) (hpos _))
  have equilibrium (t : ℝ) (ht : t ∈ s) : dissipation t = 0 ↔ GasMaxwellian (f t) :=
    gas_dissipation_eq_zero μ K A.positive _ (A.regular t ht) (A.diss t ht)
  have entropyDrop {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) (htu : t < u) :
      ∃ r ∈ s, gasH f t - gasH f u = (u - t) * dissipation r := by
    have hsegment : Icc t u ⊆ s := hc.ordConnected.out ht hu
    have hdiff : DifferentiableOn ℝ (gasH f) (Icc t u) :=
      fun r hr => (derivative r (hsegment hr)).differentiableAt.differentiableWithinAt
    obtain ⟨r, hr, hSlope⟩ := exists_deriv_eq_slope (gasH f) htu
      hdiff.continuousOn (hdiff.mono Ioo_subset_Icc_self)
    have hrs := hsegment (Ioo_subset_Icc_self hr)
    rw [(derivative r hrs).deriv, eq_div_iff (sub_ne_zero.mpr htu.ne')] at hSlope
    exact ⟨r, hrs, by linarith only [hSlope]⟩
  refine ⟨?_, ?_⟩
  · intro t ht u hu htu
    rcases htu.eq_or_lt with rfl | hlt
    · exact le_rfl
    · obtain ⟨r, hr, hdrop⟩ := entropyDrop ht hu hlt
      apply sub_nonneg.mp
      rw [hdrop]
      exact mul_nonneg (sub_nonneg.mpr htu) (dissipationNonneg r hr)
  · constructor
    · intro hconst t ht
      have hnear : gasH f =ᶠ[𝓝 t] fun _ => gasH f t := by
        filter_upwards [hs.mem_nhds ht] with u hu
        exact hconst u hu t ht
      have hflat : HasDerivAt (gasH f) 0 t :=
        (hasDerivAt_const t (gasH f t)).congr_of_eventuallyEq hnear
      exact (equilibrium t ht).mp (neg_eq_zero.mp ((derivative t ht).unique hflat))
    · intro hmax t ht u hu
      have ordered {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x < y) :
          gasH f x = gasH f y := by
        obtain ⟨r, hr, hdrop⟩ := entropyDrop hx hy hxy
        rw [(equilibrium r hr).mpr (hmax r hr), mul_zero, sub_eq_zero] at hdrop
        exact hdrop
      rcases lt_trichotomy t u with hlt | rfl | hgt
      · exact ordered ht hu hlt
      · rfl
      · exact (ordered hu ht hgt).symm

end Coelestis.Nonequilibrium
