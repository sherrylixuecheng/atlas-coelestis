import CoelestisStatements.MaterialsResponse.ShockleyQueisserOpenCircuitTail
import CoelestisStatements.MaterialsResponse.ShockleyQueisserInfiniteSpectrum

/-!
# MR-15 · Global attainment in the infinite-spectrum radiative diode model

The spectrum is bounded by T e at low energies. Its integral above a gap
therefore varies continuously all the way to zero. At each gap choose
the unique optimal positive voltage. Its power tends to zero at infinity,
so a single positive reference cell excludes all sufficiently large gaps.
A lower bound on the dark current bounds the remaining optimizing voltages.
No artificial energy, gap or voltage cutoff remains in the conclusion.
This proves existence of the global maximum; it gives no numerical efficiency
or optimal gap for a particular solar spectrum.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

noncomputable def sqPhotonTail (T g : ℝ) : ℝ := ∫ e in Ioi g, planckPhotonSpectrum T e

noncomputable def sqPower (source cell gain emission g v : ℝ) : ℝ :=
  v * (gain * sqPhotonTail source g - emission * sqPhotonTail cell g * (Real.exp v - 1))

/-- Low-energy integrability includes the endpoint where the formula has a removable singularity. -/
theorem sq_integrable_at_zero {T : ℝ} (ht : 0 < T) :
    IntegrableOn (planckPhotonSpectrum T) (Ioi 0) := by
  have hi : IntegrableOn (fun _ : ℝ => T) (Ioc (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have hm : Measurable (planckPhotonSpectrum T) := by unfold planckPhotonSpectrum; fun_prop
  have hlo : IntegrableOn (planckPhotonSpectrum T) (Ioc 0 1) := by
    refine Integrable.mono' hi hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with e he
    have he0 : 0 < e := he.1
    have he1 : e ≤ 1 := he.2
    have hd : 0 < Real.exp (e / T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he0 ht))
    rw [planckPhotonSpectrum, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hd.le)]
    apply (div_le_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (e / T)) ht.le
    rw [mul_add, mul_div_cancel₀ _ ht.ne'] at h
    nlinarith
  exact (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)) ▸
    hlo.union (planck_photonSpectrum_integrableOn T 1 ht zero_lt_one)

/-- A nonnegative gap always retains positive photon mass. -/
theorem sq_tail_properties {T : ℝ} (ht : 0 < T) :
    ContinuousOn (sqPhotonTail T) (Ici 0) ∧ AntitoneOn (sqPhotonTail T) (Ici 0) ∧
      ∀ g : ℝ, 0 ≤ g → 0 < sqPhotonTail T g := by
  have hi := sq_integrable_at_zero ht
  have ha : AntitoneOn (sqPhotonTail T) (Ici 0) := by
    intro g hg k _ hgk
    apply setIntegral_mono_set (hi.mono_set (Ioi_subset_Ioi hg)) _ (ae_of_all _ fun _ he => hgk.trans_lt he)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with e he
    exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (div_nonneg (le_trans hg (le_of_lt he)) ht.le)))
  refine ⟨hi.continuousOn_Ici_primitive_Ioi, ha, fun g hg => ?_⟩
  have h := planck_photon_spectrum_tail_lower ht (le_max_right g 1)
  exact ((Real.exp_pos _).trans_le h).trans_le
    (ha hg (hg.trans (le_max_left _ _)) (le_max_left _ _))

/-- Simultaneous maximization over every nonnegative gap and reduced voltage.
The diode optimum obeys its stationary equation, and the attained power is positive. -/
theorem sq_global_power_maximum (source cell gain emission : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (1 + v) * Real.exp v = 1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      0 < sqPower source cell gain emission g v ∧
      ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u ≤ sqPower source cell gain emission g v := by
  obtain ⟨cs,asrc,ps⟩ := sq_tail_properties hs
  obtain ⟨cc,ac,pc⟩ := sq_tail_properties hc
  let G := fun g => gain * sqPhotonTail source g
  let D := fun g => emission * sqPhotonTail cell g
  let P := sqPower source cell gain emission
  have posD (g) (h : 0 ≤ g) : 0 < D g := mul_pos he (pc g h)
  have opt (g : ℝ) : ∃ v : ℝ, 0 < v ∧ (1 + v) * Real.exp v = 1 + G (max 0 g) / D (max 0 g) ∧
      0 < P (max 0 g) v ∧ ∀ u : ℝ, 0 ≤ u → P (max 0 g) u ≤ P (max 0 g) v := by
    have hp := posD _ (le_max_left 0 g)
    obtain ⟨v,hv,_,eqv,out,uniq⟩ := radiative_diode_optimum (G (max 0 g)) (D (max 0 g))
      (mul_pos hg (ps _ (le_max_left _ _))) hp
    refine ⟨v,hv,eqv,?_,fun u hu => ?_⟩
    · exact lt_of_lt_of_eq (mul_pos (mul_pos hp (Real.exp_pos _)) (pow_pos hv 2)) out.symm
    · by_cases huv : u = v
      · exact le_of_eq (congrArg _ huv)
      · exact (uniq u hu huv).le
  choose v hv using opt
  have H (g : ℝ) (h : 0 ≤ g) : 0 < v g ∧ (1 + v g) * Real.exp (v g) = 1 + G g / D g ∧
      0 < P g (v g) ∧ ∀ u : ℝ, 0 ≤ u → P g u ≤ P g (v g) := by
    simpa only [max_eq_right h] using hv g
  have hlim : Tendsto (fun g => P g (v g)) atTop (𝓝 0) :=
    shockley_queisser_planck_power_tendsto_zero source cell gain emission hs hc hg.le he v
      (fun g h => (H g (zero_le_one.trans h)).1.le)
      (fun g h => (H g (zero_le_one.trans h)).2.2.1.le)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (H 0 le_rfl).2.2.1))
  let L := max 0 R
  have hL : 0 ≤ L := le_max_left _ _
  let B := G 0 / D L
  have bound (g : ℝ) (h : g ∈ Icc 0 L) : v g ≤ B := by
    have hv0 := (H g h.1).1
    have hstat := (H g h.1).2.1
    have he1 := Real.one_le_exp_iff.mpr hv0.le
    have hvg : v g ≤ G g / D g := by nlinarith
    exact hvg.trans (div_le_div₀ (mul_nonneg hg.le (ps 0 le_rfl).le)
      (mul_le_mul_of_nonneg_left (asrc (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.1) h.1) hg.le)
      (posD _ hL) (mul_le_mul_of_nonneg_left (ac (mem_Ici.mpr h.1) (mem_Ici.mpr hL) h.2) he.le))
  let S := Icc 0 L ×ˢ Icc 0 B
  have cP : ContinuousOn (fun x : ℝ × ℝ => P x.1 x.2) S := by
    have s : ContinuousOn (fun x : ℝ × ℝ => sqPhotonTail source x.1) S :=
      cs.comp continuousOn_fst (fun _ hx => hx.1.1)
    have c : ContinuousOn (fun x : ℝ × ℝ => sqPhotonTail cell x.1) S :=
      cc.comp continuousOn_fst (fun _ hx => hx.1.1)
    exact continuousOn_snd.mul ((s.const_mul gain).sub ((c.const_mul emission).mul
      ((Real.continuous_exp.comp continuous_snd).sub continuous_const).continuousOn))
  have start : (0,v 0) ∈ S := ⟨⟨le_rfl,hL⟩,(H 0 le_rfl).1.le,bound 0 ⟨le_rfl,hL⟩⟩
  have compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨x,hx,hmax⟩ := compact.exists_isMaxOn ⟨_,start⟩ cP
  change ∀ ⦃y : ℝ × ℝ⦄, y ∈ S → P y.1 y.2 ≤ P x.1 x.2 at hmax
  have hx0 := H x.1 hx.1.1
  refine ⟨x.1,v x.1,hx.1.1,hx0.1,hx0.2.1,hx0.2.2.1,fun b u hb hu => ?_⟩
  have hcomp : P b (v b) ≤ P x.1 x.2 := by
    by_cases h : b ≤ L
    · have hbL : b ∈ Icc 0 L := ⟨hb, h⟩
      have hp : (b, v b) ∈ S := ⟨hbL, (H b hb).1.le, bound b hbL⟩
      exact @hmax (b, v b) hp
    · have htail : P b (v b) < P 0 (v 0) := hR b ((le_max_right 0 R).trans (lt_of_not_ge h).le)
      exact htail.le.trans (@hmax (0, v 0) start)
  exact ((H b hb).2.2.2 u hu).trans (hcomp.trans (hx0.2.2.2 x.2 hx.2.1))

/-- Dividing by any fixed positive incident power preserves the joint optimum. -/
theorem sq_global_efficiency_maximum (source cell gain emission incident : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission)
    (hi : 0 < incident) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧ 0 < sqPower source cell gain emission g v / incident ∧
      ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u / incident ≤
          sqPower source cell gain emission g v / incident := by
  obtain ⟨g,v,hg0,hv,_,hp,hm⟩ := sq_global_power_maximum source cell gain emission hs hc hg he
  exact ⟨g,v,hg0,hv,div_pos hp hi,fun b u hb hu =>
    div_le_div_of_nonneg_right (hm b u hb hu) hi.le⟩

end Coelestis.MaterialsResponse
