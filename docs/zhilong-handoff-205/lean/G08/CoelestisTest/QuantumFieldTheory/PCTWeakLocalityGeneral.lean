import Coelestis.QuantumFieldTheory.PCTWeakLocalityGeneral

/-! Tests for QF-06. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open QFT

/-- Propagating witness: the massive scalar two-point model satisfies the hypotheses of the new
converse, has a nonzero two-point function and violates the zero-momentum condition. -/
example {m : ℝ} (hm : 0 < m) :
    WeakLocality 1 (massiveKGW m hm) ∧ massiveKGW m hm 2 default ≠ 0 ∧
      ¬ ZeroMomentumSpectrumCondition (massiveKGW m hm) :=
  ⟨weakLocality_of_wightmanPCT_of_spectrumCondition trivialRep (massiveKGW m hm)
      (massiveKG_forwardConeSpectrumCondition hm) (massiveKGPoincareCovariant hm)
      (massiveKGWightmanPCT hm),
    massiveKGW_twoPoint_ne_zero hm, not_zeroMomentumSpectrumCondition_massiveKGW hm⟩

/-- The sign is seen by the equivalence: the massive scalar has no PCT with factor `-1`. -/
example {m : ℝ} (hm : 0 < m) : ¬ WightmanPCT (-1) trivialRep (massiveKGW m hm) := fun h =>
  not_fermionic_weakLocality_massiveKGW hm
    ((wightmanPCT_iff_weakLocality_of_spectrumCondition trivialRep (massiveKGW m hm)
      (massiveKG_forwardConeSpectrumCondition hm) (massiveKGPoincareCovariant hm)).1 h)

end Coelestis.QuantumFieldTheory
