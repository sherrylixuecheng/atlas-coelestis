import QecCert.Propagation

/-!
# QI-107 · Binary Type II shortening at arbitrary length and coordinate

Starting with a binary Type II stabilizer state of length n+1∶
purity follows from self-duality. Apply the imported coordinate puncturing
theorem and transfer parity via the zero deleted component. The punctured
code is pure, encodes one qubit, and retains even stabilizer weights.
The proof generalizes the imported length-24 coupling argument.

QI-63 extension (appended): composing this shortening with the nonexistence implications gives
Type II shortening at all binary parameters `n, d ≥ 2`: no (pure) Type II `[[n, 1, ≥ d−1]]₂` code
implies no Type II `[[n+1, 0, ≥ d]]₂` state, and the exact-distance form (no pure exact
`[[n, 1, d−1]]₂` Type II code implies no exact `[[n+1, 0, d]]₂` Type II state), generalizing the
imported `[[23,1,9]]₂ → [[24,0,10]]₂` case. No particular code is claimed to exist or not.
-/

namespace Coelestis.QuantumInformation

open QecCert

/-- Arbitrary-coordinate Type II shortening takes a self-dual binary state to a pure one-qubit code. -/
theorem typeII_shortening_at {n d : Nat} (hd : 2 ≤ d) (p : Fin (n + 1))
    (H : Fin (1 * (n + 1 - 0)) → SympVec (Fp 2) (n + 1))
    (hcode : IsStabilizerCode (Fp 2) (Fp 2) (n + 1) 0 d H) (hType : IsTypeIIBinary H) :
    ∃ H' : Fin (1 * (n - 1)) → SympVec (Fp 2) n,
      IsPureStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧ IsTypeIIBinary H' := by
  have hpure := selfDual_stabilizerCode_isPure hcode
  obtain ⟨_, H', hPure', hSub⟩ := pure_puncturing_at (K := Fp 2) (F := Fp 2) hd p H hpure
  refine ⟨H', hPure', ?_⟩
  intro u' hu'
  obtain ⟨u, hu, hproj, rfl⟩ := (hSub u').mp hu'
  have hEven := hType u hu
  have hWeight : sympWeight u = sympWeight (punctureAt p u) := by
    conv => lhs; rw [← spliceAt_puncture_proj p u]
    rw [sympWeight_spliceAt, hproj, (sympWeight_eq_zero_iff (0 : SympVec (Fp 2) 1)).mpr rfl, Nat.add_zero]
  simpa only [hWeight] using hEven

-- ==== appended: R-QI22-QI63-QA32 (Claude Opus 5.5 medium, 2026-12-25) ==== QI-63: QI-107 composed with QI-63.2–63.4

/-- Pure Type II shortening at general binary parameters (general form of QI-63.4):
no pure Type II `[[n, 1, ≥ d-1]]₂` code implies no Type II `[[n+1, 0, ≥ d]]₂` state. -/
theorem typeII_shortening_nonexistence_pure {n d : Nat} (hd : 2 ≤ d)
    (hNo : ¬ ∃ H' : Fin (1 * (n - 1)) → SympVec (Fp 2) n,
      IsPureStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧ IsTypeIIBinary H') :
    ¬ ∃ H : Fin (1 * (n + 1 - 0)) → SympVec (Fp 2) (n + 1),
      IsStabilizerCode (Fp 2) (Fp 2) (n + 1) 0 d H ∧ IsTypeIIBinary H := by
  rintro ⟨H, hcode, hType⟩
  exact hNo (typeII_shortening_at hd 0 H hcode hType)

/-- Type II shortening at general binary parameters (general form of QI-63.2):
no Type II `[[n, 1, ≥ d-1]]₂` code implies no Type II `[[n+1, 0, ≥ d]]₂` state. -/
theorem typeII_shortening_nonexistence {n d : Nat} (hd : 2 ≤ d)
    (hNo : ¬ ∃ H' : Fin (1 * (n - 1)) → SympVec (Fp 2) n,
      IsStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧ IsTypeIIBinary H') :
    ¬ ∃ H : Fin (1 * (n + 1 - 0)) → SympVec (Fp 2) (n + 1),
      IsStabilizerCode (Fp 2) (Fp 2) (n + 1) 0 d H ∧ IsTypeIIBinary H := by
  apply typeII_shortening_nonexistence_pure hd
  rintro ⟨H', hPure', hType'⟩
  exact hNo ⟨H', pure_implies_stabilizerCode hPure', hType'⟩

/-- Exact-distance Type II shortening at general binary parameters (general form of QI-63.3):
no pure Type II `[[n, 1, d-1]]₂` code of exact distance `d-1` implies no Type II
`[[n+1, 0, d]]₂` state of exact distance `d`. -/
theorem typeII_shortening_nonexistence_exact {n d : Nat} (hd : 2 ≤ d)
    (hNo : ¬ ∃ H' : Fin (1 * (n - 1)) → SympVec (Fp 2) n,
      IsExactStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧
      IsPureStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧ IsTypeIIBinary H') :
    ¬ ∃ H : Fin (1 * (n + 1 - 0)) → SympVec (Fp 2) (n + 1),
      IsExactStabilizerCode (Fp 2) (Fp 2) (n + 1) 0 d H ∧ IsTypeIIBinary H := by
  rintro ⟨H, ⟨hcode, ⟨v₀, hLog, hWeight₀⟩⟩, hType⟩
  have hpure := selfDual_stabilizerCode_isPure hcode
  unfold IsNontrivialLogical at hLog
  simp only [↓reduceIte] at hLog
  obtain ⟨hDual₀, hNe₀⟩ := hLog
  obtain ⟨p, hActive⟩ := exists_active_coord hNe₀
  obtain ⟨_, H', hPure', hSub⟩ := pure_puncturing_at (K := Fp 2) (F := Fp 2) hd p H hpure
  have hType' : IsTypeIIBinary H' := by
    intro u' hu'
    obtain ⟨u, hu, hproj, rfl⟩ := (hSub u').mp hu'
    have hEven := hType u hu
    have hW : sympWeight u = sympWeight (punctureAt p u) := by
      conv => lhs; rw [← spliceAt_puncture_proj p u]
      rw [sympWeight_spliceAt, hproj, (sympWeight_eq_zero_iff (0 : SympVec (Fp 2) 1)).mpr rfl,
        Nat.add_zero]
    simpa only [hW] using hEven
  let w : SympVec (Fp 2) n := punctureAt p v₀
  have hWeight : sympWeight w = d - 1 := by
    have hSplit : sympWeight v₀ = sympWeight w + sympWeight (projAt p v₀) := by
      conv => lhs; rw [← spliceAt_puncture_proj p v₀]
      exact sympWeight_spliceAt p w (projAt p v₀)
    omega
  have hDual : stabDual (Fp 2) H' w := by
    intro t
    have ht : stabSubspace (Fp 2) H' (H' t) :=
      ⟨fun l => if l = t then 1 else 0, (linCombSymp_single t H').symm⟩
    obtain ⟨u, hu, hproj, hpunc⟩ := (hSub (H' t)).mp ht
    have huv : traceSympForm (K := Fp 2) u v₀ = 0 := stabDual_ortho_subspace hu hDual₀
    rw [← spliceAt_puncture_proj p u, ← spliceAt_puncture_proj p v₀,
      hproj, hpunc, traceSympForm_spliceAt, traceSympForm_zero_left, QField.add_zero] at huv
    exact huv
  -- New for general `d`: `w ∉ C'`, else `v₀ + u` would be a weight-one dual vector.
  have hNotSub : ¬ stabSubspace (Fp 2) H' w := by
    intro hw
    obtain ⟨u, hu, hproj, hpunc⟩ := (hSub w).mp hw
    have huDual := stabSubspace_subset_stabDual hpure.2.1.2 hu
    have hChar : ∀ a : Fp 2, a + a = 0 := by decide
    have hxDual : stabDual (Fp 2) H (v₀ + u) := fun i => by
      rw [traceSympForm_add_right, hDual₀ i, huDual i, QField.add_zero]
    have hxPunc : punctureAt p (v₀ + u) = 0 := by
      apply SympVec.ext <;> intro i
      · have h := congrArg (fun v => v.x i) hpunc
        change u.x (skipFin p i) = v₀.x (skipFin p i) at h
        change v₀.x (skipFin p i) + u.x (skipFin p i) = 0
        rw [h]; exact hChar _
      · have h := congrArg (fun v => v.z i) hpunc
        change u.z (skipFin p i) = v₀.z (skipFin p i) at h
        change v₀.z (skipFin p i) + u.z (skipFin p i) = 0
        rw [h]; exact hChar _
    have hxProj : projAt p (v₀ + u) = projAt p v₀ := by
      apply SympVec.ext <;> intro i
      · have h := congrArg (fun v => v.x i) hproj
        change u.x p = 0 at h
        change v₀.x p + u.x p = v₀.x p
        rw [h]; exact QField.add_zero _
      · have h := congrArg (fun v => v.z i) hproj
        change u.z p = 0 at h
        change v₀.z p + u.z p = v₀.z p
        rw [h]; exact QField.add_zero _
    have hxWeight : sympWeight (v₀ + u) = 1 := by
      rw [← spliceAt_puncture_proj p (v₀ + u), sympWeight_spliceAt, hxPunc, hxProj, hActive,
        (sympWeight_eq_zero_iff (0 : SympVec (Fp 2) n)).mpr rfl]
    have hxNe : v₀ + u ≠ 0 := by
      intro h0
      rw [h0, (sympWeight_eq_zero_iff (0 : SympVec (Fp 2) (n + 1))).mpr rfl] at hxWeight
      exact absurd hxWeight (by decide)
    have hLow := hpure.2.2 (v₀ + u) hxDual hxNe
    omega
  apply hNo
  refine ⟨H', ⟨pure_implies_stabilizerCode hPure', ⟨w, ?_, hWeight⟩⟩, hPure', hType'⟩
  unfold IsNontrivialLogical
  simp [hDual, hNotSub]


end Coelestis.QuantumInformation
