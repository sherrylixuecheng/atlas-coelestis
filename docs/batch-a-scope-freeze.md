# Batch A scope freeze and coverage matrix

Date: 2026-12-20

This document freezes the first four upgrade candidates from
[`partial-upgrade-plan.md`](partial-upgrade-plan.md). It records the scope that
can honestly be completed from the current artifacts. It does not promote a
parent catalogue entry, change proposition IDs, or modify Lean files.

## Decision summary

| Parent | Frozen deliverable | Current decision | Main blocker |
|---|---|---|---|
| FL-06 | Explicit Cartesian Stokes field outside a sphere | Closest to a scope-closed result | Fresh verification, far-field statement, human review and Linux comparator |
| PS-15 | Finite-dimensional nonpolar, nonchiral director-gradient classification plus Cartesian-box boundary flux | Create a bounded-domain version | General-domain boundary theorem, defects and chiral term |
| PL-11 | Local axisymmetric Grad–Shafranov balance on a transverse connected-flux domain | Keep parent `proved-partial`, retain PL-41 as scoped child | Assembly is not complete, global flux surfaces, critical points and axis |
| BS-20 | Finite-dimensional abstract strain stress and separate discrete periodic-ring version | Keep parent `proved-partial`, split scoped descendants | No physical continuum many-electron Hamiltonian, form domain or thermodynamic limit |

The frozen deliverables are narrower versions of the parent theories. They must
not be presented as proofs of the unrestricted historical statements.

## FL-06 — Stokes drag

### Frozen scope

Given a positive sphere radius and viscosity, use the explicit classical
Cartesian exterior Stokes field. Prove the stated momentum equation,
incompressibility, no-slip boundary condition and uniform far-field condition,
then prove that the surface traction integrates to `6π μ a U e`.

### Coverage matrix

| Component | Current artifact | Status |
|---|---|---|
| Explicit field and radial equations | `Coelestis/ContinuumMechanics/StokesSphereTraction.lean` | Present |
| Statement contract | `CoelestisStatements/ContinuumMechanics/StokesSphereTraction.lean` | Present |
| Known-answer tests | `CoelestisTest/ContinuumMechanics/StokesSphereTraction.lean` | Present |
| Public conclusions | four registered field, PDE, boundary and traction results | Present according to queue |
| Verification | targeted Lake, allowed-axiom audit, local comparator | Recorded as passed |
| Remaining gate | precise far-field limit, human statement review, Linux sandbox comparator | Pending |

The exterior-flow uniqueness theorem and a general exterior-domain theorem are
separate work. They are not prerequisites for this explicit-field version.

**Upgrade decision:** do not create a duplicate child merely to rename the
current result. Finish the stated explicit-field version first. Create a new
version only for the far-field limit or uniqueness theorem.

## PS-15 — Frank elastic free energy

### Frozen scope

Work on the finite-dimensional space of director gradients for a nonpolar,
nonchiral nematic with the identification `n ~ -n`. Include the invariant
classification and the integrated saddle-splay flux formula on Cartesian boxes.
Do not include defects, chiral `q₀` terms or general-domain boundary formulas.

### Coverage matrix

| Component | Current artifact | Status |
|---|---|---|
| Pointwise invariant classification | Frank director-axis-invariance module and companion entries | Present as scoped results |
| Equal-constant identity | `PS-28.1` | Registered companion result |
| Cartesian-box saddle-splay flux | `PS-110.1`, `PS-110.2` | Registered companion results |
| Statement and tests | Frank-related statement/test files | Present, but each declaration must be checked separately |
| General boundary theorem | arbitrary domains | Open |
| Physical extensions | chiral nematics and defects | Open |
| Verification gate | human scientific review and current comparator evidence | Pending per individual entry |

**Upgrade decision:** freeze a finite-dimensional plus Cartesian-box version as
a new scoped child. Keep the historical PS-15 parent partial until the general
boundary and omitted physical sectors are addressed.

## PL-11 — Grad–Shafranov equation

### Frozen scope

On an open meridional domain, assume positive radius and permeability, a
nonzero transverse flux gradient, and connected flux level sets. Under the
supplied cylindrical field and curl jets, prove the local meridional force
balance and the resulting Grad–Shafranov equation. Prove flux-function behavior
only under the stated connected-level-set hypotheses.

### Coverage matrix

| Component | Current artifact | Status |
|---|---|---|
| Local force-balance reduction | `PL-29.1` | Registered scoped result |
| Flux-function chart and connected levels | `PL-41.1`–`PL-41.4` | Draft/registered according to current records, must be checked per declaration |
| Parent statement | `PL-11` | Remains `proved-partial` |
| Assembly | Grad–Shafranov flux-function assembly | Not complete, includes an outstanding proof obligation |
| Global surfaces | closed nested surfaces and global construction | Open |
| Singular geometry | critical points and magnetic axis regularity | Open |
| Verification gate | direct tests, current build/comparator receipts, human review | Pending or incomplete |

**Upgrade decision:** do not create another child for the same local scope.
Retain PL-41 as the versioned local result. Upgrade only after the assembly
obligation is closed and all declarations have direct tests and verification
records. Global magnetic surfaces remain outside this version.

## BS-20 — Nielsen–Martin quantum stress

### Frozen scope

Separate two deliverables.

1. **Abstract finite-dimensional stress.** A bounded operator family with an
   explicit `C²` dependence, an isolated nondegenerate eigenbranch, a fixed
   form domain where required, and explicitly stated scaling hypotheses.
2. **Discrete periodic model.** A finite reciprocal-mode or tight-binding ring
   with scalar/hydrostatic strain and a fixed finite feasible set.

Neither deliverable is the continuous periodic many-electron Nielsen–Martin
theorem.

### Coverage matrix

| Component | Current artifact | Status |
|---|---|---|
| Local Hellmann–Feynman and tensor stress | `QuantumStress.lean`, including `BS-26` results | Finite-dimensional result present |
| Fixed form-domain branch | `FormDomainStress.lean` | Draft module, needs fresh targeted verification |
| Reciprocal-mode dilation and virial | `PeriodicDilationVirial.lean` | Finite-mode abstract result, needs fresh targeted verification |
| Periodic tight-binding ring | `PeriodicRingStress.lean`, `BS-29` | Discrete scoped result with prior local comparator receipt |
| Physical continuum Hamiltonian | periodic many-electron operator, domain and Ewald construction | Not covered |
| Thermodynamic and occupancy results | many-electron ground state and limit | Not covered |
| Basis-set correction | Pulay stress | Not covered |
| Verification gate | proposition/module reconciliation, fresh builds, human review and sandbox comparator | Pending |

**Upgrade decision:** keep BS-20 `proved-partial`. If numbering permits, create
two scoped descendants for the abstract finite-dimensional and discrete
periodic versions. Otherwise keep BS-26 and BS-29 as the independently owned
children and make their scope explicit. Do not upgrade BS-20 to full based on
the current abstract scaling hypotheses.

## Common verification gates

Before any parent status change, each frozen version must have:

1. a statement, proof and test file for every proposition;
2. an explicit source or local-author record;
3. a targeted build and permitted-axiom audit;
4. an accepted comparator result, with Linux sandbox status recorded separately;
5. a human scientific review of the frozen scope;
6. synchronized catalogue, proposition-review and proof-queue entries.

The current reports are scope audits only. They do not certify a new proof, a
full Lake build, a Linux sandbox comparator, or human scientific approval.
