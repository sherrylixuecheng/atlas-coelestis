# Online and metadata audit for QI-125, SS-11, and four literature gaps

Date: 2026-12-19

This is an audit note only. It does not change catalogue status, proof-queue claims, proposition IDs, or authorship.

## QI-125

The local parent remains `proved-partial`. Its open obligations are arbitrary commuting-row elimination with pivot preservation, preparation-circuit synthesis from arbitrary generators, and the full bit-complexity interface. The local child `QI-137` is the finite row-echelon result with supplied row circuits and pairwise disjoint active supports. The exact local declarations are `Coelestis.QuantumInformation.GkTableau.synthesize` and its capacity-bound companion in `Coelestis/QuantumInformation/StabilizerTableauSynthesis.lean`. The local proof is built as a derived child and does not close the parent.

An external Lean formalization was found at [yezhuoyang/GottesmanKnillLean](https://github.com/yezhuoyang/GottesmanKnillLean). Its README describes declarations `gottesman_knill`, `gottesman_knill_unique`, `tableauSpace`, `simulationCost`, and `gottesman_knill_complexity`, with a circuit-input model and axiomatized unitary/state interfaces. The repository page identifies an MIT license and shows three commits, but the exact commit hash was not retrievable through the available metadata endpoint in this pass. The repository's theorem is therefore a related formalization, not an exact import candidate for QI-125. It has different data structures, axiomatized physical layers, and a circuit-input main theorem rather than arbitrary-generator tableau synthesis. Local status remains proved-partial.

## SS-11

The local parent remains `proved-partial`. The local artifacts cover Selling reduction and selected orthorhombic, tetragonal, rhombohedral/hexagonal, and monoclinic centering cases. `SS-41` and `SS-11.3` are scope-closed assemblies. No exact external Lean declaration for the fourteen three-dimensional Bravais classification was located in the searched public repositories. The nearby formalization results found online concern general lattice mathematics or unrelated crystallographic code, so there is no verified import candidate. The local declarations remain the authoritative artifacts for this audit. No external repository, commit, or license is recorded for SS-11 because no exact candidate was found.

## PT-18

Cahn's metadata is confirmed. John W. Cahn, “On spinodal decomposition,” *Acta Metallurgica* 9(9), 795–801 (1961), DOI [10.1016/0001-6160(61)90182-1](https://doi.org/10.1016/0001-6160(61)90182-1). The abstract explicitly says that elastic energy alters the spinodal criterion when molar volume changes with composition. The source metadata does not by itself verify the catalogue's parametrization `2 eta^2 Y`. The catalogue note should continue to mark that coefficient as unchecked against the original derivation.

## MR-48

The two candidate sources are distinct and should not be conflated. N. F. Mott, “The Resistance and Thermoelectric Properties of the Transition Metals,” *Proceedings of the Royal Society A* 156, 368–382 (1936), DOI [10.1098/rspa.1936.0154](https://doi.org/10.1098/rspa.1936.0154). The paper metadata and text identify the thermoelectric-power discussion. The related book is N. F. Mott and H. Jones, *The Theory of the Properties of Metals and Alloys*, Clarendon Press, 1936, with bibliographic confirmation from the [CiNii record](https://ci.nii.ac.jp/ncid/BB28781420.amp?l=en).

M. Cutler and N. F. Mott, “Observation of Anderson Localization in an Electron Gas,” *Physical Review* 181, 1336–1340 (1969), DOI [10.1103/PhysRev.181.1336](https://doi.org/10.1103/PhysRev.181.1336). Its abstract explicitly discusses thermoelectric power in localized and nonlocalized regimes. This is a later localization application, not the 1936 transition-metal thermoelectric derivation. The metadata gap can therefore be filled with Mott 1936 for the historical thermoelectric source, while Cutler–Mott 1969 is a separate application candidate if the intended statement is about localization.

## CM-64

Euler's rotation-axis source is Leonhard Euler, “Du mouvement de rotation des corps solides autour d’un axe variable,” *Mémoires de l’Académie des Sciences de Berlin* 14, 154–193 (1758). The [Berkeley rotations bibliography](https://rotations.berkeley.edu/bibliography/) gives the title, venue, pages, and year. Euler's later 1775 work is also associated with the finite-rotation theorem, but the 1758 memoir is the appropriate historical source for the rotation-axis/principal-axis context.

The parallel-axis theorem is historically attributed to Christiaan Huygens in *Horologium Oscillatorium* (1673) and later generalized/popularized by Jakob Steiner. The [Georgia Tech Physics Book summary](https://www.physicsbook.gatech.edu/Parallel_axis_theorem) records this Huygens–Steiner attribution. The catalogue should cite both Huygens 1673 and Steiner as historical attributions if its reference table has suitable records. This does not require a CM-02 dependency edge by itself.

## Kelvin–Helmholtz coefficient convention

The coefficient is convention-dependent. A common stellar-structure convention uses the gravitational binding-energy scale `GM^2/(R L)`. Other presentations use the virial-theorem thermal reservoir and write `GM^2/(2 R L)`, or include a structure constant such as `alpha`. A polytropic collapse derivation can yield `3/7` multiplying `GM^2/(R L)`. The [Kippenhahn–Weigert discussion summarized in the literature](https://npg.copernicus.org/preprints/npg-2020-49/npg-2020-49.pdf) supports the gravitational-energy scale, while the stellar-structure notes [here](https://www.astro.ncu.edu.tw/~wchen/Courses/StellarStr/05.structure.pdf) show the virial-theorem `1/2` convention. The coefficient must therefore be recorded together with the energy reservoir and structural model. A bare “Kippenhahn–Weigert coefficient” is underspecified.

## Audit decision

QI-125 and SS-11 remain local, partial, and non-imported. The external Gottesman repository is related but not declaration-compatible for direct admission. PT-18 needs a coefficient check against the original Cahn derivation. MR-48 should distinguish Mott 1936 from Cutler–Mott 1969. CM-64 should record Euler 1758 and Huygens 1673/Steiner as separate historical attributions. Kelvin–Helmholtz entries must state their coefficient convention and energy reservoir before a metadata update is registered.
