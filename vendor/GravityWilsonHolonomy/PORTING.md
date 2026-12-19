# Wilson path holonomy

[Pinned upstream source](https://github.com/StevenHrovat/gravity/tree/eac8371b16fbb7cab3f97c3c9721b2c660db8506) at the author tag `d6-full`. The pinned root Apache-2.0 licence and the original headers are retained, including the Michael R. Douglas attribution in the lattice dependency. The [formal subproject toolchain](https://github.com/StevenHrovat/gravity/blob/eac8371b16fbb7cab3f97c3c9721b2c660db8506/docs/mass-gap/formal/lean-toolchain) is Lean v4.34.0.

- Dependency · [AreaLaw/Lattice.lean](https://github.com/StevenHrovat/gravity/blob/eac8371b16fbb7cab3f97c3c9721b2c660db8506/docs/mass-gap/formal/AreaLaw/Lattice.lean)
- Selected · [AreaLaw/WilsonLoop.lean](https://github.com/StevenHrovat/gravity/blob/eac8371b16fbb7cab3f97c3c9721b2c660db8506/docs/mass-gap/formal/AreaLaw/WilsonLoop.lean)

Both modules are byte-for-byte upstream. The Lake target uses upstream implicit-argument settings. The lattice module also contains auxiliary Haar measure definitions. The Wilson loop module also contains plaquette and rectangle identities.

With Atlas Lean v4.37.0-rc2, `pathHol_gauge_covariant` and `wilsonLoop_gauge` elaborate and depend only on `propext`, `Classical.choice` and `Quot.sound`.
