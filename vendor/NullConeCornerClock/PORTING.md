# NullConeCornerClock selection

The unchanged [QGFormal/Corner.lean](https://github.com/shankch/null-cone-gravity-finiteness/blob/162cd57abb7e53d94b74db96c8f9699277074760/formal/QGFormal/QGFormal/Corner.lean) comes from Shashank Chaurasia's [fixed public commit](https://github.com/shankch/null-cone-gravity-finiteness/tree/162cd57abb7e53d94b74db96c8f9699277074760). The upstream [MIT licence](LICENSE) covers the code in `formal/`. The draft manuscript is separately licensed CC BY 4.0 and remains outside this selection.

The upstream formal subproject uses Lean v4.36.0. The original module builds on Atlas Lean and Mathlib v4.37.0-rc2 with one Mathlib deprecation warning. Verify with `lake build NullConeCornerClock CoelestisImports.Admissions.GR_39`. The four catalogued declarations print only `propext`, `Classical.choice` and `Quot.sound`.
