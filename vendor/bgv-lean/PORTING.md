# AC-12 · Averaged Borde–Guth–Vilenkin bounds

[Jean-Roch Bécart and Claude Fable 5.2](https://github.com/Jrbecart-uo/bgv-lean/blob/bbce92d9b7646c20cc9b7260251b06b0a03e782f/README.md#L10-L12)
describe the original collaboration. Bécart selected the target and Claude wrote the Lean proofs.
The upstream source is [Jrbecart-uo/bgv-lean](https://github.com/Jrbecart-uo/bgv-lean/tree/bbce92d9b7646c20cc9b7260251b06b0a03e782f)
under [Apache-2.0](LICENSE). Both files below are byte-identical to that revision.

- [BGV/General.lean](BGV/General.lean) contains
  [BGV.bgv_null_incomplete_avg](https://github.com/Jrbecart-uo/bgv-lean/blob/bbce92d9b7646c20cc9b7260251b06b0a03e782f/BGV/General.lean#L254) and
  [BGV.bgv_timelike_incomplete_avg](https://github.com/Jrbecart-uo/bgv-lean/blob/bbce92d9b7646c20cc9b7260251b06b0a03e782f/BGV/General.lean#L284).
- [LICENSE](LICENSE) is the original licence. The pinned archive has no separate NOTICE.

The only import is Mathlib. Upstream used Lean v4.32.0-rc1 and Mathlib
`2028213c0d615301c14937e52dcc899ee04481c4`. Atlas uses its existing v4.37.0-rc2
toolchain and Mathlib pin. The Lean file and proof bodies are unchanged. The
other declarations in the original module are retained with the source. The
admission selects the two averaged statements alone through
[`CoelestisImports.Admissions.AC_12`](../../CoelestisImports/Admissions/AC_12.lean).

On 2026-12-18 Atlas verified the pinned source and licence against the saved
upstream archive, built `BGV.General` and re-elaborated the source with
`lake env lean vendor/bgv-lean/BGV/General.lean`. Both selected statements
depend on `propext`, `Classical.choice` and `Quot.sound` only. They cover
the averaged bounds in the coordinate model of Sec. III. Human scientific
review is pending.
