# Catalogue numbering

目录编号

The `stage` in [numbering.toml](../catalog/retired/numbering.toml) controls renumbering. Cite the catalogue revision with IDs. Use [crosslist](knowledge-graph.md#one-declaration-several-scientific-contexts) for a declaration shared between fields.

[numbering.toml](../catalog/retired/numbering.toml) 的 `stage` 控制重新编号。引用编号时应同时注明目录修订版本。跨领域共用同一声明时使用 [crosslist](knowledge-graph.md#one-declaration-several-scientific-contexts)。

During `curation`, append one migration batch per simultaneous change. Update inbound references in the same change. Ordinary additions to previously unused numbers need no migration. After the project owner explicitly freezes the catalogue, change the stage to `frozen` in a separate revision. New IDs remain possible, but existing numbers cannot be reassigned.

在 `curation` 阶段，每组同时生效的更改追加一个迁移批次，并在同次修改中更新指向它们的引用。使用从未用过的编号普通新增条目无需迁移。项目负责人明确冻结目录后，另用一次修订将阶段设为 `frozen`。此后仍可新增编号，但不得重新分配既有编号。

## Migration during curation

整理阶段的迁移

Append a batch to the numbering file and edit the catalogue in the same revision. This hypothetical example moves a proposition to a retired slot.

在同一修订中向编号文件追加批次并修改目录。下列假设示例把一个命题移入已退役的编号槽。

```toml
[[migration]]
reason = "Move the second proposition into the retired first slot"
reuse = ["XX-01.1"]
moves = { "XX-01.2" = "XX-01.1" }
```

- Moves take effect simultaneously, including swaps. Moving a theory preserves proposition suffixes unless a full destination is given. Preserve declarations, sources, files and kinds. Rename the theory separately.
- List retired slots in `reuse` and remove their old tombstones. Preserve child tombstones unless explicitly reused. Omit `moves` when filling a retired slot with new material.
- Check links, dependencies, citations, explanations, source locations, tests and exports. Never transfer a review signature to different content. The checker cannot update prose.
- To delete an entry outright, with no tombstone, list it in `drop`, for example `drop = ["XX-07"]`. Dropping a theory removes its propositions too, tombstones included; `drop` also removes a retired tombstone, and the dropped ID is free for reuse in the same batch. Use it only for content with no scientific value, such as a statement that concludes `True`.
- Keep batches append-only. Freeze separately after the last migration passes CI. Once frozen, retain tombstones permanently and never reopen curation.

迁移同时生效，包括编号交换。迁移理论时保留子命题后缀，除非给出完整目标编号；保留声明、来源、文件和种类，理论改名单独处理。在 `reuse` 中列出复用的退役槽并删除旧墓碑；未明确复用的子编号墓碑必须保留。用新内容填退役槽时可省略 `moves`。核对链接、依赖、引用、说明、源码位置、测试和导出；不得把审核签名转移到不同内容，检查器不能更新正文。要彻底删除条目且不留墓碑，在 `drop` 中列出，例如 `drop = ["XX-07"]`；删除理论会一并删除其命题（含墓碑）；`drop` 也可删除已退役的墓碑；被删编号在同一批次中即可复用，仅用于没有科学内容的条目，例如结论为 `True` 的陈述。批次只能追加；最后一次迁移通过 CI 后单独冻结，此后永久保留墓碑，不再重开整理阶段。

## Checks

检查

```sh
python3 scripts/check_proposition_history.py --base HEAD
python3 scripts/check_catalog.py
python3 -m unittest discover -s tests -p 'test_proposition_history.py'
```
