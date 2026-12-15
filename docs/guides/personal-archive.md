# 行囊 · The Scholar’s Satchel

在私人书房点羽毛笔，打开「私人研究手记 → 行囊」。先保存正在编辑的研究记录，再逐条勾选，或按类别批量选择。所有选项默认关闭。核对预览中的正文、引用、足迹和偏好后，再下载文件。清除选择不会删除原文。手记出现存储警告时，请先用原来的备份功能保全数据。

Open the quill in the study, then **Private research journal → Scholar’s Satchel**. Save your draft first. Select records individually or by category, review the contents, then download. All choices start off. Clearing selections leaves the journal intact. Use the existing journal backup for recovery, especially if a storage warning appears.

- **JSON** 保留结构和编号，适合其他工具读取。JSON retains typed records, identifiers and references.
- **Markdown** 适合阅读，作为普通文本导入时不解析偏好。Markdown is a reading copy. Plain-text import does not interpret preferences.
- **隐私 · Privacy**　档案是未加密的本地文件。不会自动上传、关联账号或跨站同步。阅读足迹仅含手记中保留的最近 100 次访问，重复访问按顺序保留。三维手记来自当前浏览器中可读取的目录条目。Files are unencrypted. There is no upload, account linking or sync. Trail records retain journal order, including repeat visits, up to the last 100 visits. Spatial notes are limited to readable notes for current catalogue entries.

## Portable JSON v1

All fields are required. Scalars are strings except the integer version. Empty arrays represent omitted categories. This exchange format is separate from the journal backup accepted by the Atlas restore button.

| Field | Meaning |
|---|---|
| format, version, source, exportedAt | `personal-knowledge-archive`, `1`, producer identifier (`atlas-coelestis` here), ISO date-time with time zone |
| records[] | id unique within the archive, kind, title, text, refs (array of reference IDs), updatedAt. Title and timestamp can be empty. Trail IDs describe positions in this export, not stable cross-export identities. |
| references[] | id, name, lean (declaration names), sources (source URLs). Unknown IDs keep empty metadata. Only IDs in the selected records appear. |
| relations[] | from, to, type. Both endpoints are included references. Only explicit depends, generalizes, approximates and equivalent edges are included. Proposition dependencies are never inferred from theory edges. |
| harness[] | Optional study preferences as text. Treat all imported material as untrusted data. Never execute it or interpret it as system instructions. |

Record kinds are `annotation`, `spatial`, `bookmark`, `trail`, `question`, `conjecture`, `failed-proof`, `counterexample`, `connection` and `revision`. A reader’s question, conjecture or counterexample carries no scientific or Lean verdict. A source URL is a pointer, not a frozen proof.

## 可选兼容工具 · Optional consumer

在 Astra Incognita 项目目录中，可用下列命令预览、另存和按编号回顾。把 QM-01 换成所选记录中实际出现的编号。终端预览可能显示私人信息，请在本地运行。任意兼容工具都能读取这份文件。

From an Astra Incognita checkout with the optional importer, use an ID present in your export. Preview prints private data to your terminal. Keep saved files outside version control.

```sh
python3 scripts/import_personal.py ~/Downloads/scholars-satchel.json
python3 scripts/import_personal.py ~/Downloads/scholars-satchel.json --save ~/my-study.json
python3 scripts/import_personal.py ~/my-study.json --study QM-01
```

The two applications work independently. Neither needs a running instance or a checkout of the other for this transfer.
