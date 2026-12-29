## Summary · 改动说明

<!-- Briefly describe what this PR changes, which catalogue IDs or files are affected, and why. 请说明改动内容、涉及的条目或文件及原因。 -->

- Related catalogue / proposition ID(s) · 相关理论或命题编号
- Related issue (if any) · 相关议题（如有）

## Type of change · 改动类型

- [ ] Scientific review, missing hypothesis, citation (`catalog/`, `catalog/refs/`, `catalog/explain/`) · 科学审阅、缺失假设或文献
- [ ] Lean statement, test, or proof (`CoelestisStatements/`, `CoelestisTest/`, `Coelestis/`, `CoelestisShared/`) · Lean 陈述、测试或证明
- [ ] Third-party Lean port (`vendor/` + `PORTING.md` + `docs/imports.md`) · 第三方 Lean 移植
- [ ] Front end, design, or documentation (`site/`, `docs/`, `README*`) · 前端、设计或文档

## Verification · 核查记录

Please report honestly what ran and what remains pending (see `CONTRIBUTING.md` and `AGENTS.md`).

请如实记录已执行与尚待完成的检查，详见 `CONTRIBUTING.md` 和 `AGENTS.md`。

- [ ] `python3 scripts/check_catalog.py` · 核查目录
- [ ] `python3 scripts/check_proposition_history.py --base HEAD` (if `propositions` changed) · 命题有变时核对编号历史
- [ ] `bash scripts/check.sh` · 运行轻量检查
- [ ] Lean build (`lake build`, `lake build CoelestisShared`, `lake build CoelestisStatements`, zero `sorry` in `Coelestis/`, `CoelestisShared/` and `CoelestisTest/`, no new `axiom`) · 构建证明、共享模块与陈述，证明、共享模块和测试中不得有 `sorry`，不得新增 `axiom`
- [ ] `python3 scripts/comparator.py --run <ID>` (note whether Linux sandboxed or macOS `--no-sandbox`) · 注明 Linux 沙箱或 macOS 无沙箱
- [ ] Site check (`python3 scripts/export_sky.py`, `python3 scripts/check_site_data.py`, local browser console clean) · 导出并核查网站数据，确认本地浏览器控制台无错误

## Provenance & AI disclosure · 来源与署名

- [ ] Citations in `ref` are verified against DOI / arXiv / ISBN (never from memory). · 用 DOI、arXiv 或 ISBN 核实引用，不凭记忆填写
- [ ] Third-party code retains its licence and attribution; porting edits are recorded in `PORTING.md`. · 保留第三方许可和署名，在 `PORTING.md` 记录改动
- [ ] If AI assisted with statements or proofs, `by` / working notes record it accurately without guessing models. · 如有 AI 协助，按实际情况记录证明作者和工作说明，不猜测模型
- [ ] Generated files were produced by scripts, not hand-edited. · 通过脚本生成文件，未手工修改
