# scripts/ —— 环境配置与工程校验脚本

本目录存放本地环境搭建、成品取回与成书索引校验脚本：

| 脚本 | 用途 | 常用命令 |
|---|---|---|
| [`setup-tex.sh`](setup-tex.sh) | 安装本地用户态 TeX 宏包至 `texmf/`（勿手工修改生成的 `texmf/`） | `./scripts/setup-tex.sh` |
| [`fetch-pdfs.sh`](fetch-pdfs.sh) | 核对最新提交与 GitHub Release 版本，一致时取回各卷 CI 成品 PDF | `./scripts/fetch-pdfs.sh --check` / `--wait 300` / `--force` |
| [`field-proofs.py`](field-proofs.py) | 为《记忆消除场通论》打包、嵌入并回读校验 Lean 4 证明附件 `FieldModel.zip`（由 `books/field/build.sh` 自动调用） | `python3 scripts/field-proofs.py check books/field/记忆消除场通论.pdf` |
| [`build-index.py`](build-index.py) | 按实际编译 PDF 页码核校并回填书末 `\idx{词条}{页码}` 索引 | `python3 scripts/build-index.py books/mooncity [--write]` |
| [`check-docs.py`](check-docs.py) | 校验全仓 Markdown 相对链接、`§` 节次、表格列数、档号覆盖率与世界观层边界 | `python3 scripts/check-docs.py [--strict] [--json]` |

> 详细参数、退出码与 CI 增量构建路径说明见 [`../docs/排版与写作手册.md`](../docs/排版与写作手册.md) §3–4。
