# books/ —— 各卷成书源码与构建目录

> 一书一目录，各自独立构建。改写任何一卷前，先读 **[`AGENTS.md`](AGENTS.md)**（成书正文与跨书体例唯一规范源）及 **[`../meta/当前状态.md`](../meta/当前状态.md)**（唯一流出版边界与三层署名分工）。
> 查世界观事实读 [`../worldview/`](../worldview/)；查档号与硬数据读 [`../archives/`](../archives/)，无须翻阅他书 `.tex` 源码；XeLaTeX 排错见 [`../docs/排版与写作手册.md`](../docs/排版与写作手册.md)。

---

## 各卷目录总览

| 目录 | 书名 | 体裁与著者 | 当前状态与视角边界 |
|---|---|---|---|
| [`field/`](field/) | 《记忆消除场通论》 | 数理唯象专著 · 李文亚（中文原著） | 初稿审校中（85 页，未流出）；严守 2024.1 唯象黑箱与地月实证边界，不越界展开重启全史或单文明奇技（详 [`field/SETTING.md`](field/SETTING.md)） |
| [`guanghan/`](guanghan/) | 《月之都——〈广寒宫残简〉辑佚与考释》 | 辑佚＋考释 · ［俄］巴兰尼科夫 辑校 | 已成书（79 页，未流出）；凡三十七片残简未载之传世人名与场物理一概不写（详 [`guanghan/SETTING.md`](guanghan/SETTING.md)） |
| [`mooncity/`](mooncity/) | 《月之都——记一个不想变化的文明》 | 月面概论 · ［日］太田顺也 著 | 已成书（106 页，未流出）；覆盖月面正背面与落地余波，不引《战争的雷霆》、不解释场机理（详 [`mooncity/SETTING.md`](mooncity/SETTING.md)） |
| [`warthunder/`](warthunder/) | 《战争的雷霆——记一种可能的中国历史》 | 通史重构 · ［俄］巴兰尼科夫 著 | 目录内 68 页稿作旧底本留档（中文第 3 版提交 `6fd71563` 为全仓唯一流出本，原文锁定）；新编计划见 [`../plans/books/warthunder-新编.md`](../plans/books/warthunder-新编.md) |

---

## 本地构建与验收

```bash
cd books/<卷目录>
./build.sh
```

- 每卷必须至少运行三遍 `xelatex`（`build.sh` 已固化）；验收红线：**未解析引用 = 0、缺字 = 0、Overfull = 0**。
- PDF 不入库，推送源码后由 CI 增量构建并发布至 GitHub Release；本地取回用 `../scripts/fetch-pdfs.sh`。
- 调整章节跨页后，用 `python3 ../scripts/build-index.py <卷目录>` 核校书末索引页码。
