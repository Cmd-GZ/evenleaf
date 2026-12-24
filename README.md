# Evenleaf：异端史料与文明起源重构计划

> 一套虚构的伪学术专著丛书与世界观设定集。书中人物、档案编号、考释推演与史料重构均属虚构创作。

---

## 快速入口

- **第一次来，想 5 分钟看懂这个世界** → 先读 [**`worldview/README.md`**](worldview/README.md)（核心机制、两万年总时间轴与推荐阅读路线），遇到陌生概念随时查 [**`worldview/术语表.md`**](worldview/术语表.md)。
- **想直接看成品伪学术专著 PDF** → 见下方「[已成书目](#已成书目)」表格直接下载最新构建。
- **参与设定推演、考据登记、写书或 AI 协作** → 先读总纲 [**`AGENTS.md`**](AGENTS.md)，再按任务进入对应目录的 `AGENTS.md` 与 `README.md`。

---

## 简介

本仓库维护 **Evenleaf** 世界观及配套十六开跨国开放式伪学术丛书《**异端史料与文明起源重构丛书**》（由跨国异常文献托管机构 **VFS 基金会**国际编委会统筹，采取「VFS 基金会 ＋ 各国大学出版社／学术书局」联合出版及 VFS 日内瓦出版部直刊双线模式）。全套作品以各国文博／考古编目、冷战与现代科研档案及多语异常文献为外壳，围绕太阳系**目前已知的四轮生态重启**与**记忆消除场**两大底层物理规律，通过数理唯象建模、文献计量统计、简牍泥板辑佚、轨道测绘、湖底岩芯与同位素分析，重构跨越**秘封时代与月之都、神代虚数空间与五大核心、古代西亚巴比伦自动化体系，以及中国史商周秦唐明清**的虚构史学体系。

全书使用 XeLaTeX 排版（185 × 260 mm，十六开），各册均含完整封面、扉页、版权页、目录、档案框、脚注、图版、附录与索引。

---

## 已成书目

本丛书为**开放式不编号辑刊**（随档案整理进度陆续出版，各册独立成书，不设固定总卷数；仅已流出的《战争的雷霆》中文第 3 版保留早期「远东异端史料……第 VII 卷」初编目痕迹）。目前附带成品 PDF 的有四册：

| 书名 | 著者／辑校 | 译者 | 状态 | 成品 |
|---|---|---|---|---|
| **记忆消除场通论** | 李文亚 | —（中文原著） | 初稿审校中，85 页，八章三附录（2024 年 1 月） | [PDF](https://github.com/Cmd-GZ/evenleaf/releases/latest/download/field.pdf) |
| **月之都——〈广寒宫残简〉辑佚与考释** | ［俄］巴兰尼科夫 辑校 | 李文亚、张建国 | 已成书，79 页（2024 年 9 月） | [PDF](https://github.com/Cmd-GZ/evenleaf/releases/latest/download/guanghan.pdf) |
| **月之都——记一个不想变化的文明** | ［日］太田顺也 | 孙笑川、李文亚 | 已成书，106 页，十二章（2024 年 12 月） | [PDF](https://github.com/Cmd-GZ/evenleaf/releases/latest/download/mooncity.pdf) |
| **战争的雷霆——记一种可能的中国历史**（新编待重写） | ［俄］巴兰尼科夫 | 李文亚、张建国 | 旧版留档，68 页（[新编计划](plans/books/warthunder-新编.md)） | [PDF](https://github.com/Cmd-GZ/evenleaf/releases/latest/download/warthunder.pdf) |

- 《记忆消除场通论》为首册中文原著与 VFS 日内瓦出版部直刊本，承接索科洛夫文献学实证与卡尔达舍夫未刊手稿，建立记忆消除场的唯象数理框架与算符动力学；
- 《月之都——〈广寒宫残简〉辑佚与考释》专治静海七号出土三十七片小篆残简的文字转写、校记、语译与考释；
- 《月之都——记一个不想变化的文明》合参背面轨道影像、湖底岩芯与地面遗物，作全月面与落地余波的十二章概论；
- 《战争的雷霆——记一种可能的中国历史》现存源码作旧底本留档（中文第 3 版提交 `6fd71563` 为全仓唯一流出版本，原文锁定），新编将据重撰俄文稿另译。

完整书目与跨书互引关系见 [`meta/丛书书目.md`](meta/丛书书目.md)。

---

## 目录结构

```text
worldview/     1. 世界本体：上帝视角下的底层物理规律与各文明历史因果主干（含 drafts/ 草案）
archives/      2. 考据与硬数据：全仓虚构档号总注册表、物证清单与精密复原参数（写书查表专用）
meta/          3. 出版与学术界档案：书目、出版字段、ISBN、人物履历与唯一流出版记录
plans/         4. 创作计划与待解清单：全仓设定逻辑缺环（sorry）、新书企划与重编方案
books/         5. 成书工程：各卷独立 LaTeX 源码、单卷 SETTING.md 与构建脚本
shared/        丛书共用 LaTeX 版式与封面基座
docs/          XeLaTeX 排版陷阱排查与编写手册
scripts/       TeX 环境安装、索引页码校验与成品 PDF 取回脚本
```

---

## 构建与取回 PDF

各卷互不耦合，进入对应目录执行 `./build.sh` 即可完成三遍 XeLaTeX 编译并输出分发 PDF：

```bash
cd books/field      # 或 books/mooncity、books/guanghan、books/warthunder
./build.sh
```

环境依赖 XeLaTeX、`ctex`、Noto Serif/Sans CJK SC 与 JetBrains Maple Mono 字体；验收标准为未解析引用 = 0、缺字 = 0、Overfull = 0。推送 `.tex`、`shared/` 或 `build.sh` 至主分支后，[`.github/workflows/render.yml`](.github/workflows/render.yml) 会按变动范围增量并行重编对应卷目，并将全套成品统一发布到 [Releases](https://github.com/Cmd-GZ/evenleaf/releases/latest)。

不想本地编译时，可用 [`scripts/fetch-pdfs.sh`](scripts/fetch-pdfs.sh) 取回 CI 成品：

```bash
./scripts/fetch-pdfs.sh --check    # 检查本地提交与最新 Release 是否对齐
./scripts/fetch-pdfs.sh            # 对齐后下载成品至各卷目录
./scripts/fetch-pdfs.sh --wait 300 # 若 CI 正在运行则等待，最多 300 秒
```

`--force` 可跳过版本核对直接下载最新构建；改动 `SETTING.md`、`worldview/`、`archives/` 等非构建输入文档不会触发重编。

---

## 许可

本仓库（世界观设定、档案数据、LaTeX 源码、图版、文档及 Release 上的成品 PDF）以 [**CC BY-NC-SA 4.0**](LICENSE) 发布：署名、非商业性使用、相同方式共享。

```text
Copyright (c) 2026 Contributors to the evenleaf Repository
```

书中所引古籍原文属公有领域；现代点校本整理成果受著作权保护，只引短句。排版所用 Noto 字体依 OFL 分发，可免费使用，字体文件不入库。
