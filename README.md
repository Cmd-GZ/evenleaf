# Evenleaf：异端史料与文明起源重构计划

> 一套虚构的伪学术专著丛书与世界观设定集。书中人物、档案编号、考释推演与史料重构均属虚构创作。

---

## 简介

本仓库用于维护 **Evenleaf** 世界观设定及配套的十六开跨国开放式伪学术丛书**《异端史料与文明起源重构丛书》**（由跨国异常文献托管机构 **VFS 基金会**国际编委会统筹，采取「VFS 基金会 ＋ 各国大学出版社／学术书局」联合出版及 VFS 日内瓦出版部独立直刊双线模式；早期从俄籍汉学家 А. В. 巴兰尼科夫与莫斯科大学出版社、圣彼得堡学术书局的俄语线起步）。全套作品以各国博物馆／考古发掘编目、冷战与现代科研档案及多语异常文献分库为外壳，围绕太阳系**目前已知的四轮生态重启**与**记忆消除场**两大底层物理规律，通过数理唯象建模、文献计量统计、简牍泥板辑佚、轨道测绘、湖底岩芯、同位素清单与传世文献的交叉对校，重构跨越**秘封时代与月之都（含不动的大图书馆）、神代虚数空间与「五大核心」、古代西亚巴比伦自动化体系，以及中国史秦明清抗场与殖民脉络**的虚构史学体系。

全书使用 XeLaTeX 排版（185 × 260 mm，十六开），各册均含完整封面、扉页、版权页、目录、档案框、脚注、图版、附录与索引。

---

## 已成书目

本丛书为**开放式不编号丛书**（随档案整理与解密进度陆续出版，各册独立成书，不设固定总卷数；早期《战争的雷霆》中文第 3 版流出版曾沿用「远东异端史料……」十二卷初拟书目）。目前附带成品 PDF 的有四册（其中《记忆消除场通论》尚在初稿审校阶段）：

| 书名 | 著者／辑校 | 译者 | 状态 | 成品 |
|---|---|---|---|---|
| **记忆消除场通论** | 李文亚 | —（中文原著） | 初稿审校中，85 页，八章三附录（2024 年 1 月） | [PDF](https://github.com/Cmd-GZ/evenleaf/releases/latest/download/field.pdf) |
| **月之都——〈广寒宫残简〉辑佚与考释** | ［俄］巴兰尼科夫 辑校 | 李文亚、张建国 | 已成书，79 页（2024 年 9 月） | [PDF](https://github.com/Cmd-GZ/evenleaf/releases/latest/download/guanghan.pdf) |
| **月之都——记一个不想变化的文明** | ［日］太田顺也 | 孙笑川、李文亚 | 已成书，106 页，十二章（2024 年 12 月） | [PDF](https://github.com/Cmd-GZ/evenleaf/releases/latest/download/mooncity.pdf) |
| **战争的雷霆——记一种可能的中国历史**（新编待重写） | ［俄］巴兰尼科夫 | 李文亚、张建国 | 旧版留档，68 页（新编发行时间待定） | [PDF](https://github.com/Cmd-GZ/evenleaf/releases/latest/download/warthunder.pdf) |

- 《记忆消除场通论》为全套丛书首册中文原著及日内瓦 VFS 基金会出版部直刊本，由李文亚署名，承接索科洛夫文献学实证与卡尔达舍夫未刊手稿，以跨洲公开档案统计、冰芯序列与算符动力学建立记忆消除场的唯象数理框架，并附数学证明、术语表与档案目录；
- 《月之都——〈广寒宫残简〉辑佚与考释》专治静海七号出土三十七片小篆残简的文字转写、校记、语译与考释；
- 《月之都——记一个不想变化的文明》由太田顺也署名，合参背面轨道影像、湖底岩芯与地面遗物，作全月面与落地余波的十二章概论；
- 《战争的雷霆——记一种可能的中国历史》现存源码暂作旧版底本留档，[新编](meta/战争的雷霆新编.md)将据重撰的俄文稿另译（其中中文第 3 版提交 `6fd71563` 为目前全仓唯一流出版本）。

丛书已刊／实引书目与跨书引文关系登记于 [`meta/丛书书目.md`](meta/丛书书目.md)。

---

## 目录结构

```text
worldview/     跨书世界观设定与大事记（各卷共用的基础事实与硬规则）
meta/          丛书书目、版本史、出版版权字段、人物履历与文体规范
shared/style/  丛书共用 LaTeX 版式与封面基座
books/         各卷独立目录（源码、局部设定与构建脚本；PDF 由 CI 发布到 Release）
docs/          排版陷阱排查与编写手册
scripts/       TeX 环境安装、索引页码校验与成品 PDF 取回脚本
```

---

## 构建

各卷互不耦合，进入对应书籍目录执行 `./build.sh` 即可完成三遍 XeLaTeX 编译并输出分发 PDF：

```bash
cd books/field      # 或 books/mooncity、books/guanghan、books/warthunder
./build.sh
```

环境依赖 XeLaTeX、`ctex`、Noto Serif/Sans CJK SC 与 JetBrains Maple Mono 字体；验收标准为未解析引用 = 0、缺字 = 0、Overfull = 0。推送 `.tex`、`shared/` 或 `build.sh` 至主分支后，[`.github/workflows/render.yml`](.github/workflows/render.yml) 会按变动范围增量并行重编对应卷目（未改动卷目直接沿用上一版 Release 成品），并将全套成品统一发布到 [Releases](https://github.com/Cmd-GZ/evenleaf/releases/latest)。仓库里不存 PDF，上方各成品链接永远指向最新一次成功构建。

不想自己编译时，可用 [`scripts/fetch-pdfs.sh`](scripts/fetch-pdfs.sh) 把 CI 编好的成品取回本地：脚本先核对 Release 标签里的提交号与本地「最近一次改动构建输入」的提交是否一致，一致才下载到各卷目录下的分发文件名。

```bash
./scripts/fetch-pdfs.sh --check    # 只看状态：版本是否对齐、CI 跑到哪一步
./scripts/fetch-pdfs.sh            # 版本对齐则下载
./scripts/fetch-pdfs.sh --wait 300 # 有构建在排队或运行就先等，最多 300 秒
```

`--force` 跳过版本核对直接下载最新；「构建输入」的判定范围与 `render.yml` 的触发路径一致，改 `PLAN.md`、`SETTING.md` 等文档不计入。

---

## 协作者参考

修改正文、增补设定或调整版式前，请先查阅：

- [`worldview/秘封时代/`](worldview/秘封时代/总览与基础设定.md)（含 [`月之都/`](worldview/秘封时代/月之都/总览与基础设定.md)）、[`worldview/神代/`](worldview/神代/虚数空间/虚数空间及其探索.md)、[`worldview/西亚/`](worldview/西亚/总览与基础设定.md)、[`worldview/中国史/`](worldview/中国史/总纲与编年.md)、[`worldview/生态重启.md`](worldview/生态重启.md)、[`worldview/记忆消除场.md`](worldview/记忆消除场.md) —— 已定稿核心世界观与大事记（延伸推敲草稿见 [`worldview/drafts/`](worldview/drafts/)）；
- [`meta/当前状态.md`](meta/当前状态.md)、[`meta/出版信息.md`](meta/出版信息.md)、[`meta/丛书书目.md`](meta/丛书书目.md) —— 各卷现行版本、出版字段、书目关系、三层叙事分工与文体禁令；
- [`AGENTS.md`](AGENTS.md)、[`worldview/AGENTS.md`](worldview/AGENTS.md)、[`books/AGENTS.md`](books/AGENTS.md) 与 [`docs/排版与写作手册.md`](docs/排版与写作手册.md) —— 全局总纲、世界观行文规范、成书体例与排版细则。

---

## 许可

本仓库（世界观设定、LaTeX 源码、图版、文档，以及 Release 上的成品 PDF）以 [**CC BY-NC-SA 4.0**](LICENSE) 发布：署名、非商业性使用、相同方式共享。

```text
Copyright (c) 2026 Contributors to the evenleaf Repository
```

书中所引古籍原文属公有领域；现代点校本的整理成果受点校者著作权保护，只引用短句。排版所用 Noto 字体依 OFL 分发，可免费使用，但字体文件不入库。
