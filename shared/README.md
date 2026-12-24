# shared/ —— 丛书共用 LaTeX 版式基座

本目录存放全套丛书各卷共同引用的 XeLaTeX 版式宏包，**修改一次会影响全部卷目并触发 CI 全量重编**；单本书特有的版式微调、专用宏与条码定义请只写在该书自身的 `books/<卷>/preamble.tex` 中。

## 文件说明

| 路径 | 用途 |
|---|---|
| [`style/series-base.tex`](style/series-base.tex) | 185 × 260 mm（十六开）版心设置、Noto Serif/Sans CJK 与等宽字体声明、特殊 Unicode 字符类、页眉页脚、档案框与图表基础样式 |
| [`style/series-frontmatter.tex`](style/series-frontmatter.tex) | 共用丛书页书目列表与 `\copyrightpage` 版权页前置宏 |

> 排版陷阱与字体说明见 [`../docs/排版与写作手册.md`](../docs/排版与写作手册.md)；修改本目录后须重新编译检验全部卷目。
