# math-research · 数学猜想研究手稿

[English overview](README.en.md) · [来源与引用范围](SOURCES.md) · [BibTeX](references.bib)

这里收录中文数学研究手稿和复核代码。最快的阅读入口是[八个下标的反例](binomial/README.md)。只用三进制借位，就能把一百多亿个可能的下标缩减到八个候选。

| 问题 | 手稿给出的结果 | 阅读位置 |
| --- | --- | --- |
| Chung 猜想 5.2 | 在 $n=10460353935$ 处，实际最大公因数为预测值的三倍。另给出无穷多个反例 | [第 1–2 页](binomial/proof.pdf) |
| Chung 的偶数问题 | 构造形如 $5\cdot 2^u+2$ 的无穷多个例外，其中 $u\ge 3$ 为奇数 | [第 2 页](binomial/proof.pdf) |
| Chung 猜想 5.3 | 例外数有幂次界，且 $1\le t\le 3^{105}$ 全部通过有限验证。**一般情形仍未解决** | [证明与证书](ternary/README.md) |
| Kala–Zindulka 问题 2、3 | 对 $2+\sqrt2$，首个不能实现的表示数为 **3109**。另给出每个次数的满值域构造 | [中英文证明及见证](quadratic/README.md) |
| Zindulka 问题 4 | 分类共轭小于 1 的二次底。**两根都大于 2 的情形未完成** | [分类表](quadratic/README.md) |
| Kim–Park 猜想 4.2 | 给出计数比的计算机辅助证明，按颜色数把阈值细分为 12、10、9 | [定理与计算](forest/README.md) |
| Keith 的双重分拆问题 | 按原文的计算约定，1126 处变号，此后不再变号。计入可选空分拆时分界为 1181 | [中文手稿](partitions/README.md) · [英文证明](partitions/proof.en.md) |
| Cho 等人问题 4.5 | 两种颜色下，森林的相邻项比值严格递增，树的比值在下标 3、5、7 处下降 | [证明稿](forest/proof.pdf) |

**审阅状态**　这些推导、文字与程序由 AI 辅助完成，尚未经独立同行评审。结论针对下列论文的指定版本，不主张优先权。程序核对有限计算，解析延拓、筛法等论证仍需读者审阅。

## 复算

只看数论反例，使用 Python 3.8 或更高版本即可，无需第三方包。

```sh
python3 binomial/check.py
```

完整复算还需要 GNU Make、支持 C++17 的编译器和 GMP 开发库。在 Debian 或 Ubuntu 上可使用 `make`、`g++`、`libgmp-dev` 和 `python3`。在仓库根目录运行以下命令。

```sh
make check
```

程序在 `build/` 下写入中间结果，核对[数论输出](binomial/checks.txt)、[三进制输出](ternary/checks.txt)、[森林输出](forest/checks.txt)、[双重分拆输出](partitions/checks.txt)和[代数底输出](quadratic/checks.txt)。森林部分用两种算法逐项比对 18,000 对整数。也可以分别运行 `make check-binomial`、`make check-ternary`、`make check-forest`、`make check-partitions` 或 `make check-quadratic`。

仓库内的 PDF 可直接阅读。若需从各目录的 `proof.tex` 重建，安装 XeLaTeX、Noto Serif CJK SC 与 Noto Sans CJK SC 字体后运行 `make pdf`。

## 原始问题

[引用说明](SOURCES.md)按页码区分沿用的结果和本仓库所作的推导。每份 PDF 末尾也有独立的文献表。

- Chan-Liang Chung, [On the greatest common divisor of central binomial coefficients with coprime lower and upper indices](https://arxiv.org/abs/2612.11603v1), §5.
- Eunmi Kim & Seonjeong Park, [Inequalities and asymptotics for locally colored rooted forests and forest-type Fano generalized Bott manifolds](https://arxiv.org/abs/2612.15972v1), Conjecture 4.2.
- Yunhyung Cho, Eunjeong Lee, Mikiya Masuda & Seonjeong Park, [On the enumeration of Fano Bott manifolds](https://arxiv.org/abs/2106.12788v1), Question 4.5 and Table 1.
- William J. Keith, [Multisets of partitions, or, double partitions](https://arxiv.org/abs/2612.09320v1), Theorems 17–18 and §5, p. 19.
- Vítězslav Kala & Mikuláš Zindulka, [Partitions into powers of an algebraic number](https://arxiv.org/abs/2305.16688v2), §4, Questions 2–3.
- Mikuláš Zindulka, [Counting representations in a rational base with unbounded digits](https://arxiv.org/abs/2612.06707v1), Problem 4.

欢迎在 Issues 中指出问题。请尽量注明文件、页码、对应公式或能复现差异的命令。
