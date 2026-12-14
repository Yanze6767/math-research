# 引用与论证范围

[回到总览](README.md) · [BibTeX 条目](references.bib)

这里按用途列出原始问题和使用的结果。猜想、问题、表格及页码均按所链预印本 v1 的正文编号。预印本的后续版本和独立工作可能有新进展。列出一个问题的原文，无法保证本手稿是最早的解答。

## 二项式系数

**Chan-Liang Chung**，[*On the greatest common divisor of central binomial coefficients with coprime lower and upper indices*](https://arxiv.org/abs/2612.11603v1)，2026 年 12 月 7 日。

| 位置 | 采用的内容 |
| --- | --- |
| [第 1–4 页](https://arxiv.org/pdf/2612.11603v1#page=1) | 中央区间与互素下标。Kummer 定理的借位表述及引理 3.1 的赋值等式 |
| [第 8–9 页](https://arxiv.org/pdf/2612.11603v1#page=8) | 定理 4.5 对 $2^r+2$ 其他素因子的处理 |
| [第 10 页](https://arxiv.org/pdf/2612.11603v1#page=10) | 猜想 5.2 |
| [第 11 页](https://arxiv.org/pdf/2612.11603v1#page=11) | 猜想 5.3、$k=c+9m$ 的三进制条件、先前的计算范围，以及随后提出的偶数问题。原文已给出 $42$ 的例子 |

[第一份手稿](binomial/proof.pdf)负责反例、两个无穷族和密度估计。[第二份数论手稿](ternary/proof.pdf)沿用 Chung 的三进制条件，另行论证幂次界、有限证书及素数参数判据。两者均保留了猜想 5.3 在一般情形下的未决部分。

- E. E. Kummer，[1852 年论文](https://doi.org/10.1515/crll.1852.44.93)，*J. Reine Angew. Math.* 44，93–146。手稿采用 Chung 介绍的现代借位表述。
- D. J. Newman，[*Simple Analytic Proof of the Prime Number Theorem*](https://doi.org/10.1080/00029890.1980.11995126)，*Amer. Math. Monthly* 87 (1980)，693–696。作为素数定理的一种证明，应用处为 $n-P=o(n)$。
- Jitsuro Nagura，[*On the interval containing at least one prime number*](https://doi.org/10.3792/pja/1195570997)，*Proc. Japan Acad.* 28 (1952)，177–181。用于 $y\ge25$ 时 $(y,6y/5)$ 中有素数的显式结论。

## 局部着色有根树和森林

- **Eunmi Kim 与 Seonjeong Park**，[*Inequalities and asymptotics for locally colored rooted forests and forest-type Fano generalized Bott manifolds*](https://arxiv.org/abs/2612.15972v1)，2026 年 12 月 10 日。[第 2 页](https://arxiv.org/pdf/2612.15972v1#page=2)的定理 1.2–1.3 及其讨论已给出双色比值的上界、固定颜色时的最终对数凸性及三色若干小项。[第 11–15 页](https://arxiv.org/pdf/2612.15972v1#page=11)的命题 3.3 和第 4 节解释孩子的颜色分组、稳定性与生成函数。[第 16 页](https://arxiv.org/pdf/2612.15972v1#page=16)是猜想 4.2。
- **Yunhyung Cho、Eunjeong Lee、Mikiya Masuda 与 Seonjeong Park**，[*On the enumeration of Fano Bott manifolds*](https://arxiv.org/abs/2106.12788v1)，2021 年 6 月 24 日。[第 7–8 页](https://arxiv.org/pdf/2106.12788v1#page=7)的问题 4.5 与表 1 已给出原问题与前十项数据。[出版版本](https://doi.org/10.1007/978-3-031-57204-3_6)收入 *Toric Topology and Polyhedral Products* (2024)，107–119。
- Philippe Flajolet 与 Robert Sedgewick，[*Analytic Combinatorics*](https://doi.org/10.1017/CBO9780511801655)，Cambridge University Press，2009。见[作者公开的书稿](https://ac.cs.princeton.edu/home/AC.pdf)第 27 页定理 I.1 的多重集公式，以及第 VI 章的奇点分析背景。

[森林手稿](forest/proof.pdf)给出统一的数值常数、解析延拓、积分余项和有限截断的论证，并据此判定所有下标。原作者提出的组合注入仍值得研究。

## 双重分拆

- **William J. Keith**，[*Multisets of partitions, or, double partitions*](https://arxiv.org/abs/2612.09320v1)，2026 年 12 月 6 日。第 1–2 页给出定义。[第 10 页](https://arxiv.org/pdf/2612.09320v1#page=10)定理 17 和 18 给出两个母函数，同页说明了第零个因子的处理。[第 19 页](https://arxiv.org/pdf/2612.09320v1#page=19)报告了 1126 这个分界，并问此后是否还会变号。原文将此列为公开问题。
- G. H. Hardy 与 S. Ramanujan，[*Asymptotic Formulae in Combinatory Analysis*](https://doi.org/10.1112/plms/s2-17.1.75)，*Proc. London Math. Soc.* (2) 17 (1918)，75–115。用于增长率推导的普通分拆数公式另见 [Flajolet 与 Sedgewick](https://ac.cs.princeton.edu/home/AC.pdf)第 578 页命题 VIII.6，式 (72)。

[双重分拆手稿](partitions/proof.pdf)的主论证是第 1–4 页，给出两种空分拆约定下的精确符号表，并排除后续所有变号。第 5–6 页另行推导增长率。[英文证明](partitions/proof.en.md)只保留符号判定部分。

## 代数底分拆

- **Vítězslav Kala 与 Mikuláš Zindulka**，[*Partitions into powers of an algebraic number*](https://arxiv.org/abs/2305.16688v2)，2024 年 1 月 30 日的 v2。[出版版本](https://doi.org/10.1007/s11139-024-00845-2) 刊于 *The Ramanujan Journal* 64 (2024)，537–551。预印本第 2 页定理 2 给出一个已知的全值域情形。[第 6–7 页](https://arxiv.org/pdf/2305.16688v2#page=6)用最小多项式比较系数。[第 8 页](https://arxiv.org/pdf/2305.16688v2#page=8)命题 11 讨论特殊输入，问题 2 点名 $2+\sqrt2$，问题 3 询问负共轭及更高次例子。
- **Mikuláš Zindulka**，[*Counting representations in a rational base with unbounded digits*](https://arxiv.org/abs/2612.06707v1)，2026 年 12 月 4 日。第 2 页定理 1.1 和第 7–10 页引理 5.1、命题 5.6 给出有理底的改写方法和稀疏性估计。[第 10 页问题 4](https://arxiv.org/pdf/2612.06707v1#page=10) 要求分类二次整数底。

[本稿](quadratic/proof.pdf)使用上述代数底分拆定义，推导正共轭小于 1 时的分界、负共轭情形的分类、任意次数的构造以及首个缺失值的计算。限制部件为一个固定数的幂是关键。允许任取全正代数整数作部件的问题有不同的计数对象。本稿未完成两个共轭都大于 2 的分类。

## 软件、署名与审阅

数值证书可在本地离线复核。[GNU MP](https://gmplib.org/manual/) 用于 C++ 大整数计算。寻找三进制候选指数时使用了 SymPy 1.14.0，参见 Aaron Meurer 等，[*SymPy: symbolic computing in Python*](https://doi.org/10.7717/peerj-cs.103)，*PeerJ Computer Science* 3 (2017)，e103。验证器不需要安装 SymPy。

这些手稿、代码和说明由 AI 参与推导、撰写、排版及核验。相同结论的不同计算程序可降低实现错误的风险，无法代替独立同行评审。引用此仓库的工作时，建议同时标明具体文件、Git 提交和上游问题的来源，直接引用原作者给出的定义或定理时应查阅原文。
