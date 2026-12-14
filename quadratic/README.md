# 一个永远不会出现的计数

[中文手稿 · 10 页](proof.pdf) · [English proof](proof.en.md) · [LaTeX](proof.tex) · [全部见证](examples.txt) · [复算输出](checks.txt) · [来源](../SOURCES.md) · [返回总览](../README.md)

给定 $\beta>1$，把一个数写成 $\sum_{j\ge0}d_j\beta^j$，各 $d_j$ 是非负整数，且只有有限个非零。记不同写法的数目为 $b_\beta(\alpha)$。允许作为部件的只有 $1,\beta,\beta^2,\ldots$。

## 为什么是 3109

[Kala 和 Zindulka 的问题 2](https://arxiv.org/pdf/2305.16688v2#page=8) 特别问到 $\beta=2+\sqrt2$。这个底数满足 $\beta^2=4\beta-2$，所以 $4\beta$ 有两种写法，分别是 $4\beta$ 与 $2+\beta^2$。能否同样找到恰有任意给定种数写法的数？

本稿给出的答案是**不能**。

- 从 1 到 3108 的每个正整数都能出现。[见证表](examples.txt)每行有三个整数 $m,A,B$，表示 $b_\beta(A+B\beta)=m$。例如 $b_\beta(-34+320\beta)=3108$。
- 没有任何输入的写法数恰好是 3109。手稿第 2–5 页把无限问题缩到 $0\le B\le322845$。第 6 页用一次递推同时覆盖每个 $B$ 的全部整数 $A$。
- 可取的计数实际上非常稀疏。至多为 $X$ 的不同正计数只有 $\exp(O(\sqrt{\log X}))$ 个。这部分不依赖计算机。

## 哪些二次底能实现所有正整数

对二次代数整数 $\beta>1$，记另一根为 $\gamma$，迹 $E=\beta+\gamma$，范数 $C=\beta\gamma$。

| 共轭 | 条件 | 结论 |
| --- | --- | --- |
| $0<\gamma<1$ | $E<2C$ | 全部出现 |
| $0<\gamma<1$ | $E\ge2C$ | 稀疏 |
| $\gamma<0$ | $E<0$ | 全部出现 |
| $\gamma<0$ | $E\ge0$ | 稀疏 |
| 两根均大于 1 | 较小的根小于 2 | 全部出现，已见 [Kala–Zindulka 定理 2](https://arxiv.org/pdf/2305.16688v2#page=2) |
| 两根均大于 2 | | 本稿未分类 |

所以 [Zindulka 问题 4](https://arxiv.org/pdf/2612.06707v1#page=10) 在这里仍有未决部分。手稿第 8 页还构造了每个次数 $d\ge2$ 的例子。取 $x^d+2x^{d-1}-6$ 的正实根 $\beta$，下式对所有 $m\ge0$ 都成立。

$$
b_\beta\left(\beta^{md}+2\sum_{j=1}^{m}\beta^{jd-1}\right)=m+1.
$$

## 两条复核路径

从仓库根目录运行 `make check-quadratic`。仅需 Python 标准库、GNU Make 和 C++17 编译器。也可任选一条路径。

- [audit.cpp](audit.cpp) 从常数项开始，遍历 322,846 个第二坐标，重新验证所有见证。已有 C++ 编译器时，运行以下命令即可。
- [check.py](check.py) 从最高次项开始，直接计算两个整数坐标限制下的方案数。运行 `python3 quadratic/check.py` 即可。程序不会假定候选的原始次数就是所有表示的最高次数。

```sh
make build/quadratic-audit
./build/quadratic-audit < quadratic/examples.txt
```

本稿由 AI 辅助推导、撰写和编程，尚未经独立同行评审，不主张优先权。
