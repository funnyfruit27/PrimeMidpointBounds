# 素数中点短窗的平方根例外集界

[English and build instructions](BUILD.md) · [证明思路](PROOF.md) · [原题](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/64c19718e1db6294b3c8b8565066e76b1379b12c/research/problems/goldbach/routes/li-liu-spectral/tasks/L-goldbach-li-liu-miss-positive-rank.json) · [讨论区](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7462)

在全局 Dirichlet GRH 下，考虑 $N=2p$ 且 $p$ 为素数。在 $[X,2X)$ 内，至多 $O(\sqrt X\log^8 X)$ 个这样的 $N$ 没有通过下文的短窗计数检验。每个通过的充分大 $N$ 都违反 Li–Liu 的中央小质量假设。这里给出 Lean 4 证明以及独立复编的方法。

范围限于两倍素数。例外集仍可能有无穷多个元素，而且计数未过线的 $N$ 也可能满足所需的中央质量下界。本文没有证明原题要求的逐点正谱重数结论。

## 复编

需要 Git、[Elan](https://lean-lang.org/install/manual/) 和 Python 3.10 或更新版本。在一个短路径下运行以下命令。Python 脚本只用标准库。

~~~sh
git clone https://github.com/funnyfruit27/PrimeMidpointBounds.git
cd PrimeMidpointBounds
lake exe cache get
python verify.py
~~~

默认版从源码重编本仓库的核心证明。全局 GRH 是 [PrimeMid.GRH](Conjectures/Goldbach/PrimeMidpointRamseyTriangles/Basic.lean) 这个显式前提。最后应看到 `PASS core: 60 axiom checks`。可加 `--jobs 2` 让两个 Lean 进程并行编译。

另有可选的平台版。它用平台的 `LFunction_eq_zero_re` 提供同一前提。首次运行需要额外下载约 1.92 GB，详见[依赖、校验和与离线复查方法](BUILD.md)。

~~~sh
python verify.py --with-platform
~~~

该命令重编核心，再检查平台入口，最后应看到 `PASS platform: 5 additional axiom checks`。两种复编都使用全新的输出目录。检查允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。[本次复编记录](verification.txt)使用已校验的依赖缓存。

## 精确结论

对素数 $p$ 定义

$$
J(p)=\#\{h\in\mathbb N:p/16<h<p/8,\quad p-h,\ p+h\text{ 均为素数}\}.
$$

每个正偏移只计一次，两个端点都不计。特别地，平凡表示 $p+p$ 不贡献。记 $L=\log N$，所有对数均为自然对数。对正整数 $X$ 定义

$$
E(X)=\{N=2p\in[X,2X): p\text{ 是素数},\ J(p)<N/(1024L^2)\}.
$$

[Lean 定义](Midpoint/Windows.lean)用乘法写计数门槛，等号通过。

1. [`SparseMid.pair_count`](Midpoint/Count.lean) 给出常数 $C>0$，对所有充分大的整数 $X$ 同时成立
   $$|E(X)|\le C\sqrt X(\log X)^8.$$
2. [`PrimeWindow.central_of_enough`](Midpoint/Transfer.lean) 不需要 GRH。对充分大的 $N=2p$，仅从 $J(p)\ge N/(1024L^2)$ 就能得到
   $$M(N)\ge 1/640,\qquad M(N)>\mu\sigma(N)/(32k).$$
   这里 $M(N)=N^{-1}\sum_{1\le n<N,\ 3N/8\le n\le5N/8}\theta(n)\theta(N-n)$，$\theta(n)=\mathbf 1_{n\text{ 为素数}}\log n$，$k=\max(1,\lfloor L^2\rfloor)$。奇异级数 $\sigma$ 和镜像函数平方积分 $\mu$ 见[实际定义](Midpoint/Reflection.lean)，$\mu$ 对应[原题说明](https://github.com/CanMeng-fu/Note-goldbach-li-liu-miss-positive-rank/blob/347289c2c7f5e1e3eacb314ce4efedd246020934/README.md#original-problem)中的 $A$。
3. [`SparseMid.square_root`](Midpoint/Transfer.lean) 在同一个例外集外合并计数、中央质量与特征和估计。设 $D$ 为 `twistGap`，$\Delta$ 为模 $p$ 的奇特征能量减去非主偶特征能量，则
   $$D>N^2L^2/2048,\qquad D>\mu N^2/16,\qquad \Delta\le(1/16-1/4096)N^2.$$
4. [`SparseMid.interval_count`](Midpoint/Intervals.lean) 给出常数 $K\ge1$。对每个充分大的整数 $Y$ 和每个满足 $K\sqrt Y(\log Y)^9\le H<Y$ 的整数 $H$，在 $(Y,Y+H]$ 中至少有 $H/(8\log Y)$ 个通过检验的素数中点。这里的区间变量是 $p$。[`SparseMid.no_long_gap`](Midpoint/Transfer.lean) 给出了在 $Y$ 右侧找到这种 $p$ 的距离上界。

除第 2 条外，上述主结论均以全局 Dirichlet GRH 为输入。原题的局部 GRH 只涉及给定 $N$ 的因子。文中没有把这个局部条件推广成全局条件。常数和充分大起点没有数值化。

## 如何核对

- [Midpoint.lean](Midpoint.lean) 列出核心版公理检查，[SquareRoot.lean](SquareRoot.lean) 列出平台版定理与检查。可以先读 [Transfer.lean](Midpoint/Transfer.lean) 的结论，再回查各个不等式。
- [PROOF.md](PROOF.md) 说明积分误差如何进入例外集计数，也解释为什么单独调整当前分母上限难以继续改善这条界。
- [NOTICE](NOTICE) 记录所用公开源码和修改。整理证明、编写 Lean、复查和起草说明均使用了 OpenAI Codex。欢迎核对 Lean 命题与原题的定义和量词。
