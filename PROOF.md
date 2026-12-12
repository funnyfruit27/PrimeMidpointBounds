# 计数证明的关键不等式

[主结论与复编命令](README.md) · [公理检查](Midpoint.lean)

记 $L=\log X$，$w(n)$ 在素数处为 $\log n$，在其余整数处为零。要估计的集合由指定短窗内对称素数对的数量定义。以下先在同一个区间内比较所有未通过检验的目标，再对这些目标的总数给出上界。

## 1. 让一组目标共用一个素数区间

[Windows.lean](Midpoint/Windows.lean) 中每块的目标满足 $M-(\lfloor X/64\rfloor+1)\le N<M$。在这个块上取

$$
I_M=(3\lfloor4M/27\rfloor,\ 3\lfloor5M/33\rfloor],\qquad f(n)=w(n)\mathbf 1_{I_M}(n).
$$

由 `nested`，对块中每个 $N=2p$ 和每个 $n\in I_M$ 都有 $7N/16<n<15N/32$。因此 $h=p-n$ 严格落在指定短窗内。当 $N$ 没通过检验时，真实卷积至多为 $J(p)\log^2 N<X/512$。

[Model.lean](Midpoint/Model.lean) 中有理模型用 $N=2p$ 的特殊因子结构控制主项。[`reflected_lower`](Midpoint/Windows.lean) 给出模型卷积至少为 $6X/1024$。两个估计相减得到

$$
r(N)=\bigl(f*(w-\mathrm{model}_R)\bigr)(N)\le-X/256.
$$

这个统一符号让后面的测试函数可以只支撑在未达标的目标上。

## 2. 对分部求和余项取积分

[Fourier.lean](Midpoint/Fourier.lean) 从全局 Dirichlet GRH 得到一个 $K>0$，记 $B=K\sqrt X L^2$。对 $1\le q\le X$、$m\le3X$ 和每个模 $q$ 特征，减去主项后的素数对数权重和模长至多为 $B$。主特征的主项是 $m$，其他特征的主项为零。

令 $\delta_{q,m}(r)$ 为截至 $m$ 的模 $q$ 剩余类权重和，在互素类中扣去 $m/\varphi(q)$。令 $e(t)=\exp(2\pi i t)$。乘法特征正交控制互素类平方和，非互素类的素数权重和至多为 $\log q$。再用加法正交，得到

$$
S_{q,m}(a)=\sum_{r\bmod q}\delta_{q,m}(r)e(ar/q),\qquad
\sum_{0\le a<q}|S_{q,m}(a)|^2\le 2qB^2.
$$

保留分部求和中随频率变化的部分，定义

$$
P_{q,a}(t)=\sum_{0\le m<3X} S_{q,m}(a)e\bigl(m(t-a/q)\bigr),
$$

$$
W(t)=\sum_{q=1}^{V}\left(\frac{2\pi}{qV}\right)^2
  \sum_{0\le a<q}|P_{q,a}(t)|^2.
$$

Parseval 恒等式给出

$$
\int_0^1 W(t)\,dt\le (2\pi)^2\,12XB^2(1+\log V)/V^2.
$$

[Costs.lean](Midpoint/Costs.lean) 取 $F=1+10^9(2\pi)^2\,96K^2$，$R=\lfloor X^{1/4}/L^2\rfloor$，$V=\lfloor F\sqrt X L^3\rfloor$。把有理逼近处的端点误差和模型截断误差一起计入 $A=(7F+18+2KF)X^{3/4}L^{7/2}$。于是对所有 $0\le t\le1$，

$$
|\widehat{w-\mathrm{model}_R}(t)|\le A+\sqrt{W(t)},\qquad
10^9L\int_0^1 W(t)\,dt\le X.
$$

## 3. 只测试未达标的目标

设块中有 $z$ 个未达标目标。令 $s$ 在这 $z$ 个点取 $-1$，其余取零。则 $\int_0^1|\widehat s|^2=z$ 且 $|\widehat s|\le z$。记 $M_2=\sum_n f(n)^2\le24XL$。[Count.lean](Midpoint/Count.lean) 中的 `dual_estimate` 和 `deficit` 给出

$$
\frac{zX}{128}\le 2\sum_N r(N)s(N)
\le\left(\frac{4096A^2}{X}+\frac{z}{65536L}\right)M_2
    +\frac{Xz}{4096}+65536zL\int_0^1 W(t)\,dt.
$$

将右端含 $z$ 的项移到左端，得到 $zX\le 2^{24}A^2L$。至多 64 块即可覆盖 $[X,2X)$。代入 $A$ 后，例外集界可取 $C=2^{30}(7F+18+2KF)^2$。这里 $K$ 来自存在性估计。

[`budget_floor`](Midpoint/Costs.lean) 还说明了这一推导的限制。在该定理所列的条件下，如果沿用上面的积分上界和 $A\ge\sqrt vB$ 的端点代价，即使任意调整分母上限 $v\ge1$，也有 $A^2L/X\ge K^3\sqrt X L^8$。这只限制当前上界公式。实际例外集可以更小，甚至可能为空。

## 4. 回到中央质量

[`ordered_lower` 与 `pair_floor`](Midpoint/Mass.lean) 将每个正偏移映射到两个互不重叠的有序素数对。两端落在中央区间内，且都与 $p$ 互素。充分大时每端的对数权重都至少为 $(15/16)\log N$。因此通过短窗检验便有

$$
\mathrm{pairSum}(N,p)\ge 2J(p)\bigl((15/16)\log N\bigr)^2\ge N/640.
$$

[`half_exact` 和 `half_le_central`](Midpoint/Reflection.lean) 将模 $p$ 的配对转为精确等式 $n+m=N$。归一化后中央质量至少为 $1/640$。当 $N=2p$ 时，奇异级数中唯一可能的奇素因子修正为 $(p-1)/(p-2)$，有统一上界，故小质量阈值最终低于 $1/640$。这一步无需假设任何零点位置。

[Transfer.lean](Midpoint/Transfer.lean) 另用全局 GRH 得到单个素数权重和的上界，再结合反射与混合特征恒等式推出 $D$ 和 $\Delta$ 的界。[Intervals.lean](Midpoint/Intervals.lean) 将区间内的素数中点总数减去可能未达标的中点数，导出对每个充分大起点都成立的短区间结论。
