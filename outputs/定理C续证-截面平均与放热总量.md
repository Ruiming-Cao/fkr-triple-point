# 第 6B 轮续证 · 截面平均、放热总量与速度点值

本稿从原二维黏性方程推导两条速度估计。第一条对已有解的空间平均无须任何点态反应率假设；从平均恢复点值时，给出一组明确的充分条件。第二条用随动坐标中的通量变化代替纵向斜率条件。末节检验只保留正源及每条线的放热总量时所能证明的结论。[原数据和解类](弱放热爆震三波点-最终目标定理C.md) · [前稿的超水平判据](定理C续证-超水平通量与速度峰值.md)

## 1. 对矩形区域平均后的精确方程

下文估计已有的有界黏性解，允许每个固定 $\nu$ 的界不同。取归一化截面平均 $\langle f\rangle=L^{-1}\int_0^L f\,dy$，记
$$
 m=\langle u\rangle,\qquad \Sigma=\langle(u-m)^2\rangle,\qquad
 p=\langle\lambda\rangle,\qquad W=(\Sigma+p)/2 .
$$
由刚壁 $v=0$，横向通量的截面积分恰为零。由 $\lambda_x=-R,\ 0\le\lambda\le1$，有 $0\le p\le1,\ p_x\le0$。因此
$$
 m_t+\partial_x(m^2/2+W)=\nu m_{xx}. \tag{1}
$$
等式对黏性弱解按分布成立，所用的是动量方程和壁面通量的零迹。

对任意固定 $\rho>0$ 令 $B(t,x)=\rho^{-1}\int_{x-\rho}^x m(t,s)\,ds$。下标 $l,r$ 分别表示在 $x-\rho,x$ 取值。利用 $B_x=(m_r-m_l)/\rho$ 和两平方之差，有
$$
 B_t+\tfrac12(m_r+m_l) B_x
 =\nu B_{xx}+\frac{\Sigma_l-\Sigma_r+p_l-p_r}{2\rho}. \tag{2}
$$
其中反应贡献位于 $[0,1/(2\rho)]$。这是真实二维场的等式，允许点火层和内部速度梯度任意陡，也允许重复点火。设 $S(t)=\|\Sigma(t,\cdot)\|_\infty$，$I(t)=\int_0^t S(s)ds$。对 (2) 使用只依赖时间的上下屏障，得
$$
 \inf m(0)-\frac{I(t)}{2\rho}\ \le B(t,x)\le\
 \sup m(0)+\frac{t+I(t)}{2\rho}. \tag{3}
$$
这里可以对每个固定黏性先比较，漂移的幅值不进入最后常数。对弱解，$B_x$ 有界，$B_{xx}$ 局部平方可积，时间导数由 (2) 给出。可将屏障差的正部乘以光滑可积权 $e^{-\sqrt{1+x^2}}$ 测试，漂移用 Young 不等式吸收进 $\nu$ 耗散。对固定 $\nu$ 的 Gronwall 系数可依赖漂移，正部零初值使比较成立。移除空间截断时使用有界场、$B_x$ 有界和权的衰减；也可直接用有界漂移的标量抛物比较。

### 从平均恢复点值

记 $D(t)=\operatorname{ess\,sup}_x\operatorname{ess\,osc}_y u(t,x,\cdot)$。有 $|u-m|\le D$ 及 $S\le D^2/4$。后一不等式由每个截面上 $\langle(u-u_{\min})(u_{\max}-u)\rangle\ge0$ 和两数的算术几何平均不等式得到。对任意 $\rho>0$ 置
$$
 G_-(t,\rho)=\|(m(t,x)-B(t,x))_+\|_{L^\infty_x},
 \qquad G_+(t,\rho)=\|(B(t,x+\rho)-m(t,x))_+\|_{L^\infty_x}.
$$
于是
$$
\begin{aligned}
 u(t,x,y)&\le\sup m(0)+D(t)+G_-(t,\rho)+(t+I(t))/(2\rho),\\
 u(t,x,y)&\ge\inf m(0)-D(t)-G_+(t,\rho)-I(t)/(2\rho).
\end{aligned}\tag{4}
$$
只要对一个固定长度有这些差量的共同界，(4) 即为点态界。这里对上界用左侧平均，对下界用右侧平均。向右下降的压缩跳跃给这两个正部的贡献均为零。

一个便于估算的版本是 $m(t,x+h)-m(t,x)\le J(t)+K(t)h$ 对 $h>0$ 成立，$J,K\ge0$。分别积分可得 $G_\pm\le J+K\rho/2$。对 (4) 的 $\rho$ 取最优值得
$$
\begin{aligned}
 \sup u(t)&\le\sup m(0)+D(t)+J(t)+\sqrt{K(t)(t+I(t))},\\
 \inf u(t)&\ge\inf m(0)-D(t)-J(t)-\sqrt{K(t)I(t)} .
\end{aligned}\tag{5}
$$
零系数的情况按 $\rho\downarrow0$ 或 $\rho\uparrow\infty$ 取极限。特别地，$D,J$ 有界且 $tK(t)$ 有界就足以覆盖一个有限时间段。式 (3)–(5) 均无指数反应屏障的截止时间。它们只涉及纵向速度，横向速度的全域幅值仍须另行控制。

### 两个压缩层与初始数据

若 $u=U+C_1(x-X_1)+C_2(x-X_2)$，其中 $C_i$ 向右非增、值域长度为 $d_i$，$X_i=X_i(t,y)$，则
$$
 D(t)\le\|\operatorname{osc}_y U\|_{L^\infty_x}+d_1+d_2 .
$$
而 $m(t,x+h)-m(t,x)\le\langle U(t,x+h)-U(t,x)\rangle$。因此 (5) 的增量条件只需检查横向平均后的余项。两层相交、相切或调换次序均不改变这两项计算。这个结果没有控制分解的实际余项，也不假定两层在指定解中已经形成。

在指定热初值上 $0\le m(0)\le17/8$、$D(0)\le1/4$，故 $S(0)\le1/64$。这里使用 $\|\psi_x\|_\infty<1/8$ 和纵向正热核。初始平面剖面的分布导数由有界函数及一个负跳跃组成，扰动的纵向二阶导数有界，所以 $J(0)=0$ 时 $K(0)$ 也可对小黏性一致选取。较晚时间的 (4) 或 (5) 不由初时刻的检查推出。[热初值单侧斜率](定理C续证-自洽点火前沿与黏性校正.md)

对已构造的原二维短时解，可以在整个 $[0,T_0]$ 核对此判据。沿用前稿 $u^\nu=Z^\nu+p^\nu+e^\nu$，其中 $Z_x^\nu\le C$、$p^\nu$ 有一致 $H^6$ 界、$\|e^\nu\|_\infty\le C e^{-c_0/\nu}$。于是 $D(t)\le2\|p^\nu\|_\infty+2\|e^\nu\|_\infty$，并可取 $K=C+\|p_x^\nu\|_\infty$、$J=2\|e^\nu\|_\infty$。这里完全不需要 $e_x^\nu$ 的一致界。这个检查覆盖的是已有的交汇前时段。[短时分解及其全通道误差](定理C续证-共同短时间的二维耦合黏性解.md)

## 2. 用随动通量的正向变化控制截面均值

这里给出独立于 (4) 的另一个充分条件。任选常速度 $c$，令 $n(t,\xi)=m(t,\xi+ct)-c$，$W_c(t,\xi)=W(t,\xi+ct)$。假设存在 $h\ge0,\ h\in L^1(0,T)$ 及常数 $B_0$，使 $0\le W_c(0,\xi)\le B_0$，并且
$$
 W_c(t,\xi)-W_c(s,\xi)\le \int_s^t h(\tau)d\tau
 \quad(0\le s\le t\le T). \tag{6}
$$
可取几乎处处空间位置上的单侧时间代表。记 $H(t)=\int_0^t h$，
$A_0=\sup_\xi[n(0,\xi)^2/2-\nu n_x(0,\xi)]+B_0$。则
$$
 |m(t,x)-c|\le\sqrt{2(A_0+H(t))},\qquad
 \Sigma(t,x)\le2(B_0+H(t)). \tag{7}
$$
因此还控制 $\langle(u-c)^2\rangle$ 的时空上确界。若要由 (7) 得到 $u$ 的点值，仍需控制单个截面上 $u-m$ 的峰值。指定初值可取 $B_0=65/128$，且 $\nu\|m_x(0)\|_\infty\le(17/8)\sqrt{\nu/\pi}$，由热核导数的 $L^1$ 范数直接得到。

**光滑场的推导。** 在原坐标置 $F=(m-c)^2/2+W-\nu m_x$。由 (1) 有 $(\partial_t+c\partial_x)m=-F_x$，再微分一次给出
$$
 F_t+m F_x-\nu F_{xx}=(\partial_t+c\partial_x)W.
$$
最大值原理因而控制 $F$ 的上侧。下文给出不需要 $W_t$ 为函数的证明。

在随动坐标取原函数 $P_\xi=-n$，固定只依赖时间的加法常数，使
$$
 P_t=\nu P_{\xi\xi}+P_\xi^2/2+W_c .
$$
具体可先取原函数在一个固定光滑单位质量紧支权下的均值为零，再补回 $-\nu n_\xi+n^2/2+W_c$ 在该权下的均值的时间积分。这由 (1) 的分布形式验证。对每个固定 $\nu$，$P$ 至多线性空间增长，$P_t,P_{\xi\xi}$ 局部平方可积。对有限时间区间，均值中的 $\nu n_\xi$ 可分部积分将导数放到权上。由链式法则，$e^{P/(2\nu)}$ 满足热方程加零阶系数 $W_c/(2\nu)$；这给出以下比较所用的序关系。全直线上指数增长函数的热比较可用增长更快的正屏障 $e^{Ct}\cosh(a\xi)$ 在有限区间证明，再移去截断。[非齐次 Burgers 方程的 Hopf–Cole 变换](https://arxiv.org/abs/solv-int/9812014)

令 $P_0=P(0)$。先将 $P(t)$ 与上屏障 $P_0+A_0t+\int_0^t H(s)\,ds$ 比较。它在 $t=0$ 取同一初值，且由 (6) 压住方程右端。其次对任意 $\delta>0$ 比较 $P(t+\delta)$ 与
$$
 P(t)+A_0\delta+\int_t^{t+\delta}H(s)\,ds .
$$
第一次比较使初值有序；由于 $W_c(t+\delta)-W_c(t)\le H(t+\delta)-H(t)$，序关系在 $t+\delta\le T$ 保持。除以 $\delta$ 取极限，得分布意义上的 $P_t\le A_0+H(t)$。于是对几乎每个固定 $t$，
$$
 \nu n_\xi\ge n^2/2+W_c-A_0-H(t)\ge n^2/2-A_0-H(t).
$$
取任意 $r>\sqrt{2(A_0+H(t))}$，由 $(n-r)^2\ge0$ 得 $n_\xi\ge(r/\nu)(n-r)$。有界、局部绝对连续的 $n$ 若在某点大于 $r$，向右积分即迫使 $n-r$ 至少指数增长，与有界性矛盾。对 $-n(-\xi)$ 同样推导下界并令 $r$ 下降到端值。方差界直接由 $p\ge0$ 和 (6) 得到。$A_0$ 非负，因为有界光滑 $n(0)$ 不可能在整线具有严格正的一致导数下界。

条件 (6) 有两个直接的检验。若 $W(t,x)=W_*(x-ct)$，则 $h=0$，无需控制 $W_*'$ 或黏性层厚度。对原反应进度，$\lambda$ 随 $x$ 非增。若每条线和每一进度水平的超水平集右端在 $[s,t]$ 上向右位移至多为 $c(t-s)$，则 $\lambda(t,\xi+ct,y)\le\lambda(s,\xi+cs,y)$，其截面平均对 (6) 的正向增量贡献为零。这是可检验的几何条件，还没有由指定初值证明其在交汇阶段成立。

对方差项也可检查曲面运动的影响。设上一节两个定形单调层在 $y$ 上各有至多 $N_i$ 个单调段，并有 $|X_{i,t}-c|\le A_i |X_{i,y}|$。则各单调段的换元给出
$$
 \langle |(\partial_t+c\partial_x) C_i(x-X_i)|\rangle
 \le A_i N_i d_i/L .
$$
常值段的被积函数为零。由 $D_c\Sigma=2\langle(u-m)D_cu\rangle$（此处 $D_c=\partial_t+c\partial_x$），对任意与 $y$ 无关的 $b(t,x)$ 有
$$
 |D_c\Sigma|\le 2D(t)\left(\langle|D_c U-b|\rangle+\sum_i A_i N_i d_i/L\right).
$$
这些公式适用于足够正则的分解。它们允许同一纵向位置上有多个薄层穿过；若某个横向切点的传播速度与 $c$ 不匹配，所写的检验条件可能失效。

## 3. 为什么仅凭正源总量不能把平均估计提升为点态估计

考虑一个辅助问题，保留非线性黏性 Burgers 输运、刚壁、上游零态及 $\lambda_x=-R,\ 0\le\lambda\le1$，将反应本构换成给定的非负光滑源。存在一列这样的正黏性解，全部取零初速、$v=0$，在 $[0,1]$ 上同时满足
$$
 \sup_t\int_\mathbb R R_N(t,x)\,dx\le N^{-1/2},\qquad
 \sup_t\|u_N^\nu(t)\|_{L^2_x}\longrightarrow0,\qquad
 \sup_x u_N^\nu(1,x)\longrightarrow\infty . \tag{8}
$$
因此原型 (2) 中甚至可取 $\Sigma=0$。对任何固定 $\rho$，区间平均在全时段仍至多为 $1/(2\rho\sqrt N)$。下面先构造光滑的无黏参照，再明确选取一列正黏性。

令 $r_j=4^{-j},\ s_j=1-r_j$，$j=1,\ldots,N$。取 $0\le\chi\le1$ 光滑、支于 $[-1,1]$、在 $[-1/2,1/2]$ 为 1；取光滑非减 $\vartheta$，在 $t\le0$ 为 0、在 $t\ge1$ 为 1。记 $\eta_N=\eta/\sqrt N$，其中 $\eta>0$ 为稍后固定的小常数。定义
$$
 a_j(t)=\eta_N\vartheta(2(t-s_j)/r_j),\quad
 b_j(t)=\int_0^t a_j(\tau)d\tau,\quad
 X(t,\alpha)=\alpha+\sum_{j=1}^N b_j(t)\chi(\alpha/r_j).
$$
在 $[0,1]$ 有 $b_j\le\eta_N r_j$。不同 $j$ 的 $\chi'(\alpha/r_j)$ 支集互不相交；故 $\eta\|\chi'\|_\infty\le1/2$ 时 $1/2\le X_\alpha\le3/2$。$X$ 因此为全直线的光滑双射。置 $U(t,X)=X_t$、$f_N(t,X)=X_{tt}$，链式法则给出 $U_t+U U_x=f_N$。各 $a_j'$ 的支集也互不相交，所以 $f_N\ge0$ 且
$$
 \int f_N dx=\int \sum_j a_j'(t)\chi(\alpha/r_j)X_\alpha\,d\alpha
 \le3\eta_N\|\vartheta'\|_\infty\int\chi .
$$
把 $\eta$ 取到使右端不超过 $1/(2\sqrt N)$，并取 $R_N=2 f_N,\ \lambda_N(t,x)=\int_x^\infty R_N(t,z)\,dz$。在中心轨迹上 $U(1,X(1,0))=N\eta_N=\eta\sqrt N$。另一方面，由 $X_\alpha\le3/2$ 和 $L^2$ 三角不等式，$\sup_t\|U(t)\|_2\le C\eta_N\sum_j\sqrt{r_j}\le C'\eta_N$。

对同一个 $f_N$ 解 $u_t+u u_x=\nu u_{xx}+f_N$，初值为零。对每个 $N$，源光滑紧支，标量抛物存在及比较给出该时段上的有界光滑解，且 $u\ge0$。这也可由热积分式短时构造，再用 $\int_0^t\|f_N(s)\|_\infty ds$ 的常数空间上屏障延续。设 $w=u-U$，有
$$
 w_t+u w_x-\nu w_{xx}=-U_xw+\nu U_{xx},\qquad w(0)=0 .
$$
标量比较给出 $\sup_t\|w\|_\infty\le C_N\nu$。将差方程改写为 $\partial_t w+\partial_x(Uw+w^2/2)=\nu w_{xx}+\nu U_{xx}$ 并乘 $w$，得 $\sup_t\|w\|_2\le C_N'\nu$：输运的体项是 $-\int U_x w^2/2$，其余用 Cauchy–Schwarz 和 Gronwall。固定 $N$ 时常数有限。取 $\nu_N\downarrow0$ 使两误差皆小于 $1/N$，即得 (8)。$\lambda_N$ 只反映给定源的质量；在零速度初值上任意施加这种脉冲不满足项目的点火律。此例检验由源总量直接控制峰值的推理，不能用作定理 C 的反例。

## 4. 第 6B 轮的边界

(3) 是原方程对平均速度的先验估计，放热项的贡献完全由进度范围给出。(4) 给出恢复点值的有限尺度条件，(7) 给出避开纵向斜率的截面均方估计。在已有交汇前解上，(5) 的条件已经核对。尚未从指定数据在更晚时间独立得到横向振幅和纵向均值增量界，或得到 (6) 并控制截面上的尖峰。原解延续、横向速度幅值及交汇处进出波形的匹配仍待证明。

Lean 新增核验矩形两端的通量恒等式、源项区间、随动总通量方程的微分代数，以及整线上有界可微函数满足 Riccati 单侧微分不等式时的上界。分布平均、抛物比较、弱解的时间差分论证及例 (8) 为纸面证明。[Lean 源码](TriplePoint.lean) · [独立进程审计](TriplePoint-audit.txt)
