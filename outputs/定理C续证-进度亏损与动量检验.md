# 第 6B 轮续证 · 反应进度的单侧误差与条带放热的动量检验

之前的速度估计要求在某个固定长度 $h$ 上逐时控制截面平均放热量。本稿先用原反应约束估计进度低于参考值的部分，再利用原动量方程识别另一侧误差。所有速度误差都可按普通的平方积分计算。记 $\langle\cdot\rangle$ 为归一化横截面平均，$m=\langle u\rangle$，$p=\langle\lambda\rangle$，$K=\langle u^2\rangle$。带横线的量表示参考场。[前稿的条带判据](定理C续证-均速单侧增量与放热集中.md) · [原方程和解类](弱放热爆震三波点-最终目标定理C.md)

## 1. 反应约束给出与实际速度峰值无关的单侧误差

记 $a=\theta q>0$，$\beta=\theta\sqrt q$，$j=\mathbf1_{\{\sqrt q\,u+q\lambda\ge1\}}$，$b=k e^{\beta u}j$。沿下游坐标 $s=-x$ 有 $\lambda_s=R=b(1-\lambda)e^{a\lambda}$。设参考场满足同一反应约束，$\bar R\le B_R$，在 $\bar R>0$ 处满足
$$
 \sqrt q\,\bar u+q\bar\lambda\ge1+\kappa,\qquad \kappa>0.
$$
假设在上游端 $x=b_0$ 有 $\bar\lambda=0$，允许 $b_0$ 随 $t,y$ 变化。对 $x\le b_0$ 定义 $d=\min(1,\kappa/(2q))$、$C_1=\max(\beta,2\sqrt q/\kappa)$。则对几乎每条纵线，
$$
 (\bar\lambda-\lambda)_+(t,x,y)
 \le \frac{e^a C_1}{d}\int_x^{b_0}\bar R\,|u-\bar u|\,dz
 \le \frac{e^a C_1\sqrt{B_R}}{d}
        \left(\int_x^{b_0}|u-\bar u|^2\,dz\right)^{1/2}. \tag{1}
$$
在参考进度为零的上游，左边为零。若要在一个内区间控制左边的上确界，只需把右边积分从该区间左端开始。常数只用模型参数与参考场，实际场允许多次点火。

**证明。** 令 $H(l)=(1-e^{-al})/a$。$e^{-a}\le H'(l)\le1$，且 $(H(\lambda))_s=b(1-\lambda)$。取 $z=H(\bar\lambda)-H(\lambda)$。在 $0<z<e^{-a}d$ 上有 $0<\bar\lambda-\lambda<d$，因而
$$
 z_s=(\bar b-b)(1-\bar\lambda)-b(\bar\lambda-\lambda)
 \le(\bar b-b)_+(1-\bar\lambda).
$$
在双方点火处，$[1-e^{-\beta(\bar u-u)}]_+\le\beta|\bar u-u|$。只有参考场点火且 $\bar R>0$ 时，实际场的熄火条件与上述进度差给出 $\sqrt q(\bar u-u)>\kappa-qd\ge\kappa/2$。当 $\bar R=0$ 时右边至多为零。综上，在上述开集 $z_s\le C_1\bar R|u-\bar u|$。用绝对连续链式法则截断 $z$ 到 $[0,e^{-a}d]$，其导数在两个平坦部分及端值水平集上几乎处处为零。在 $b_0$ 的截断值为零，沿下游积分即可。最后，截断值至少为 $e^{-a}d(\bar\lambda-\lambda)_+$，且 $\int_x^{b_0}\bar R\,dz\le1$。Cauchy–Schwarz 给出 (1) 的第二式。

**指定初值。** 在原数据的波后 $\bar u\ge7/8$、波前 $\bar\lambda=0$，可取 $\kappa=\sqrt q(7/8)-1>0$。原速度的纵向总变差逐线一致有界：平面部分由单调光滑段和一个跳跃组成，扰动光滑紧支。热核的平移估计给出 $\|H_\nu*u_0-u_0\|_{L^1_x}\le C\sqrt\nu$，再用初始幅值界得到逐线 $L^2_x$ 误差 $C\nu^{1/4}$。由 (1)，热初值的进度亏损在全通道至多为 $C\nu^{1/4}$。在已有 $[0,T_0]$ 的无黏参考解上，波后 $\bar u\ge3/4$，唯一前沿 $x=t$ 之前为零，所以该时段也有共同的 $\kappa>0$。[短时参考解及点火间隔](定理C续证-短时熵解与黏性动量残差.md)

## 2. 单靠速度的平方误差无法控制反向误差

下面只检验固定时刻从速度到进度的映射，保留原非线性反应律。取平面参考剖面，在严格点火的内部选 $x_0$ 使 $\bar\lambda(x_0)<1/2$。令
$$
 F(l)=\int_0^l\frac{e^{-ar}}{1-r}\,dr,\qquad
 A=F(\bar\lambda(x_0)+1/4)-F(\bar\lambda(x_0))>0 .
$$
在点火区域 $-\partial_x F(\lambda)=k e^{\beta u}$。取非负光滑单位质量函数 $\phi$ 支于 $(0,1)$。令扰动后的速度在 $[x_0,x_0+1/n]$ 内满足
$$
 k e^{\beta u_n}=k e^{\beta\bar u}+A n\phi(n(x-x_0)),
$$
在其外取 $\bar u$。对大 $n$，整段原本已点火，速度只增加。上游解相同，下游速度仍高于 $\ell=1/\sqrt q$，所以积分构造给出的进度满足原开关。特别地 $\lambda_n(x_0)=\bar\lambda(x_0)+1/4$，且
$$
 \int_{x_0}^{x_0+1/n}R_n\,dx\longrightarrow 1/4 .
$$
速度扰动支集长 $1/n$、幅值 $O(\log n)$，所以每个有限 $L^r_x$ 范数都趋零。甚至对 $0<c<\beta$，$\int(e^{c|u_n-\bar u|}-1)\,dx=O(n^{c/\beta-1})$。对 $x_0$ 左侧任一固定的紧邻区间，$F(\lambda_n)-F(\bar\lambda)=A$，进度的局部 $L^1_x$ 超额也持续存在。此例使用空间反应约束；给定剖面序列没有被构造成指定初值的动量演化。结论限于用单时刻速度误差直接推断两侧进度误差的做法。

## 3. 加入动量方程后，能识别两个方向的时空误差

**条件命题。** 在同一开时段上，设原黏性解的 $u^\nu\to\bar u$ 在每个有界纵向区间、完整横截面及紧内时间区间上强 $L^2$ 收敛，$\nu\downarrow0$。假定有一个参考场满足原无黏截面动量方程和逐线反应约束，具有第 1 节的参考点火间隔和有界参考反应率。其零进度前沿在各紧时间段一致有界，$\bar p$ 向上游趋于零、向下游趋于一。则
$$
 \lambda^\nu\longrightarrow\bar\lambda,\qquad
 R^\nu\longrightarrow\bar R\qquad\text{局部强 }L^1_{t,x,y}. \tag{2}
$$
这里的空间积分可以包括完整横截面。两种收敛都不需要实际速度对 $\nu$ 的一致上界。

**证明。** 刚壁使横向通量的截面平均导数项消失，故
$$
 m^\nu_t+\tfrac12\partial_x(K^\nu+p^\nu)=\nu m^\nu_{xx},
 \qquad \bar m_t+\tfrac12\partial_x(\bar K+\bar p)=0 .
$$
局部强 $L^2$ 给出 $m^\nu\to\bar m$ 强 $L^2$、$K^\nu\to\bar K$ 强 $L^1$，并使黏性项分布趋零。由 $0\le p^\nu\le1$，任一局部弱星聚点 $p_*$ 都满足 $\partial_x(p_*-\bar p)=0$。因此 $p_*=\bar p+c(t)$。对几乎每个 $t$，上下游两端的参考进度和 $0\le p_*\le1$ 分别给出 $c(t)\ge0$ 和 $c(t)\le0$。所以 $p^\nu$ 弱星收敛到 $\bar p$。

另一方面，(1) 对横向和时间积分，使 $\langle(\bar\lambda-\lambda^\nu)_+\rangle$ 在紧盒上强 $L^1$ 趋零。由
$$
 \langle|\lambda^\nu-\bar\lambda|\rangle
   =p^\nu-\bar p+2\langle(\bar\lambda-\lambda^\nu)_+\rangle
$$
及刚得到的弱星收敛，进度即强收敛。在任意子列上再取子列，使 $u^\nu,\lambda^\nu$ 几乎处处收敛。参考 $\bar\lambda<1$ 处，参考开关要么严格关闭，要么以间隔 $\kappa$ 开启；$\bar\lambda=1$ 处的剩余因子 $1-\lambda^\nu$ 趋零。于是 $R^\nu\to\bar R$ 几乎处处。对非负光滑时空截断 $\xi$，由 $R^\nu=-\lambda^\nu_x$ 分部积分，有 $\int\xi R^\nu\to\int\xi\bar R$。再用 $\min(R^\nu,\bar R)\le\bar R$ 作支配收敛，展开 $\int\xi|R^\nu-\bar R|$ 即得 (2)，从子列准则返回原列。这一步使用非负密度的积分收敛论证。[Scheffé 的原论文题录](https://www.jstor.org/stable/i312751)

对每个紧内时间段 $J$，反应率的收敛还可覆盖整条通道。两端的参考进度给出 $\int_{\mathbb R}\langle\bar R\rangle\,dx=1$（几乎每个 $t$），实际质量至多为一。因此对每个 $A>0$，
$$
 \limsup_{\nu\to0}\int_J\int_{|x|>A}\langle R^\nu\rangle\,dx\,dt
 \le |J|-\int_J\int_{-A}^{A}\langle\bar R\rangle\,dx\,dt
 =\int_J\int_{|x|>A}\langle\bar R\rangle\,dx\,dt .
$$
令 $A\to\infty$，右侧趋零。结合 (2)，得到 $\int_J\int_{\mathbb R}\langle|R^\nu-\bar R|\rangle\,dx\,dt\to0$。进度等于从该点到上游的反应率积分，故进一步有
$$
 \int_J\Big\langle\|\lambda^\nu(t,\cdot,y)-\bar\lambda(t,\cdot,y)\|_{L^\infty_x}\Big\rangle_y\,dt
 \ \le\ \int_J\int_{\mathbb R}\langle|R^\nu-\bar R|\rangle\,dx\,dt
 \ \longrightarrow0 . \tag{3}
$$
这同时给出 $\int_J\|p^\nu(t)-\bar p(t)\|_{L^\infty_x}\,dt\to0$。若 $B_R h<1/8$，则存在某条长度 $h$ 的条带放热量超过 $1/8$ 的时刻集合，在 $J$ 中的测度趋零：任一条带质量至多为 $B_R h+2\|p^\nu(t)-\bar p(t)\|_\infty$。第 6B 轮的既有判据还须逐时一致控制。

## 4. 逐时的条带条件可用有限个动量测试检验

令 $\mu_t^\nu(dx)=\langle R^\nu\rangle(t,x)\,dx$，其整线质量至多为一。取有界密度 $\bar\mu_t=\langle\bar R\rangle dx$ 的单位质量参考族，要求在所考察时段一致紧，即任给 $\epsilon>0$ 可选紧区间使其外的参考质量至多 $\epsilon$。设密度至多 $B_R$。取非负紧支光滑权 $0\le\psi_0\le1$ 在该区间等于一。固定 $h>0$，用有限个网格点 $x_j$（间隔 $h$）覆盖所有能够碰到 $\operatorname{supp}\psi_0$ 的长度 $h$ 区间的左端。使每个这样的区间含于某个 $[x_j,x_j+2h]$。选 $0\le\chi_j\le1$，在后者等于一，光滑支于 $[x_j-h,x_j+3h]$，再令 $\psi_j=\psi_0(1-\chi_j)$。

只须对这有限多个固定权（包括 $\psi_0$）逐时验证**下界**
$$
 \int\psi_j\,d\mu_t^\nu\ \ge\ \int\psi_j\,d\bar\mu_t-\eta. \tag{4}
$$
则对所有 $x$ 有 $\mu_t^\nu([x,x+h])\le\epsilon+4B_Rh+\eta$。证明是为给定条带选择在其上为零的 $\psi_j$。参考测试质量至少为 $1-\epsilon-4B_Rh$，而实际条带内质量与测试质量之和至多为一。完全处于 $\operatorname{supp}\psi_0$ 外的条带取 $\psi_0$。例如 $\epsilon,\eta,4B_Rh$ 各至多 $1/32$，总额即严格低于 $1/8$。有限权只随参考、时段和固定尺度选取。

对每个这种权，若参考满足上述截面动量方程，则测试质量的差恰等于
$$
 2\frac{d}{dt}\int (m^\nu-\bar m)\psi_j\,dx
 -\int(K^\nu-\bar K)\psi_j'\,dx
 -2\nu\int m^\nu\psi_j''\,dx . \tag{5}
$$
这是动量方程的分布恒等式，空间动量矩有局部绝对连续时间代表。因而 (4) 可直接在速度的动量矩和二次通量上检验。若已控制瞬时局部平方误差，第二项由 $|\int(K^\nu-\bar K)\psi_j'|\le\|\psi_j'\|_\infty\|u^\nu-\bar u\|_2(\|u^\nu-\bar u\|_2+2\|\bar u\|_2)$ 控制（在权的支集上用归一化截面测度），第三项带有因子 $\nu$。余下只需控制有限个矩的时间导数的下侧。仅知道矩本身收敛时，仍可能有很短的时间区间发生大的导数偏差。式 (4)–(5) 也允许直接估计三项的组合。

一种用过去时间段检验导数下界的方式如下。记 $D_j(t)=\int(m^\nu-\bar m)\psi_j$。若 $|D_j|\le e$ 且分布意义上 $D_j''\ge-H$，其中 $H\ge0$ 为共同常数，则对几乎每个 $t$ 及已有的时间长度 $\tau>0$ 有
$$
 D_j'(t)\ge [D_j(t)-D_j(t-\tau)]/\tau-H\tau/2
             \ge-2e/\tau-H\tau/2 . \tag{6}
$$
这是凸函数 $D_j(t)+Ht^2/2$ 的左割线不等式。若 $e,H>0$ 且已有足够长的前置时段，可取 $\tau=2\sqrt{e/H}$ 得下界 $-2\sqrt{eH}$。例如把该损失的两倍与 (5) 后两项的绝对误差之和控制到 $\eta$ 即可使用 (4)。式 (6) 为充分条件；实际交汇区矩的二阶时间下界尚未取得。

## 5. 在原问题中的适用范围

已有交汇前时段的无黏参考具有有界前沿和一致点火间隔，且因波后速度有正下界，累计反应强度向下游一致趋于无穷，平均进度一致趋于一。已构造子列的纵向速度局部强收敛且在此时段有共同幅值界，因而在完整横截面的局部纵向区间上强 $L^2$ 收敛。上述论证可在该时段识别进度与反应率。[已有短时解与收敛证明](定理C续证-共同短时间的二维耦合黏性解.md)

在交汇时段，参考场、实际速度的平方误差和 (5) 的逐时下界仍待由演化取得。即使条带条件成立，上一稿所需的横向振幅、方差尺度估计，以及横向速度和共同延续也仍需证明。Lean 中的辅助命题涉及进度换元的导数、进度亏损区内的符号估计、可微情形下的单侧比较、截断量对实际亏损的控制、条带外测试质量给出的上界，以及利用参考两端值确定常数。带开关的绝对连续链式论证、时空强收敛和有限测试族的构造为纸面证明。[Lean 源码](TriplePoint.lean) · [公理审计](TriplePoint-audit.txt)
