# 第 6A 轮 · 固定源黏性 Burgers 解的横向反馈

取已指定的热核初值 $u_i=H_\nu*_x(U_{\rm ZND}+\psi_x)$，其中扰动的纵向支集在 $[-2,-1]$。令 $v_i=H_\nu*_x\psi_y$，按原点火阈值和上游归一化确定 $\lambda_i$。本轮研究前稿式 (6)、(8) 的同一个解

$$
z_t+zz_x=\nu z_{xx}+f^\nu,\qquad
f^\nu(t,x,y)=[R(u_i,\lambda_i)/2-\partial_y v_i](x-t,y),
\qquad z(0)=u_i .
$$

写 $P g(x,y)=\int_x^\infty g(a,y)\,da$，$V^\nu=-\partial_y Pz$。[固定源子问题及其上游归一化](定理C续证-第二次更新的发散与非线性纵向子问题.md)

**定理。** 存在仅依赖指定数据的 $T>0,\nu_0>0,C<\infty$，使

$$
\sup_{0<\nu\le\nu_0}\ \mathop{\rm ess\,sup}_{0<t<T}
\|\partial_y V^\nu(t)\|_{L^\infty(\mathbb R\times(0,20))}\le C. \tag{1}
$$

特别地，对 $0<S\le T$，所需单侧反馈的时间积分至多为 $CS$。证明使用初始点火界面和扰动支集之间的正距离。时间 $T$ 无需依赖黏性，能否延续至交汇时刻留给原耦合问题。

## 1. 平移纵向坐标，使点火位置与横向变量无关

令 $b=b_\nu(y)$ 是 $u_i(b,y)=1/\sqrt q$ 的唯一位置，$X=x-b(y)$，$U(t,X,y)=(Pz)(t,X+b(y),y)$。于是移动源的点火界面为 $X=t$，与 $y$ 无关。定义

$$
U_0=(Pu_i)(X+b,y),\qquad
Q(t,X,y)=\big[\lambda_i/2-P(\partial_y v_i)\big](X+b-t,y).
$$

纵向积分并利用上游零通量得到

$$
 U_t=\nu U_{XX}+\tfrac12 U_X^2+Q,\qquad U(0)=U_0 . \tag{2}
$$

下列数据界的常数对小 $\nu$ 一致。所有横向导数均在固定 $X$ 下计算。

1. $U_{0,X},Q,Q_X$ 有界，其中 $Q_X$ 取弱导数。$U_{0,y},U_{0,yy},Q_y,Q_{yy}$ 在全域有界。$U_0$ 在负无穷至多线性增长。
2. 在 $X\ge-3/4$ 的初始区以及 $X-t\ge-3/4$ 的源区，以上四个含 $y$ 的导数绝对值至多为 $C e^{-c/\nu}$。
3. 在 $X\le-1/4$，$U_0,Q$ 的所有一、二阶空间导数一致有界。全域上 $\|U_{0,XX}\|_\infty\le C(1+\nu^{-1/2})$、$\|U_{0,Xy}\|_\infty\le C$。

说明这些界在点火面处成立尤为重要。前稿已证 $|b|\le A\sqrt\nu$ 且 $|b'|+|b''|\le C e^{-c/\nu}$。写 $u^\sharp(s,y)=u_i(s+b(y),y)$。对 $s<0$，有

$$
\lambda_i(s+b,y)=D(I),\qquad
I=k\int_s^0 e^{\beta u^\sharp(a,y)}\,da,\qquad
D(0)=0,\quad D'=(1-D)e^{\theta qD},\quad \beta=\theta\sqrt q.
$$

对 $s\ge0$ 它恒为零。在固定 $s$ 下微分没有移动端点项。$\|u_i{}_x\|_{L^1_x}$ 一致有界，$\|u_i{}_{xx}\|_{L^1_x}\le C\nu^{-1/2}$，由初值的纵向 BV 和热核的一阶导数得到。展开 $u^\sharp_y,u^\sharp_{yy}$，含未平移的显式横向导数的项来自光滑紧支扰动；其余项带有 $b',b''$，足以吸收热导数的幂次损失。故两阶横向导数的 $L^1_x$、$L^\infty_x$ 范数均有界，$I_y,I_{yy}$ 有界，$D',D''$ 在 $I\ge0$ 有界。在 $-3/4\le s<0$ 的积分段内，扰动热尾和含 $b',b''$ 的项均指数小。$D(I)$ 两侧的横向导数在 $s=0$ 都取零。$Pu_i=P(H_\nu*U_{\rm ZND})-H_\nu*\psi$；$P(\partial_y v_i)$ 及其横向导数在前导区有相同的高斯尾，可直接积分紧支数据的热卷积得到。远离前导波时，平面初值各所需导数有界，初始跳跃贡献为指数小的热尾。对 $\lambda_{i,x}=-R$ 再微分一次给出第 3 项。以上区域可向外略微放宽，例如第 2 项用 $-13/16$ 仍成立。[初始点火界面估计，式 (9)–(11)](定理C续证-弯曲界面与初始通量.md)

以下可先在 $X$ 方向以半径 $\varepsilon<1/64$ 的光滑紧支核卷积 $Q$。三个数据界在所列区域仍以统一常数成立，远离界面的界使用略放宽的区域。第 5 节将恢复原折角源。

## 2. 加权路径的越区概率

置 $Z=\exp(U/(2\nu))$，(2) 给出 $Z_t=\nu Z_{XX}+Q Z/(2\nu)$。对固定 $t,X,y$，取标准布朗运动 $B$，写

$$
X_s=X+\sqrt{2\nu}B_s,\qquad
A=U_0(X_t,y)+\int_0^t Q(t-s,X_s,y)\,ds,\qquad
E_* F=\frac{E[F e^{A/(2\nu)}]}{E[e^{A/(2\nu)}]} .
$$

Feynman–Kac 表示给出 $U=2\nu\log E e^{A/(2\nu)}$。线性增长的 $U_0$ 由高斯指数矩支配，可先截断再取极限。恢复的解具有有界纵向梯度（路径平移及第 1 节的 Lipschitz 界），对光滑源其负梯度即前稿唯一有界的黏性 Burgers 解。上游 $U_0,Q$ 趋零，故此表示保留上游归一化。对固定 $\nu>0$，第 1 节的横向导数界允许在期望下作两次微分，得到

$$
 U_y=E_* A_y,\qquad U_{yy}=E_* A_{yy}+
               \frac{\operatorname{Var}_*(A_y)}{2\nu}. \tag{3}
$$

其中 $|A_y|+|A_{yy}|\le C$。对原源和下节的光滑延拓，下面的概率估计使用同一常数。[非齐次 Burgers 方程的变换与热方程表示](https://arxiv.org/pdf/solv-int/9812014#page=2)

取 $d=1/16$，$D_t=\sup_{s\le t}|X_s-X|$。设 $a$ 为原路径恒取 $X$ 时的作用量。由纵向 Lipschitz 界，取 $L\ge1$ 足够大，使 $|A-a|\le L D_t$ 对 $t\le1$ 成立。反射原理给出 $\Pr(D_t\ge r)\le4e^{-r^2/(4\nu t)}$。减小 $\nu_0,T$ 使 $\Pr(D_t\le d/4)\ge1/2$ 且 $16LT\le d$。归一化分母至少为 $\tfrac12\exp[(a-Ld/4)/(2\nu)]$。按 $nd\le D_t<(n+1)d$，$n\ge1$，分割尾部，得到

$$
\Pr_*(D_t\ge d)\le
 8\sum_{n\ge1}\exp\!\left(-\frac{n^2d^2}{4\nu t}
                    +\frac{(n+2)Ld}{2\nu}\right)
 \le C \exp\!\left(-\frac{d^2}{8\nu t}\right). \tag{4}
$$

最后一步用 $4Lt(n+2)d\le n^2d^2$，再将高斯级数与几何级数比较。这个界一致于观察点 $X,y$，已包含势函数对路径概率的重新加权。[布朗运动反射原理](https://ocw.mit.edu/courses/15-070j-advanced-stochastic-processes-fall-2013/aca1518a09539a09ddd37428ab0d0268_MIT15_070JF13_Lec7.pdf)

## 3. 两个区域的横向曲率

**前导区 $X\ge-1/2$。** 再取 $T\le1/16$。当 $D_t<d$ 时，$X_t\ge-3/4$ 且 $X_s-(t-s)\ge-3/4$。第 1 节给出 $|A_y|+|A_{yy}|\le C e^{-c/\nu}$。余下路径用 (4) 和全域有界性。因 $\operatorname{Var}_*(A_y)\le E_* A_y^2$，(3) 给出 $|U_{yy}|\le C e^{-c'/\nu}$，减小 $c'>0$ 可吸收 $1/\nu$。

**波后区 $X<-1/2$。** 取光滑函数 $\chi$，在 $X\le-3/8$ 等于 $X$，在右侧平滑截平，使全域 $\chi(X)\le-1/4$，一、二阶导数有界。令 $\widetilde U_0=U_0(\chi(X),y)$、$\widetilde Q=Q(t,\chi(X),y)$，并以相同 $\nu$ 解 (2)。延拓数据的一、二阶空间导数全域一致有界。写 $\mathcal L=\partial_t-\nu\partial_{XX}-\widetilde U_X\partial_X$，令 $K=\widetilde U_{XX},\,M=\widetilde U_{Xy},\,N=\widetilde U_{yy}$。直接微分得

$$
\mathcal L K=K^2+\widetilde Q_{XX},\qquad
\mathcal L M=KM+\widetilde Q_{Xy},\qquad
\mathcal L N=M^2+\widetilde Q_{yy}. \tag{5}
$$

取 $k(0)\ge\|K(0)\|_\infty+1$、$k'=k^2+\|\widetilde Q_{XX}\|_\infty+1$（右端范数取全时间上界）。在这个标量方程的公共短时间窗内，用 $\pm k$ 作屏障，最大值原理给出 $|K|\le k$。后两式依次以线性 Gronwall 和时间积分给出 $|M|+|N|\le C$。对固定黏性，光滑延拓的数据、漂移及所需导数有界；也可由路径公式和光滑数据的导数界先得到依赖 $\nu$ 的界，以便在全直线上应用比较。由 (3) 对延拓解的应用，得到 $\widetilde{\operatorname{Var}}_*(\widetilde A_y)\le C\nu$。

两种路径权重如何比较是此处的关键。在 $G=\{D_t<d\}$ 上，路径全在 $X_s<-3/8$，故 $A=\widetilde A$ 且 $A_y=\widetilde A_y$。两种未归一化权重在 $G$ 上完全一致。由 (4) 缩短时间或减小 $\nu_0$ 可使 $\widetilde{\Pr}_*(G)\ge1/2$，从而两个分母之比 $\widetilde Z/Z\le2$，其中 $Z=E e^{A/(2\nu)}$。取 $m=\widetilde E_* \widetilde A_y$，有 $|m|\le C$，并且

$$
\operatorname{Var}_*(A_y)\le E_*[(A_y-m)^2]
\le 2\widetilde E_*[(\widetilde A_y-m)^2]+C\Pr_*(G^c)
\le C\nu+C e^{-d^2/(8\nu t)} . \tag{6}
$$

代回 (3) 即得波后区 $|U_{yy}|\le C$。这一步用延拓解来估计真实路径的中心二阶矩，所比较的路径均从同一观察点出发。

## 4. 换回物理坐标

从 $X=x-b(y)$ 的链式法则得

$$
(Pz)_{yy}=U_{yy}-2b' U_{Xy}+(b')^2 U_{XX}-b'' U_X. \tag{7}
$$

给出足够的粗纵向界。对 $F=U_X$ 和 $F=U_y$ 分别有
$F_t=\nu F_{XX}+U_X F_X+g$，其中 $g=Q_X$ 或 $Q_y$，$\|F\|_\infty+\|U_X\|_\infty+\|g\|_\infty\le C$。这来自第 1 节、初值和势的纵向 Lipschitz 性、以及 (3)。证明 $\sup_{0\le t\le T}\|F_X\|_\infty\le C/\nu$ 如下。

对长度 $h\le\alpha\nu$ 的时间段用热积分式，$\|\partial_X H_{\nu s}\|_1=C_0/\sqrt{\nu s}$。首段以初始导数估计自由项。对 $J=\sup_{0\le s\le h}\|F_X(s)\|_\infty$ 有

$$
J\le\|F_X(0)\|_\infty+2C_0\sqrt{h/\nu}\,(\|g\|_\infty+\|U_X\|_\infty J).
$$

取 $\alpha$ 足够小即可吸收最后一项，初始导数由第 1 节控制。对 $t\ge\alpha\nu$，改取结束于 $t$、长度恰为 $h=\alpha\nu$ 的区间。令 $J_*=\sup_{0<s\le h}\sqrt{\nu s}\|F_X(t-h+s)\|_\infty$。自由项只用 $\|F\|_\infty$，再用 $\int_0^s [r(s-r)]^{-1/2}\,dr=\pi$，得

$$
J_*\le C_0\|F\|_\infty+2C_0 h\|g\|_\infty
       +\pi C_0\|U_X\|_\infty\sqrt{h/\nu}\,J_* .
$$

再次吸收，在末点除以 $\sqrt{\nu h}$ 得所需的 $C/\nu$。所有界独立于势的平滑宽度。由 $b',b''$ 指数小，(7) 的后三项均指数小；第 3 节控制首项。因此得到 (1)，而在 $x-b_\nu(y)\ge-1/2$ 上甚至有 $|\partial_y V^\nu|\le C e^{-c/\nu}$。

## 5. 恢复原阈值及本轮的结论

因 $Q$ 全域纵向 Lipschitz，有 $\|Q_\varepsilon-Q\|_\infty\le C\varepsilon$。直接比较两个指数权重给出 $\|U_\varepsilon-U\|_\infty\le Ct\varepsilon$。故 (7) 的统一二阶导数界在原坐标下通过分布极限传给 $U(t,x-b(y),y)$。该原函数的负纵向导数就是指定固定源下的 $z$。例如在固定 $\nu$，平滑后的 $f_\varepsilon=-\partial_xQ_\varepsilon$ 局部 $L^1$ 收敛到原源、保持一致幅值；标量加权 $L^1$ 比较亦给出相同的唯一解。壁附近数据与源独立于 $y$，重建的 $V^\nu$ 保留刚壁零迹。由此 (1) 已覆盖原不连续点火律。

从第一次黏性输出重建最大反应进度 $\lambda_z$，取 $f_1^\nu=R(z,\lambda_z)/2-\partial_y V^\nu$。由于 $z$ 的一致幅值界和 $0\le\lambda_z\le1$，有 $\|f_1^\nu\|_\infty\le C$。再由标量比较，下一次给定该源的纵向解满足 $\|z_2^\nu(t)\|_\infty\le\|u_i\|_\infty+Ct$。这里得到了**一次真实黏性输出重建后的有界源**。第 6B 轮仍须控制任意后续更新或直接构造原方程的自洽解，尤其要处理输入点火面可能不再是 $b_\nu(y)+t$ 的情形。

本轮的 Lean 声明核验了归一化矩求导、公共路径上二阶矩的比较、带权高斯尾的逐层指数不等式，以及坐标变换的曲率代数。Feynman–Kac 表示、数据导数估计、最大值原理、分布极限和完整的 (1) 为纸面证明。[Lean 源码](TriplePoint.lean) · [公理审计](TriplePoint-audit.txt)
