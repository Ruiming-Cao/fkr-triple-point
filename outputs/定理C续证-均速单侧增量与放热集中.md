# 第 6B 轮续证 · 截面均速的单侧增量与放热集中

设一族原方程的有界黏性解已存在于同一有限时段 $[0,T]$。每个解自身有界，起初容许其界依赖 $\nu$。沿用截面均值 $m=\langle u\rangle_y$、方差 $\Sigma=\langle(u-m)^2\rangle_y$、平均进度 $p=\langle\lambda\rangle_y$。本稿从均值方程估计 $m(t,x+h)-m(t,x)$，并用原反应律给出一个只在固定区间长度上检验放热量的充分条件。[均值方程与矩形平均界](定理C续证-截面平均与放热总量.md) · [初值、点火律与目标](弱放热爆震三波点-最终目标定理C.md)

## 1. 从原方程控制相邻区间均速的差

记 $W=(\Sigma+p)/2$。前稿证明存在原函数 $P_x=-m$，使
$$
 P_t=\nu P_{xx}+P_x^2/2+W .
$$
对有界函数 $F$ 定义只计中点向上突起的量
$$
 \omega_F(r)=\sup_{0\le d\le r}\operatorname*{ess\,sup}_{s,x}
    [\,2F(s,x)-F(s,x+d)-F(s,x-d)\,]_+ .
$$
定义中的本性上确界允许例外的时空零测集随 $d$ 变化。实际使用时，先取可数稠密的 $d$、统一去除例外时间，再对每个余下时间用 $L^1_{\rm loc}$ 空间平移连续性延伸至所有 $d$。因此对随时间变化的 $d(s)$ 也可代入几乎处处的不等式。

令 $A^-_r(t,x)$、$A^+_r(t,x)$ 分别为 $m$ 在紧邻 $x$ 左、右两侧长度 $r$ 的平均。指定热初值满足 $m(0,x+h)-m(0,x)\le K_0h$，其中 $K_0\ge0$ 对小黏性一致。于是
$$
 A^+_r(t,x)-A^-_r(t,x)
 \le K_0r+2\sqrt{\omega_W(r)}. \tag{1}
$$
这是对已有解的估计。$W$ 允许依赖时间，右边只读取空间差分。

**证明。** 在 $[t-\tau,t]$ 内让两份原函数从同一位置分别平移至 $x\pm r$。具体取 $a(s)=r(s-t+\tau)/\tau$、$Q(s,x)=[P(s,x+a(s))+P(s,x-a(s))]/2$。若 $z_\pm=P_x(s,x\pm a)$，直接代入方程得
$$
 Q_s-\nu Q_{xx}-Q_x^2/2
 =\tfrac12(W_++W_-)+(z_+-z_-)^2/8+a'(z_+-z_-)/2
 \ge W-\omega_W(r)/2-(a')^2/2 .
$$
给 $Q$ 加上最后两项损失的时间积分，即得 $P$ 的上解。两者在段首相等。比较并乘以 2 得
$$
 2P(t,x)-P(t,x+r)-P(t,x-r)
 \le r^2/\tau+\tau\omega_W(r),\qquad 0<\tau\le t. \tag{2}
$$
固定 $\nu$ 时两个梯度有界，比较等价于对差作有界漂移的线性抛物比较。$P$ 至多线性增长，$P-Q$ 由梯度界和 $r$ 控制。弱解版本中 $P_t,P_{xx}$ 局部平方可积，平移的链式法则可用光滑逼近，比较可用带可积空间权的正部能量法，如前稿。只有最终的 (1) 要求常数与黏性无关。

另取 $a(s)\equiv r$ 从初时刻开始比较。初始两侧均速之差至多 $K_0r$，因而 (2) 左侧至多 $K_0r^2+t\omega_W(r)$。由 $P_x=-m$，(2) 左侧正好是 $r(A^+_r-A^-_r)$。当 $\omega_W(r)>0$ 且 $r/\sqrt{\omega_W(r)}\le t$，在 (2) 取这个时间长度；否则用从初时刻起的固定平移。$\omega_W(r)=0$ 也用固定平移。这就给出 (1)，包括 $t=0$。

## 2. 从相邻均值恢复点值

对 $h>0$ 取 $r_j=h2^{-j},\ j=1,2,\ldots$。左侧区间每折半一次，新均值减旧均值等于右半均值减左半均值的一半。右侧区间每折半一次，旧均值减新均值有同样的表达。逐项应用 (1)，由 Lebesgue 微分定理得
$$
 \max\{m(t,x)-A^-_h(t,x),\,A^+_h(t,x)-m(t,x)\}
 \le K_0h/2+\sum_{j\ge1}\sqrt{\omega_W(r_j)}. \tag{3}
$$
该式在几乎处处点成立，允许级数为无穷。在 $x$ 与 $x+h$ 用同一个区间平均，两端的 (3) 相加可控制 $m(t,x+h)-m(t,x)$。例如若 $\omega_W(r)\le C r^\alpha$，则向上增量至多为
$$
 K_0h+\frac{2\sqrt C}{2^{\alpha/2}-1}\,h^{\alpha/2}. \tag{4}
$$
这允许向右下降的非零激波跳跃。关于从 Hamilton–Jacobi 方程的单侧二阶空间估计得到梯度紧性的背景，Ancona、Cannarsa 与 Nguyen 研究了空间非齐次凸 Hamiltonian 的无黏情形。此处的时间依赖有效势、正黏性比较与下面的放热阈值由上述推导给出。[原论文摘要](https://arxiv.org/abs/1504.03200)

## 3. 原反应律给出的单一长度判据

**命题。** 设有共同的 $D_*$ 使 $\operatorname{ess\,sup}_{t,x}\operatorname{osc}_y u\le D_*$。另设存在一个固定 $h>0$ 及与 $\nu$ 无关、关于 $r$ 非减的上界 $\omega_{\Sigma/2}(r)\le w(r)$，满足
$$
 S_h=\sum_{j\ge1}\sqrt{w(h2^{-j})}<\infty .
$$
任取
$$
 0<\delta<\delta_*=\frac{2(\log 2)^2}{\beta^2},
 \qquad \beta=\theta\sqrt q .
$$
若每个候选解在整个时段都满足
$$
 \operatorname*{ess\,sup}_{t,x}\int_x^{x+h}\langle R(t,z,\cdot)\rangle_y\,dz
 \le\delta , \tag{5}
$$
则纵向速度 $u$ 的上下界均可对 $\nu$ 一致选取。条件 (5) 只检验一个长度；所选长度可以很小，但须对整族解相同。指定参数有 $\beta^2=125/27$，故 $\delta_*\simeq0.2076$，可直接取 $\delta=1/8$。后者可用 $\log2=\int_1^2dx/x\ge1/3+1/4=7/12>\beta/4$ 精确检验。这里的 $\delta_*$ 是本估计给出的充分阈值。

**证明。** 对单个解令 $M_\nu=\max(0,\operatorname{ess\,sup}_{t,x,y}u)$。由原反应律、进度范围和点火指示函数的上界，
$$
 0\le -p_x=\langle R\rangle_y\le L_\nu=C_R e^{\beta M_\nu},
 \qquad C_R=k e^{\theta q}.
$$
对 $d\le r\le h$，单调性给出
$$
 2p(x)-p(x-d)-p(x+d)\le p(x)-p(x+d)
 \le \min(\delta,L_\nu r).
$$
因此 $\sqrt{\omega_W(r)}\le\sqrt{w(r)}+\sqrt{\min(\delta,L_\nu r)/2}$。令 $z=L_\nu h/\delta$，把二进尺度按 $z2^{-j}\ge1$ 与 $z2^{-j}<1$ 拆开。前一段至多有 $\log^+z/\log 2$ 项，后一段按比例 $2^{-1/2}$ 求和，得到
$$
 \sum_{j\ge1}\sqrt{\min(\delta,L_\nu h2^{-j})/2}
 \le \sqrt{\delta/2}\left(
        \frac{\log^+z}{\log2}+\frac1{1-2^{-1/2}}\right). \tag{6}
$$
这里 $\log^+z=\max(0,\log z)$。由前稿矩形估计，$\Sigma\le D_*^2/4$，且两侧长度 $h$ 的平均绝对值都至多为
$$
 B_h=\|m(0)\|_\infty+T(1+D_*^2/4)/(2h).
$$
对速度上界取 (3) 的左区间，利用 $|u-m|\le D_*$ 及 $\log^+z\le\log^+(C_Rh/\delta)+\beta M_\nu$，有
$$
 M_\nu\le C_h+\gamma M_\nu,\qquad
 \gamma=\beta\sqrt{\delta/2}/\log2,\qquad
 C_h=B_h+D_*+K_0h/2+S_h+
 \sqrt{\delta/2}\left(\frac{\log^+(C_Rh/\delta)}{\log2}
                 +\frac1{1-2^{-1/2}}\right).
$$
假设保证 $\gamma<1$，故 $M_\nu\le C_h/(1-\gamma)$。再取 (3) 的右区间，有 $-u\le C_h+\gamma M_\nu$，得到同一常数的下侧控制。证明只用过单个解的幅值来确定转折尺度，最后的常数由共同数据确定。反过来，若沿一列解有 $\|u^\nu\|_\infty\to\infty$，而横向振幅和方差尺度级数仍有共同控制，则每个足够小的固定 $h>0$ 都满足
$$
 \liminf_\nu\ \operatorname*{ess\,sup}_{t,x}
       \int_x^{x+h}\langle R^\nu(t,z,\cdot)\rangle_y\,dz \ \ge\ \delta_* .
$$
否则可选出无穷子列和 $\delta<\delta_*$ 使 (5) 成立，与刚得到的同一幅值界矛盾。取更小的 $h$ 时，方差级数仍由原长度的级数支配。

**用进度的积分误差检验 (5)。** 若有一族参考平均进度 $\bar p$，满足 $|\bar p(t,x+s)-\bar p(t,x)|\le L_{\rm ref}|s|$，并知道 $E=\operatorname{ess\,sup}_t\|p(t)-\bar p(t)\|_{L^1_x}$，可直接核对
$$
 p(t,x)-p(t,x+h)\le L_{\rm ref}(h+s)+E/s \quad(s>0).
$$
由单调性，用 $p$ 在 $[x-s,x]$ 上的平均作左端点的上界，在 $[x+h,x+h+s]$ 上的平均作右端点的下界。换成参考值时两误差区间互不相交，误差和至多为 $E/s$；两个参考区间相差平移 $h+s$。因此若 $L_{\rm ref}>0$，只需 $L_{\rm ref}h+2\sqrt{L_{\rm ref}E}\le\delta$ 即足够，$E=0$ 按极限理解。实际只须上述两个短区间上误差积分之和满足同一个 $E$。该检验只需进度本身的积分误差，容许原解的反应率在层内很大。

**截面均速的紧性。** 由上述幅值界，$L_\nu$ 现在有共同上界。故 (3) 的级数在 $h$ 缩小时有统一趋零的尾和：对方差用 $w$ 的单调性及可和性，对进度用 $C\sqrt h$。于是 $m(t,x+h)-m(t,x)\le E(h)$，其中 $E(h)\to0$。在任一有界区间 $I$ 积分，利用两端长度 $h$ 的边界积分，
$$
 \int_I |m(t,x+h)-m(t,x)|\,dx
 \le 2|I|E(h)+2h\|m\|_\infty .
$$
沿 $x$ 光滑化后，均值方程 $m_t=-\partial_x(m^2/2+W)+\nu m_{xx}$ 使光滑化场在固定尺度有一致的时空一阶导数界（取 $0<\nu\le1$）。先固定尺度提取子列，再移除光滑化，即得 $m$ 局部强 $L^1_{t,x}$ 预紧。二维速度和反应进度的强紧性仍需各自的估计。

## 4. 在现有解和相交参照层上检验

**现有的原解。** 在已构造的 $[0,T_0]$ 上，$u=Z^\nu(t,x)+b^\nu(t,x,y)+e^\nu$，$b^\nu$ 有一致高阶 Sobolev 界；可取 $\sigma=3/4$ 使 $e^\nu$ 在 $H_x^\sigma H_y^1$ 的范数不超过 $Ce^{-c/\nu}$。一维 Sobolev 嵌入逐因子给出 $\|e^\nu(x+r,\cdot)-e^\nu(x,\cdot)\|_\infty\le C r^{1/8}$（$0<r\le1$）。方差对任意仅依赖 $(t,x)$ 的加项不变，所以剖面 $Z^\nu$ 的陡斜率完全消去。若 $|f|,|g|\le B$，则 $|\operatorname{Var} f-\operatorname{Var}g|\le4B\langle|f-g|\rangle$。应用于 $b^\nu+e^\nu$ 得 $w(r)\le Cr^{1/8}$。原解在此时段已有统一幅值界，故 $\langle R\rangle_y\le L_*$，取固定 $h\le\min(1,1/(8L_*))$ 即满足 (5)。因此 (4) 在这个实际时段给出一致的 $K_0 h'+C(h')^{1/16}$ 向上增量界，对任意 $0<h'\le h$ 有效。这项核对使用了已有短时界。[短时分解、余项的各向异性界及适用时段](定理C续证-共同短时间的二维耦合黏性解.md)

**相交层的方差。** 设场可写为任意平面部分加 $f+\sum_i C_i(x-X_i(t,y))$，其中 $f$ 一致有界，$C_i$ 为有界非增层、总跳幅 $d_i$，并有 $\langle |f(x+r)-f(x)|\rangle\le A r^\alpha$。若每个非平面层的位置在横向满足
$$
 \sup_{t,s} L^{-1}|\{y:s\le X_i(t,y)\le s+r\}|\le A_i r^\alpha ,
$$
则其 $L^1_y$ 平移差至多为 $d_i A_i r^\alpha$。证明是用单调剖面的变化测度 $-dC_i$ 表示其增量，再用 Tonelli 定理对 $y$ 积分。代入上段的方差不等式可取 $w(r)=Cr^\alpha$。估计与层宽和两层间距无关；例如有限段斜率远离零的横向图给出 $\alpha=1$，有限个非退化二次转折加上远离转折处的斜率下界给出 $\alpha=1/2$，只需相关常数一致。后一断言在单调半支上由 $|X'|\ge c|y-y_0|$ 积分得到区间原像长度 $O(\sqrt r)$。纯平面层可直接并入平面部分。

**仍待证明。** 对实际交汇时段，尚须从指定初数据独立控制横向振幅、方差的尺度级数及 (5)，并证明原黏性解的共同延续与横向速度的控制。相交参照层的计算处理了方差中的薄层贡献，实际余项和放热集中仍须检验。Lean 核验平移比较中的平方代数、进度二阶差的单侧界、逐尺度求和到点值的极限引理，以及 $1/8$ 选择所需的代数不等式。抛物比较、原方程上的集中判据及紧性推论采用纸面证明。[Lean 源码](TriplePoint.lean) · [编译与公理记录](TriplePoint-audit.txt)
