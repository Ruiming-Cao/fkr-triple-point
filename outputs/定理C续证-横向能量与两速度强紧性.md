# 三次能量抵消与两速度的强紧性

本稿处理第 6B 轮的横向动能。在一族已经存在、纵向速度一致有界、取刚壁反射的黏性弱解上，可以得到横向速度逐时的加权平方界，以及其横向导数的纵向原函数的时空平方界。再控制纵向速度沿 $x$ 的平移，就能使两个速度分量同时局部强 $L^2$ 收敛，排除熵通量中 $v^2$ 的集中。能量结论允许多次点火和熄火。方程、刚壁、热初迹和上游零态取自[目标定理 C](弱放热爆震三波点-最终目标定理C.md)。模型出处为 [Faria–Kasimov–Rosales](https://arxiv.org/abs/1407.8466)。

## 1. 命题

在 $\Omega=\mathbb R_x\times(0,20)_y$、$0<t<T$ 上，考虑 $0<\nu\le1$ 的原黏性解族，取指定数据 $d_*$。设 $|u^\nu|\le M$ 一致成立，并满足从初时刻起的二次黏性熵关系、刚壁零通量及上游归一化。引入
$$
 Q(t,x,y)=-\int_x^\infty v_y(t,z,y)\,dz,\qquad Q_x=v_y .
$$
对弱解，$Q$ 最初解释为 $-\partial_y\int_x^\infty v\,dz$ 的分布。刚壁取通常的反射实现：偶延拓 $u,\lambda,R$，奇延拓 $v$，两式在横向周期 $40$ 的双倍通道上按分布成立。对具有刚壁零法向迹的原弱形式，这由反射测试函数得到；也可直接将反射弱形式作为边界假设。各解取指定热初迹，具有正时间的局部黏性耗散。第 3 节在这个弱解类内证明 (1)，不预设 $Q$ 是函数。

**能量结论。** 存在仅依赖于 $M,T$、模型常数与固定初值的 $C$，使
$$
 \mathop{\rm ess\,sup}_{0<t<T}\int_\Omega e^x\big((u^\nu)^2+(v^\nu)^2\big)
 +\int_0^T\!\int_\Omega e^x\left[(Q^\nu)^2+
        \nu\big(|u_x^\nu|^2+|v_x^\nu|^2\big)\right]\le C. \tag{1}
$$

**紧性结论。** 在上述条件上，若对每个正时间内区紧盒 $K$，
$$
 \lim_{\delta\downarrow0}\sup_\nu\sup_{|h|\le\delta}
       \int_K|u^\nu(t,x+h,y)-u^\nu(t,x,y)|\,dt\,dx\,dy=0 ,
$$
则任给 $\nu_j\downarrow0$，可取共同子列使 $(u^{\nu_j},v^{\nu_j})\to(u,v)$ 局部强 $L^2$，特别有 $(v^{\nu_j})^2\to v^2$ 局部强 $L^1$。仅为取得 (1)，不需要这个平移条件。

## 2. 把纵向三次能量与横向动能相加

省略黏性上标，记 $F=(u^2+\lambda)/2$。由动量方程、$v_x=u_y$ 和上游归一化，
$$
 u_t=\partial_x(\nu u_x-F-Q),\qquad
 v_t=\partial_y(\nu u_x-F-Q)
     =\nu v_{xx}-u v_x-\lambda_y/2-Q_y . \tag{2}
$$
取 $L=M+1$，
$$
 h(u)=u^3/6+Lu^2/2,\qquad j(u)=u^4/8+Lu^3/3,\qquad H=h(u)+v^2/2 .
$$
有 $j'=u h'$，在实际值域 $[-M,M]$ 上 $h''=u+L\ge1$，且 $c_Mu^2\le h\le C_Mu^2$、$|j|\le C_Mu^2$。纵向方程乘 $h'$，横向方程乘 $v$ 后相加。横向输运给出 $u_xv^2/2$，而 $h''u_yv=(u+L)vv_x$ 沿 $x$ 分部积分给出相反项。另一处使用
$-v\lambda_y=-(v\lambda)_y+(Q\lambda)_x+QR$，其中 $\lambda_x=-R$。合并得到局部恒等式
$$
 H_t+\partial_x\!\left(j-\tfrac L2v^2-\tfrac12Q^2-\tfrac12Q\lambda\right)
    +\partial_y\!\left(h'v+vQ+v\lambda/2\right)
 =\nu H_{xx}-\nu\big((u+L)u_x^2+v_x^2\big)+(h'+Q)R/2. \tag{3}
$$
横向边界通量带因子 $v$，在两壁消失。式 (3) 中既没有斜率源项 $u_xv^2$，也没有 $\lambda_y$ 或点火面的运动导数。

## 3. 在原黏性弱解上吸收放热与平滑误差

取 $w=e^x$。先写出光滑计算的带权形式，再对弱解给出逼近证明。对 (3) 分部积分，得到
$$
\begin{aligned}
 \frac d{dt}\int wH+\nu\int w\big((u+L)u_x^2+v_x^2\big)
       +\tfrac12\int w'(Q^2+Lv^2)
 &=\int w'j+\nu\int w''H+\tfrac12\int wh'R\\
 &\quad+\tfrac12\int(wR-w'\lambda)Q . \tag{4}
\end{aligned}
$$
对任意 $w'>0$，最后一项逐点有
$$
 (wR-w'\lambda)Q/2
 \le w'Q^2/4+\frac{w^2R^2}{2w'}+w'\lambda^2/2 . \tag{5}
$$
本权满足 $w'=w''=w$。原点火律在 $u\le M$ 下给出 $0\le R\le K_M$，故 $R^2\le K_M R$。又 $\lambda(x)=\int_x^\infty R$，故 $\int w\lambda^2\le\int w\lambda=\int wR$。

加权总放热已由二次熵控制。取 $\delta=\min(1/2,1/(2q))$。在 $R>0,\lambda<\delta$ 处，点火条件强制 $u\ge1/(2\sqrt q)$。把 $\lambda$ 截断在 $\delta$ 后沿 $x$ 积分，得到 $\lambda(x)\le C_M\int_x^\infty u_+^2$。Tonelli 定理以及先前的二次熵估计给出
$$
 \int_\Omega wR\le C_M\int_\Omega wu^2,\qquad
 \mathop{\rm ess\,sup}_{t<T}\int_\Omega wu^2+
       \int_0^T\!\int_\Omega w(v^2+\nu u_x^2)\le C_{M,T,d_*}.
$$
热初迹满足 $\sup_{\nu\le1}\int wH(0)<\infty$：$u_0$ 有界且支于 $x\le0$，$v_0=\partial_y\psi_*$ 光滑紧支，对纵向热卷积用 Jensen 不等式和高斯指数矩即得。这些界容许反应开关多次切换。[加权反应界和二次熵证明，命题 1–2](定理C续证-正时间能量与上游紧性.md)

**弱解的横向平滑。** 先固定 $\nu>0$。在反射周期通道上取非负、偶、单位质量的横向平滑核 $J_\epsilon$，记 $U=J_\epsilon u,\ V=J_\epsilon v,\ \Lambda=J_\epsilon\lambda,\ S=J_\epsilon R$。下文 $L^2(w)$ 为空间带权平方空间，带时间积分时另行注明。令 $Pf(x)=\int_x^\infty f(z)\,dz$。由
$e^{x/2}Pf(x)=\int_0^\infty e^{-s/2}(e^{(\cdot)/2}f)(x+s)\,ds$
可知 $\|P\|_{L^2(w)\to L^2(w)}\le2$。因此 $Q_\epsilon=-P V_y$ 对每个固定 $\epsilon$ 属于 $L^2_t L^2(w)$，有 $Q_{\epsilon,x}=V_y$。这个初步界可依赖 $\epsilon$。

记通量误差 $C_\epsilon=J_\epsilon(u^2/2)-U^2/2$。两个平滑速度满足 (2) 的形式，将其中的 $F$ 换成 $(U^2+\Lambda)/2+C_\epsilon$。第一式直接由原动量得到。第二式先对 $x$ 求导，使用 $U_y=V_x$ 得到；由此恢复原函数时，可能的差只依赖 $(t,y)$。用任一紧支于时间的光滑时空横向测试函数 $\varphi(t,y)$ 测试这个差，所得关于 $x$ 的常数属于 $L^2(e^x dx)$，故必为零。这里用到 $V,\nu U_x,J_\epsilon F,Q_\epsilon$ 的加权时空平方可积性，$V_t$ 以时间分部积分解释。

在固定 $\epsilon,\nu$ 下，$U,V$ 及其 $x$ 导数都属于 $L^2_tL^2(w)$；对 $V_x$ 用 $V_x=U_y$。两个时间导数均在 $L^2_t H_x^{-1}(w)$（横向保留 $L^2$），例如 $V_t=\nu V_{xx}-\partial_y(J_\epsilon F+Q_\epsilon)$，固定尺度的附加横向导数有界于 $L^2_tL^2(w)$。这里 $H_x^{-1}(w)$ 表示相对带权平方内积的对偶空间。常规时间平滑与带权分部积分因此允许用 $h'(U)$ 和 $V$ 测试，$|U|\le M$ 使 $h''$ 在其值域有界。可将 $h$ 在值域外延为二阶导数有界的函数。用紧支截断逼近全直线权时，各误差由固定尺度的带权可积性消失。为识别初迹，同样的能量空间论证给出 $U,U_y,V$ 在时间上有连续 $L^2(w)$ 代表，$U,U_y$ 取给定的平滑初迹；$V=-P U_y$ 由 $V_x=U_y$ 和带权平方可积性确定，因此也取给定的平滑初迹。横向卷积保持 $v$ 的奇反射和刚壁条件。

积分式 (4) 此时对 $U,V,\Lambda,S,Q_\epsilon$ 成立，右侧另加
$$
 -\int w h'(U)C_{\epsilon,x}
 -\int w V C_{\epsilon,y}
 =-\int w h'(U)C_{\epsilon,x}
   -\int w Q_\epsilon(C_\epsilon+C_{\epsilon,x}).
$$
第二步先沿 $y$ 积分，再用 $V_y=Q_{\epsilon,x}$ 沿 $x$ 积分。对固定 $\nu$，$C_\epsilon,C_{\epsilon,x}\to0$ 于 $L^2_tL^2(w)$。导数项的理由是
$C_{\epsilon,x}=J_\epsilon(u u_x)-U U_x$；$u_x$ 在固定 $\nu$ 时平方可积，$U_x\to u_x$ 强收敛，$U\to u$ 几乎处处且一致有界。这个极限先于 $\nu\downarrow0$，无需两参数共同的收敛速率。第一项的时间积分由 $\|h'(U)\|_{L^2_tL^2(w)}\le C$ 得 $o_\nu(1)$，这里表示固定 $\nu$ 令 $\epsilon\to0$。第二项的时间积分绝对值至多为 $\tfrac18\int_0^T\int wQ_\epsilon^2+o_\nu(1)$。

对平滑后的反应仍有 $\Lambda_x=-S,\ 0\le S\le K_M,\ 0\le\Lambda\le1$；在双倍通道上带权总放热与平滑前相同。由 (5) 可再吸收 $\tfrac14\int wQ_\epsilon^2$。其余右端由上面的二次熵时空界控制，包括 $\nu\int wH(U,V)$。因此左端保留至少 $\tfrac18\int wQ_\epsilon^2$，且解的逐时能量与两项黏性耗散的界在 $\epsilon\to0$ 后均与 $\nu$ 无关。弱下半连续性及分布识别 $Q_\epsilon\to-\partial_y Pv$ 给出 (1)。双倍通道的能量是原通道的两倍。这个论证同时给出 (2) 在原弱解处的分布版本，式 (3) 的非负耗散在取极限时只需使用下半连续性。

## 4. 横向动能的强收敛

给定正时间内区紧盒，在稍大区域将 $u_j$ 沿 $x$ 以尺度 $\epsilon$ 光滑化。平移条件使逼近误差在局部 $L^1$ 中一致趋零，由 $|u_j|\le M$ 同样得到 $L^2$ 逼近。固定 $\epsilon$，由 $u_{j,y}=v_{j,x}$ 把 $x$ 导数移到核上，可控制平滑场的 $y$ 导数。由 (2) 第一式同样处理时间导数，$F_j,Q_j,\nu_j u_{j,x}$ 都局部有界于 $L^2$。固定尺度的平滑场在局部时空 $H^1$ 中有界，Rellich 紧性和上述逼近给出 $u_j\to u$ 局部强 $L^2$。由 (1) 提取 $v_j,Q_j$ 的局部弱 $L^2$ 极限 $v,Q$。

在稍大空间矩形 $D_0$ 上选取势函数 $\Phi_{j,x}=u_j,\ \Phi_{j,y}=v_j$，按每个时刻的空间均值为零归一化。空间约束确保这样的势存在。由 Poincaré 不等式和 (1)，它们有局部 $L^\infty_tH^1(D_0)$ 界。式 (2) 的两个分量共同给出 $\Phi_{j,t}=G_j-\langle G_j\rangle_{D_0}$，其中 $G_j=\nu_j u_{j,x}-F_j-Q_j$。特别地 $\nu_j u_{j,x}\to0$ 局部强 $L^2$，而整个时间导数局部有界于 $L^2$。势因此在时空 $H^1$ 中有界，可取子列使 $\Phi_j\to\Phi$ 局部强 $L^2$。

两个空间约束又给出
$$
 v_j^2-u_jQ_j=\partial_y(\Phi_jv_j)-\partial_x(\Phi_jQ_j). \tag{6}
$$
右侧乘积和左侧 $u_jQ_j$ 都有一个强 $L^2$ 因子、一个弱 $L^2$ 因子，可以传递分布极限。极限仍有 $\Phi_y=v,\ \Phi_x=u,\ v_y=Q_x$，因而也满足 (6)；可先沿空间光滑化再取极限，每个乘积局部强 $L^1$ 逼近。这就识别了 $v_j^2$ 的分布极限为 $v^2$。用任意光滑非负紧支权 $\chi$ 展开 $\int\chi|v_j-v|^2$，即得局部强 $L^2$。在递增紧盒上取对角子列即可。此前用全时空 BV 得到的横向速度强 $L^1$ 仍留有平方集中问题，(6) 给出了传递该平方项的途径。[此前的紧性结论，第 4 节](定理C续证-正时间能量与上游紧性.md)

## 5. 为什么保留纵向平移条件

一个可检验的充分条件是，对每个稍大的紧盒，其上 $\int (u_x^\nu)_+$ 一致有界。在每条水平线的区间 $[p,s]$ 上，
$$
 \int_p^s|u_x|=2\int_p^s(u_x)_++u(p)-u(s).
$$
端点差由 $2M$ 控制。对 $t,y$ 积分，于是纵向局部总变差有界，平移误差至多为 $C_K|h|$。这里允许上升斜率的点值发散。

可用第 5 轮的中心扇检查这个区别。扇在 $\eta>0$、$a_-<\xi/\eta<a_+<0$ 内有 $u=-(\xi/\eta)^2$。任一扇内射线上 $u_\xi=-2(\xi/\eta)/\eta$ 在顶点附近趋向正无穷，而每条水平线跨扇的上升总量恰为
$$
 \int_{a_-\eta}^{a_+\eta}\frac{-2\xi}{\eta^2}\,d\xi=a_-^2-a_+^2 . \tag{7}
$$
其余三道跳跃沿 $\xi$ 均为下降。用非负单位质量核作纵向平滑后，正斜率由正变差测度的同核卷积控制。因此这族已知构型的平滑剖面在每个有界顶点邻域满足统一的纵向平移估计。它检验了判据与目标波系的相容性。[三激波与扇的具体排列和迹](定理C证明进展.md)

**第 6B 轮仍缺的证据。** 纯平面参考解满足速度界且 $v=Q=0$。指定非零二维扰动已有共同的交汇前短时间解。还须把原二维解延续到涵盖交汇的时段，建立该时段的 $|u|\le M$ 和纵向平移控制。式 (1) 提供横向动能界，目标解类要求的横向点值有界性、反应极限识别和交汇本身仍须另证。若极限另满足前稿的点火阈值分离条件，可继续调用其中的命题 7 传递进度与反应率。[平面有限时间延续](定理C续证-平面参考解的有限时间延续.md) · [指定二维数据的共同短时解](定理C续证-共同短时间的二维耦合黏性解.md) · [反应极限识别条件](定理C续证-正时间能量与上游紧性.md)

**形式化范围。** Lean 核验式 (3) 展开链式法则后的局部代数、式 (5) 的吸收不等式、式 (6) 的乘积微分、逐行变差恒等式及式 (7) 的扇内积分。带权积分、弱极限识别和完整 PDE 命题为纸面证明。[Lean 源码](TriplePoint.lean) · [独立导入审计](TriplePoint-audit.txt)
