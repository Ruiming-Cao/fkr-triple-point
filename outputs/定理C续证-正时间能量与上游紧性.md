# 定理 C 续证 · 正时间能量估计与上游边界

前稿在正时间的黏性极限中还需假设一个纵向条带上的横向速度平均值强紧。本稿用反应律、刚壁和上游零态消去这个条件，并从同一个估计推出无黏极限中的上游零态区域。全文沿用定理 C 的方程、允许初值及指定的纵向热核。所有正时间估计的前提是黏性解已在共同区间存在。[目标定理 C](弱放热爆震三波点-最终目标定理C.md) · [前稿的条带重建式](定理C续证-单分量紧性与黏性初迹.md) · [原模型，式 (3.26)–(3.31)](https://arxiv.org/pdf/1407.8466#page=13)

## 1. 对累计反应量的估计

令 $L=20$ 为通道宽度，$t=\tau$ 为物理时间。设 $0<\nu\le1$。考虑原模型在 $0<t<T$ 的有界黏性解，满足 $0\le\lambda\le1$、上游零态以及从指定初值起算的黏性耗散关系（允许测试函数在 $t=0$ 取非零值，初始项为指定热核初值的二次熵）。假设刚壁上的横向熵通量为零，例如有界 $u$ 与 $v$ 的刚壁强零迹即足够。除共同区间及这些初边值、耗散条件外，第 1–3 节对解列只要求以下一致上界

$$
u^\nu(x,y,t)\le M,\qquad M\ge0 .
$$

各解本身有界，但本估计的常数无需解列的一致 $v$ 上界或 $u$ 下界。以下略写黏性上标。记 $u_+=\max(u,0)$，$u_-=\max(-u,0)$，以及

$$
\delta=\min(1/2,1/(2q)),\qquad
K=k e^{\theta(\sqrt q M+q)},\qquad C_R=4qK/\delta .
$$

**命题 1。** 对几乎每一条固定 $(y,t)$ 的直线、其上的每个 $x$（取 $\lambda$ 的绝对连续代表），有

$$
\int_x^\infty R(z,y,t)\,dz=\lambda(x,y,t)
\le C_R\int_x^\infty u_+(z,y,t)^2\,dz. \tag{1}
$$

该式容许多次点火或熄火。证明只需考察反应进度尚小的区段。当 $\lambda<\delta$ 且 $R>0$ 时，点火条件强制 $\sqrt q\,u\ge1-q\lambda\ge1/2$。由 $R\le K$ 得 $\mathbf1_{\{\lambda<\delta\}}R\le4qK u_+^2$。函数 $\lambda$ 沿 $x$ 非增，且 $\lambda(+\infty)=0$。截断函数的绝对连续链式法则给出
$\min(\lambda(x),\delta)=\int_x^\infty \mathbf1_{\{\lambda<\delta\}}R\,dz$。在水平集 $\lambda=\delta$ 上导数几乎处处为零。结合 $\delta\lambda\le\min(\lambda,\delta)$ 即得 (1)。

因此，对任意非负非减绝对连续权 $w$，只要 $w(-\infty)=0$ 且 $w(z)=\int_{-\infty}^z w'(x)\,dx$，Tonelli 定理给出

$$
\int_{\mathbb R} w R\,dx=\int_{\mathbb R}w'(x)\lambda(x)\,dx
\le C_R\int_{\mathbb R}w u_+^2\,dx . \tag{2}
$$

非负积分容许取无穷。下节先使用有界权再取极限，以得到有限的能量估计。

## 2. 带权熵估计

对 $a>0$ 令 $w=e^{ax}$，$E_a(t)=\int_\Omega w u(t)^2/2$，设 $B_\nu(a)=2aM/3+\nu a^2+MC_R$。

**命题 2。** 对几乎所有 $0<t<T$ 有

$$
\begin{aligned}
E_a(t)&+\int_0^t\!\int_\Omega e^{ax}
\left(\nu |u_x|^2+\frac a2 v^2+\frac a3u_-^3\right)\,dx\,dy\,ds\\
&\le E_a(0)\,\exp(B_\nu(a)t).
\end{aligned} \tag{3}
$$

**证明。** 原黏性熵关系给出
$\partial_t(u^2/2)+\partial_x(u^3/3-v^2/2)+\partial_y(uv)
\le uR/2+\nu\partial_{xx}(u^2/2)-\nu|u_x|^2$。
取饱和权 $w_N=e^{ax}/(1+e^{a(x-N)})$。有 $0\le w_N'\le a w_N$、$w_N''\le a^2w_N$，且 $w_N\uparrow w$、$w_N'\uparrow aw$。由于 $u^3=u_+^3-u_-^3$ 和 $u_+^3\le M u^2$，空间通量中的 $-v^2/2$ 和负速度的三次项都能移到左边。反应项由 (2) 得 $\int w_N uR/2\le MC_R\int w_Nu^2/2$。记 $D_N(t)$ 为 (3) 左侧的累计耗散，其中 $\nu$ 项用 $w_N$ 作权，另两项用 $w_N'$ 代替 $a e^{ax}$。于是

$$
E_N(t)+D_N(t)\le E_N(0)+B_\nu(a)\int_0^t E_N(s)\,ds .
$$

检验无穷远边界时，先在 $w_N$ 上再乘紧支截断，在上游 $[H,2H]$ 内令其从一降到零。截断导数为 $O(H^{-1})$，二阶导数为 $O(H^{-2})$。对固定的 $N,\nu$，上游零态、各解本身有界和支配收敛使该处的附加通量积分趋零。下游因 $w_N$ 指数衰减也无余项。为避免先验假设 $E_N$ 有限，第一次积分可用 $\int R\,dx\le1$、$w_N$ 有界、$w_N',w_N''$ 可积以及各解自身的有界性，先得到 $E_N(t)$ 的有限上界。第二次积分才用 (2) 得到与 $N$ 无关的系数。对 $E_N+D_N$ 使用 Gronwall 不等式，再由单调收敛得到 (3)。

对定理 C 的指定初值，设 $B_0=\|u_0\|_\infty$。因 $u_0$ 支于 $x\le0$，热核 Jensen 不等式与方差 $2\nu$ 的高斯指数矩给出

$$
2E_a^\nu(0)\le e^{\nu a^2}\int_\Omega e^{ax}u_0^2
\le \frac{LB_0^2}{a}\,e^{\nu a^2}. \tag{4}
$$

固定 $a,T$，(3)–(4) 控制 $u$ 的局部 $L^\infty_tL^2_{x,y}$、$v$ 的局部时空 $L^2$ 和 $u_-$ 的局部时空 $L^3$。又因 $u_+\le M$，得到 $u$ 的局部时空 $L^3$ 界。黏性通量还满足 $\|\nu u_x\|_{L^2((0,T')\times K)}\le C_{K,T'}\sqrt\nu$，其中 $T'<T$，$K$ 是有界空间内区。这些结论均未使用 BV。

## 3. 上游零态区域与正时间初迹

**命题 3。** 对 $X>2Mt/3$，记 $d=X-2Mt/3$、$b=\nu(1+t)$。对上述 $t$ 和每个 $a>0$ 有

$$
\int_{x>X}u^\nu(t)^2\,dx\,dy
+a\int_0^t\!\int_{x>X}(v^\nu)^2\,dx\,dy\,ds
\le \frac{LB_0^2}{a}\exp\{MC_Rt-ad+ba^2\}. \tag{5}
$$

这是在 (3)–(4) 中对 $x>X$ 用 $e^{ax}\ge e^{aX}$ 的结果，先对正有理 $a$ 取共同的满测时间集，再由权积分的 Fatou 引理延伸到所有 $a>0$。取 $a=d/(2b)>0$，最后两项的指数正好为 $-d^2/(4b)$。于是无黏极限在开集 $x>2Mt/3$ 上的速度分量必为零。精确地说，在这个开集的每个时空紧集上，二者都强 $L^2$ 趋零。可以在每个紧集上用有限个矩形及稍大的终止时刻应用 (5)。由 (1) 还得到同一区域内的 $R^\nu$ 和 $\lambda^\nu$ 均局部强 $L^1$ 趋零。$\lambda$ 的结论用到它沿 $x$ 非增，因而任一有限纵向区间上的积分可由该区间的长度乘左端尾估计控制。此速度常数给出上游支集的上界，波面位置由解本身决定。

**命题 4。** 取 $\nu_j\downarrow0,\ t_j\downarrow0$，在 (3) 成立并有弱时间代表的时刻取值。则每个固定 $a>0$ 都有

$$
u^{\nu_j}(t_j)\longrightarrow u_0
\quad\text{强收敛于 }L^2(\Omega,e^{ax}dx\,dy). \tag{6}
$$

由 (3) 及 (4) 的第一个不等式，范数上极限至多为 $\|u_0\|_{L^2(e^{ax})}$。对任一紧支光滑空间测试函数 $\phi$，从 $0$ 到 $t$ 积分速度方程。$\int u^2\phi_x$、$\int R\phi$ 和 $\nu\int u\phi_{xx}$ 的时间积分都是 $O_\phi(t)$，其中源项用 $\int R\,dx\le1$。横向项用 (3) 为 $O_\phi(\sqrt t)$。结合已证的指定黏性初值收敛，得 $u^{\nu_j}(t_j)\to u_0$ 于空间分布。带权 $L^2$ 一致有界性和紧支测试函数的稠密性给出弱收敛。Hilbert 空间中弱收敛和上述范数上界即给出 (6)。

## 4. 正时间紧性的两个推论

**推论 5，纵向平移即可检验标量紧性。** 在命题 2 的共同存在与单侧上界假设上，另设对每个时空内区紧盒 $Q$ 有

$$
\lim_{h\to0}\sup_\nu\|u^\nu(x+h,y,t)-u^\nu(x,y,t)\|_{L^1(Q)}=0 . \tag{7}
$$

则 $u^\nu$ 局部强 $L^2$ 预紧，从而 $ (u^\nu)^2$ 也局部强 $L^1$ 预紧。特别地，局部一致的 $|D_xu^\nu|$ 界就蕴含 (7)。

证明只用空间平滑。首先沿 $x$ 以尺度 $\alpha$ 平滑 $u^\nu$，由 (7) 得到一致趋零的 $L^1$ 误差。由 $u_y=v_x$，平滑后的 $y$ 导数在稍小的盒内有 $C_Q/\alpha$ 的 $L^1$ 上界，其中 (3) 控制 $v^\nu$ 的 $L^1$。继而沿 $y$ 以尺度 $\beta$ 平滑，附加误差至多 $C_Q\beta/\alpha$。固定 $\alpha,\beta$ 后，平滑场的空间导数一致可积。由原方程，把通量导数移到平滑核上，可知其时间导数的 $L^1$ 范数至多为 $C_Q(1+\alpha^{-1}+\beta^{-1}+\nu\alpha^{-2})$。这里使用 $u^2,v,R,u$ 的局部 $L^1$ 界。固定平滑尺度的族因此在更小盒上 $L^1$ 预紧。依次选择小的 $\alpha$ 和 $\beta$ 得到原族的局部强 $L^1$ 预紧。由上一节的局部 $L^3$ 界插值得到强 $L^2$。这一推论确定了非线性纵向通量的极限。条件 (7) 本身仍待由指定数据的演化导出。

**推论 6，横向分量可从上游零态重建。** 在共同存在与 $u^\nu\le M$ 之外，若 $u^\nu$ 在所有正时间内区紧盒有一致的时空 BV 界，则 $(u^\nu,v^\nu)$ 局部强 $L^1$ 预紧。此推论不另假设任何条带平均值强紧。

证明如下。取一列 $\nu_n\to0$，在逐渐扩大的紧盒上取子列使 $u_n\to u$ 强 $L^1$，亦可用推论 5 升级到强 $L^2$。上界只控制 $u_+$，所以前稿式 (4) 中 $|D_x(u_n^2/2)|$ 的估计**不能**再仅凭 $\operatorname{Lip}(w^2/2)$ 在全值域上有界得出。为使用前稿的有界值域版本，以下先构造一个适用于当前假设的平移估计。

设 $Q=J\times K\times I_t$。记 $f_n=u_n^2/2$、$e_n=\nu_n\partial_xu_n$，由 (3) 有 $\|f_n\|_1\le C_Q$、$\|e_n\|_1\le C_Q\sqrt{\nu_n}$。分布上

$$
D_xv_n=D_yu_n,\qquad D_yv_n=S_n-D_tu_n-D_xf_n+D_xe_n,\qquad S_n=R_n/2 .
$$

先沿 $x$ 以尺度 $\alpha$ 卷积，得到 $w_n$。第一式给出 $\|w_n-v_n\|_1\le C_Q\alpha$。第二式给出 $|D_y w_n|(Q)\le C_Q(1+\alpha^{-1})$，其中只用 $f_n,e_n$ 的局部 $L^1$ 界和 $D_tu_n$ 的测度界。再沿 $y$ 以尺度 $\varepsilon$ 平滑，即得

$$
\|v_n-\rho_\varepsilon*_y v_n\|_{L^1(Q)}
\le C_Q(\alpha+\varepsilon+\varepsilon/\alpha). \tag{8}
$$

所有误差均只使用 $Q$ 附近的盒。取 $\alpha=\sqrt\varepsilon$。选择 $X_0>2MT/3$ 且大于 $J$ 的右端，在 $[X_0,X_0+1]$ 上取积分为一的光滑非负权 $\chi$。由 (5)，$g_n(y,t)=\int\chi(x)v_n(x,y,t)\,dx\to0$ 于 $L^2(K'\times I_t)$，其中 $K'$ 稍宽于 $K$。套用前稿由 $D_xv_n=D_yu_n$ 得出的精确重建式，得到

$$
\|v_n-v_m\|_{L^1(Q)}
\le C_Q(\sqrt\varepsilon+\varepsilon)
+|J|\,\|g_n-g_m\|_{L^1(K'\times I_t)}
+\frac{C_Q}{\varepsilon}\|u_n-u_m\|_{L^1(J'\times K'\times I_t)} ,
$$

其中固定 $J'$ 覆盖 $J$ 至上游条带。先取小 $\varepsilon$，再令 $n,m\to\infty$，即得强 $L^1$ 收敛。这个结果针对物理黏性列。交汇点的几何放大令 $r\to0$，其与实际前导波之间的距离在放大坐标中可以趋于无穷，故该尺度仍须另行验证前稿的迹条件。

要逐项传递纵向熵通量 $u^3/3-v^2/2$，还须控制 $v_n^2$ 和 $(u_n)_-^3$ 的集中。(3) 对这两项只给出局部 $L^1$ 有界性。一旦证明局部一致可积，推论 6 的强收敛即可用于逐项取极限。

## 5. 单个点火界面下的反应率极限

**命题 7。** 沿一列 $\nu_n\downarrow0$，设 $u_n\to u$ 局部强 $L^1$，并满足第 1 节的共同存在与单侧上界。固定 $T'<T$ 和 $B>2MT'/3$，记 $\ell=1/\sqrt q$。假设几乎每个 $(y,t)$，$0<t<T'$，存在可测界面 $b=b(y,t)<B$，满足

$$
 u(x,y,t)>\ell\quad\text{几乎处处于 }x<b,\qquad
 \mathop{\rm ess\,sup}_{b+d<x<B}u(x,y,t)<\ell
 \quad(0<d<B-b).
$$

则同一列 $\lambda_n,R_n$ 在 $0<t<T'$ 上局部强 $L^1$ 收敛。极限在 $x\ge b$ 取 $\lambda=R=0$（界面上的点值可忽略）。在 $x<b$ 上，$\lambda$ 由下式唯一确定，$R$ 取原模型的已点火反应率：

$$
A(h)=\int_0^h\frac{e^{-\theta q z}}{1-z}\,dz,\qquad
A(\lambda(x,y,t))=k\int_x^{b(y,t)}e^{\theta\sqrt q\,u(z,y,t)}\,dz. \tag{9}
$$

**证明。** (1)、(5) 给出 $\lambda_n(B,\cdot,\cdot)\to0$ 于 $L^1((0,L)\times(0,T'))$。从任一子列再取子列，使此迹几乎处处趋零、$u_n\to u$ 在时空中几乎处处。由 Fubini 固定一条两种收敛均成立的纵向直线。在 $[b+d,B]$ 上取 $\eta>0$ 使 $u\le\ell-2\eta$ 几乎处处。异常集 $\{u_n>\ell-\eta\}$ 在此区间的长度 $m_n\to0$。取 $0<h<\min(1,\eta/\sqrt q)$。当 $\lambda_n\le h$ 时，异常集外的点火判别式严格小于 $1$。从 $B$ 向左积分，若 $\lambda_n$ 首次达到 $h$，此时必有 $h\le\lambda_n(B)+Km_n$，与大 $n$ 时的右端趋零矛盾。因此该区间上 $\lambda_n\le\lambda_n(B)+Km_n\to0$，点火指示函数在此区间的积分至多为 $m_n$。

在 $x<b$，由 $u>\ell$ 和逐点收敛，几乎每个点最终都点火。对 $b$ 右侧取可数个 $d\downarrow0$，并将 $b$ 附近剩余区段的误差用其长度控制，即得指示函数在每个有界子区间强 $L^1$ 收敛到 $\mathbf1_{\{x<b\}}$。由 (3) 的上游结论及 (5)，$x>B$ 已有强收敛到零。对 $x\le B$，沿直线积分有

$$
A(\lambda_n(x))=A(\lambda_n(B))
+k\int_x^B e^{\theta\sqrt q\,u_n(z)}
 \mathbf1_{\{\sqrt q\,u_n(z)+q\lambda_n(z)\ge1\}}\,dz .
$$

对大 $n$，$\lambda_n(B)<1$。因 $R_n\le K(1-\lambda_n)$，其左侧任何有限区间内仍有 $\lambda_n<1$。指数因子一致有界且几乎处处收敛，积分项在每个有界区间上一致收敛到 (9) 的右端（$x\ge b$ 时积分取零）。$A'(h)\ge e^{-\theta q}$，故逆函数为 Lipschitz，得到 $\lambda_n$ 在直线的每个有界子区间 $x\le B$ 一致收敛。再利用已得的指示函数收敛以及 $0\le\lambda_n\le1$、$0\le R_n\le K$，先在直线上、再对 $(y,t)$ 用支配收敛，即得所述局部 $L^1$ 收敛。每个子列都能取到相同的极限，故结论对原列成立。

**推论 8，指定初值的反应强初迹。** 在命题 4 的共同存在与单侧上界下，沿任意 $\nu_j\downarrow0,\ t_j\downarrow0$，在速度估计、空间反应律及边界条件均成立的满测时刻取值，有

$$
 (\lambda^{\nu_j},R^{\nu_j})(t_j)\longrightarrow(\lambda_0,R(u_0,\lambda_0))
 \qquad\text{强收敛于 }L^1_{\rm loc}(\Omega). \tag{10}
$$

由 (6)，$u^{\nu_j}(t_j)\to u_0$ 局部强 $L^2$。取固定 $B>0$，(1) 与 (5) 给出 $\lambda^{\nu_j}(B,\cdot,t_j)\to0$ 于 $L^1_y$。指定扰动满足 $u_0\ge7/8>1/\sqrt q$ 于 $x<0$，而 $u_0=0$ 于 $x>0$。按命题 7 的逐线证明，以 $y$ 代替 $(y,t)$、取 $b=0$，便得到 (10)。这里仅用初值的严格阈值间隔，正时间剖面容许有多个点火区。

**推论 9，横向速度的负阶初迹。** 令 $H^{-1}_y=(H^1_0(0,L))^*$。在相同的联合极限和满测时刻上，对任意 $a>0$，

$$
\|v^{\nu_j}(t_j)-v_0\|_{L^2(\mathbb R,e^{ax}dx;\,H^{-1}_y)}
\le \frac2a\,\|u^{\nu_j}(t_j)-u_0\|_{L^2(\Omega,e^{ax}dx\,dy)}
\longrightarrow0. \tag{11}
$$

写 $P f(x,y)=\int_x^\infty f(z,y)\,dz$。有
$e^{ax/2}P f(x,y)=\int_0^\infty e^{-as/2}(e^{a(x+s)/2}f(x+s,y))\,ds$，
故平移等距性和 Minkowski 积分不等式给出 $\|Pf\|_{L^2(e^{ax})}\le (2/a)\|f\|_{L^2(e^{ax})}$。在每个允许的时间切片，$v_x=u_y$ 意味着 $v+\partial_y Pu$ 与 $x$ 无关。由 Cauchy–Schwarz，$\|Pu(x,\cdot)\|_{L^2_y}\le a^{-1/2}e^{-ax/2}\|u\|_{L^2(e^{ax})}$。结合各解自身的有界性及 $v$ 的上游零迹，令 $x\to+\infty$ 即得该常数分布为零。初值也满足同一归一化，因而两者作差并用 $\|\partial_y g\|_{H_y^{-1}}\le\|g\|_{L^2_y}$，即得 (11)。把横向速度初迹加强到空间 $L^1_{\rm loc}$ 还需要控制横向振荡。

完整定理 C 仍需为指定初值证明共同正时间存在及一致单侧上界，从演化推出平移或变差估计，处理一般点火切换区、熵通量集中和边界迹，并证明交汇形成及各切向极限的分类。

## 6. Lean 核验范围

本轮新增六条引理，分别验证小反应进度下的点火阈值估计、截断代数、由半直线积分比较推出非负权积分比较的 Tonelli 步骤、带权熵通量的逐点代数、含累计耗散的可微 Gronwall 不等式，以及高斯指数的最优取值。Lean 4.19.0 实际编译并在新进程导入模块，累计检查 28 条声明，依赖均为 propext、Classical.choice、Quot.sound。弱耗散不等式的截断极限、积分型 Gronwall 的应用、紧性、空间切片及初迹论证均在本文给出纸面证明。[Lean 源码](TriplePoint.lean) · [编译与公理审计记录](TriplePoint-audit.txt)
