# 定理 C 续证 · 单分量紧性与黏性初迹

定理 C 的量词、初值族和正则化沿用原稿。第 1 节证明已选数据的黏性初值在点火界面处良定，三个分量都收敛。第 2–3 节在已有无黏解的内点，用纵向分量的尺度 BV 估计和入射条带上的横向平均迹恢复横向速度的强紧性。第 4 节给出正时间黏性解列的对应估计。文中 $\tau$ 是物理时间，$s$ 是放大后的物理时间。[目标定理 C](弱放热爆震三波点-最终目标定理C.md) · [前稿的出射唯一性定理](定理C续证-熵与切向选择.md)

## 1. 所选数据的热核初值确实逼近原数据

**命题 1。** 取前稿中满足 $\|\psi_x\|_\infty<1/8$ 的独立扰动，令 $H_\nu(x)=(4\pi\nu)^{-1/2}e^{-x^2/(4\nu)}$，$u_0^\nu=H_\nu*_xu_0$。对所有足够小的 $\nu>0$，以原稿的上游零态和空间约束确定的 $v_0^\nu,\lambda_0^\nu$ 唯一（反应变量取 $[0,1]$ 中逐条 $x$ 线局部绝对连续的解）。存在与 $\nu$ 无关的 $C$ 使

$$
\sup_y\left(\|u_0^\nu-u_0\|_{L^1_x}+\|v_0^\nu-v_0\|_{L^1_x}\right)
+\|\lambda_0^\nu-\lambda_0\|_{L^\infty_{x,y}}\le C\sqrt\nu .
$$

**点火界面的存在与唯一性。** 写 $u_0=g(x,y)\mathbf1_{x<0}$。有 $a=7/8\le g\le b=17/8$，$g(0^-,y)=2$，且 $\sup_{x<0,y}|g_x|<\infty$。最后一点由平面剖面关系 $U=1+\sqrt{1-\lambda}$、$\lambda_x=-k(1-\lambda)e^{\theta(\sqrt q U+q\lambda)}$ 得出，扰动光滑紧支。记 $\ell=1/\sqrt q$，有 $0<\ell<a$。取足够大的常数 $A$，使对于方差为 2 的高斯变量 $Z$，有 $a\Pr(Z>-A)>\ell$ 和 $b\Pr(Z>A)<\ell$。于是 $x\le-A\sqrt\nu$ 时 $u_0^\nu>\ell$，$x\ge A\sqrt\nu$ 时 $u_0^\nu<\ell$。在中间带内，由原数据的跳跃可得

$$
\partial_x u_0^\nu=H_\nu*_x(\mathbf1_{x<0}g_x)-2H_\nu(x)
\le\|g_x\|_\infty-\frac{2e^{-A^2/4}}{\sqrt{4\pi\nu}}<0 .
$$

故每条横向位置 $y$ 上恰有一个 $x_\nu(y)$ 满足 $u_0^\nu=\ell$，并且 $\sup_y|x_\nu(y)|\le A\sqrt\nu$。右边取 $\lambda_0^\nu=0$。这是上游归一化强制的：在充分远的上游，$u_0^\nu$ 与 $\lambda_0^\nu$ 都趋零，反应恒关，故 $\lambda_0^\nu$ 恒为零。向左延拓时，任何 $x>x_\nu(y)$ 都有 $\sqrt q\,u_0^\nu<1$，在该点的零态附近反应恒关，零解延拓到 $x_\nu$。其左侧 $\sqrt q\,u_0^\nu>1$，反应恒开。阈值点的单点取值不影响绝对连续解。

**收敛率。** 定义 $A_0(h)=\int_0^h e^{-\theta qz}(1-z)^{-1}dz$，它把 $[0,1)$ 双射到 $[0,\infty)$，且 $A_0'(h)\ge e^{-\theta q}$。分离变量给出

$$
A_0(\lambda_0^\nu(x,y))=
k\int_x^\infty \mathbf1_{z<x_\nu(y)}e^{\theta\sqrt q\,u_0^\nu(z,y)}dz .
$$

无黏初值满足同一公式，积分中把 $x_\nu(y)$ 换成 $0$ 且把 $u_0^\nu$ 换成 $u_0$。$u_0(\cdot,y)$ 的总变差对 $y$ 一致有界：平面剖面在前导激波之后单调，跳跃有限，扰动紧支。BV 平移不等式和高斯的一阶绝对矩给出

$$
\|u_0^\nu-u_0\|_{L^1_x}
\le |D_xu_0|(\mathbb R)\int |z|H_\nu(z)dz
=2\sqrt{\nu/\pi}\,|D_xu_0|(\mathbb R).
$$

这个差的估计也适用于左端趋向非零常数的有界变差函数。由 $v_{0,x}=u_{0,y}$ 和上游归一化得到 $v_0^\nu=H_\nu*_xv_0$，同理有上述速率，且刚壁零迹保持。指数函数在有界速度区间上为 Lipschitz 函数，两个指示函数只在长度至多 $A\sqrt\nu$ 的区间不同。于是两个反应原函数的积分之差一致为 $O(\sqrt\nu)$，再用 $A_0^{-1}$ 的 Lipschitz 常数 $e^{\theta q}$ 即得结论。同理初始反应源在每个有界区间上也强 $L^1$ 收敛，速率为 $O(\sqrt\nu)$。本命题适用于所选扰动及具有同样点火裕量的子类，其时间为 $\tau=0$。[原模型和点火开关](https://arxiv.org/pdf/1407.8466#page=13)

## 2. 用一个条带平均值恢复横向速度

设 $P$ 是一个已有局部有界无黏熵解的时空内点，$\mathbf c=(c_x,c_y)$ 为固定速度，$T_r(X,Y,s)=(z_*+r((X,Y)+s\mathbf c),\tau_*+rs)$。记 $u_r=u\circ T_r$、$v_r=v\circ T_r$、$S=-\lambda_x/2$，$F(w)=w^2/2-c_xw$。分布方程为

$$
D_Xv_r=D_Yu_r,\qquad
D_Yv_r=rS_r-D_su_r-D_XF(u_r)+c_yD_Yu_r. \tag{1}
$$

**命题 2。** 假设 $u$ 在 $P$ 邻域为时空 BV 且 $\sup_{0<r<r_0}r^{-2}|Du|(B_r(P))<\infty$。对于任意一列 $r_n\downarrow0$，$u_n=u_{r_n}$ 可取子列在 $L^1_{\rm loc}$ 强收敛。同时，$v_n=v_{r_n}$ 在两个**空间方向**的导数都是局部一致有界的测度。记 $Q=J\times K\times L$ 为有界的 $X,Y,s$ 长方体，选另一有界纵向区间 $I$，$\chi\in C_c^\infty(I)$ 非负且积分为一。取稍大的横向区间 $K'$，设

$$
g_n(Y,s)=\int_I\chi(a)v_n(a,Y,s)\,da,\qquad
Q' = J'\times K'\times L ,
$$

其中 $J'$ 包含 $I,J$ 及二者之间的区间。对 $0<\varepsilon\le\varepsilon_0$，有

$$
\|v_n-v_m\|_{L^1(Q)}
\le C_Q\left(\varepsilon+\|g_n-g_m\|_{L^1(K'\times L)}
+\varepsilon^{-1}\|u_n-u_m\|_{L^1(Q')}\right). \tag{2}
$$

常数还可依赖固定条带、截断函数、局部上界和标量 BV 界，与 $n,m,\varepsilon$ 无关。只考虑各盒均在定义域内的充分大下标即可。

**证明。** 尺度变换在三维时空给出 $|Du_r|(B_R)\le C_{\mathbf c}r^{-2}|Du|(B_{C_{\mathbf c}Rr}(P))$。BV 紧性和对角线法给出 $u_n$ 的局部强紧性。式 (1) 的第一式控制 $D_Xv_r$。第二式及 $|D_XF(u_r)|\le\operatorname{Lip}(F)|D_Xu_r|$ 控制 $D_Yv_r$，其中 Lipschitz 常数取在原解的局部值域上。反应律和局部有界性控制 $S_r$。[BV 紧性定理，定理 2.6](https://web.stanford.edu/class/math285/ts-gmt.pdf)

只沿 $Y$ 用尺度 $\varepsilon$ 的光滑紧支核 $\rho_\varepsilon$ 卷积，以下记作上标 $\varepsilon$。取 $\varepsilon_0\le1$ 足够小，使卷积在 $K$ 上只用到 $K'$。由横向变差界，
$\|v_j-v_j^\varepsilon\|_{L^1(Q)}\le C_Q\varepsilon$。几乎处处固定 $(Y,s)$，有 $\partial_Xv_j^\varepsilon=\partial_Yu_j^\varepsilon$，左端是沿 $X$ 的绝对连续导数。因此

$$
v_j^\varepsilon(X,Y,s)
=g_j^\varepsilon(Y,s)+
\int_I\chi(a)\int_a^X \partial_Yu_j^\varepsilon(b,Y,s)\,db\,da . \tag{3}
$$

对 $n,m$ 两式相减。第一项的 $L^1(Q)$ 至多为 $|J|\,\|g_n-g_m\|_{L^1(K'\times L)}$。第二项先用 Fubini 再用 $\|\rho'_\varepsilon\|_1=\varepsilon^{-1}\|\rho'\|_1$，至多为 $|J|\varepsilon^{-1}\|\rho'\|_1\|u_n-u_m\|_{L^1(Q')}$。加入两个卷积误差即证 (2)。因此在 $u_n,g_n$ 都强收敛的子列上，先固定 $\varepsilon$ 再令 $\varepsilon\downarrow0$，$v_n$ 在同一子列强收敛。整个证明没有使用 $D_s v_r$ 的估计。

## 3. 各个切向极限的稳态性和入射状态

**命题 3。** 在命题 2 的标量 BV 条件之外，假设以下两条。

1. 对任意紧支光滑测试函数 $\varphi$，$\langle D_su_r,\varphi\rangle\to0$。写回原解即
   $r^{-2}\int\varphi(T_r^{-1}q)\,dD_{(\mathbf c,1)}u(q)\to0$，其中 $D_{(\mathbf c,1)}=\partial_\tau+\mathbf c\cdot\nabla_z$。这里只要求有符号导数的分布收敛。
2. 对任意趋零尺度列，在标量强收敛子列上可进一步抽取，使每个耗尽盒所需的固定条带平均 $g_n$ 在 $K'\times L$ 上强 $L^1$ 收敛到与 $s$ 无关的函数。各盒使用可数个条带，作对角线抽取。若有一个常态入射扇区并已证明该区的强 $v$ 迹，则可在每个盒的足够大正 $X$ 处取条带，极限就是入射横向速度常数。

则 $(u_r,v_r)$ 局部强预紧，且每个切向极限 $(U,V)$ 都稳态、局部 BV。任一趋零的正尺度序列都可抽取递减子列，因此也覆盖 C 的尺度量词。不同子列可以有不同的极限。若已给出某一收敛子列，可在其上继续抽取以使用条件 2，原来的极限保持相同。

**证明。** 命题 2 和对角线法给出整对的强收敛。第一条及分布取极限给出 $D_s U=0$。固定 $\varepsilon$，式 (3) 通过强极限直接传递（对 $Y$ 的卷积导数是固定有界的积分算子）。右边由稳态的 $U$ 和条带极限组成，故 $V^\varepsilon$ 稳态。令 $\varepsilon\downarrow0$ 得 $D_s V=0$。空间两个方向的测度界由弱下半连续性传给 $V$，再结合 $D_s V=0$，即得局部时空 BV。第 1 条是对标量稳态性的假设，在强预紧的情形它等价于所有标量聚点都稳态，尚须从演化估计或几何性质验证。

**应用于 C。** 若进一步证明每个标量聚点在归一化坐标中保持在 $u<0$ 的紧子集，且在入射半平面已出现两道抵达原点的同族直线压缩波，三个标量状态有序 $l<b<c<0$，则只需在最外侧入射常态提供上述条带上的常数 $v$ 迹。沿 $X$ 积分 $D_XV=D_YU$，一条直线 $X=aY$ 上的标量跳跃给出 $[V]=-a[U]$。从外侧条带向内积分的各段都在入射半平面内（规范化时固定 $Y$，纵坐标剪切只给 $X$ 加常数）。因此其余两个入射横向速度也由方程确定。BV 强迹和横跨拟时间 $t=0$ 的守恒给出出射黎曼初迹，前稿的有限时间唯一性随即可用于每个聚点。[前稿命题 4](定理C续证-熵与切向选择.md)

**条带条件保留的原因。** 对局部齐次方程取 $u=u_*$，$v=b(s)$。两个守恒式与熵等式对任意有界可测 $b$ 都成立。在物理时间以 $P$ 为原点，取 $b(\tau)=\sin(1/\tau)$、$r_n=1/n$。在 $1<s<2$ 上，$b(r_ns)=\sin(n/s)$ 弱收敛到零，而其平方积分趋于 $1/2$（换元 $z=1/s$ 后积分分部或用 Riemann–Lebesgue 引理）。一致有界性排除任何强 $L^1$ 收敛子列。这说明局部方程和纵向分量的估计容许额外的时间振荡。该例只检验局部推理，不给出原通道初边值问题的反例。

## 4. 正时间的消失黏性极限也可使用条带估计

**命题 4。** 在一个正时间内区中给定已经存在的黏性解列，$\nu_n\downarrow0$。设三个分量在紧集上一致有界，$0\le\lambda_n\le1$，且 $u_n$ 在每个紧集上具有一致的时空 BV 界。固定纵向条带并如命题 2 定义 $g_n$，这里使用物理坐标 $(x,y,\tau)$。则在嵌套的内区长方体上有

$$
\|v_n-v_m\|_{L^1(Q)}\le C_Q\left(\varepsilon+\nu_n+\nu_m
+\|g_n-g_m\|_{L^1(K'\times L)}
+\varepsilon^{-1}\|u_n-u_m\|_{L^1(Q')}\right). \tag{4}
$$

条带与 $Q$ 之间稍加扩大的长方体须包含于该内区。若 $g_n$ 局部强预紧，可在同一子列得到 $(u_n,v_n)$ 的局部强收敛。此处的极限参数是物理方程中的 $\nu$，与命题 2–3 固定无黏解后所用的几何尺度 $r$ 不同。

**证明。** 记 $e_n=\nu_n\partial_xu_n$。由标量 BV 界，局部有 $\|e_n\|_1\le C\nu_n$。原方程给出

$$
D_xv_n=D_yu_n,\qquad D_yv_n=M_n+D_xe_n,\qquad
M_n=S_n-D_\tau u_n-D_x(u_n^2/2).
$$

$|M_n|$ 与 $|D_xv_n|$ 的质量在较大的紧集上一致有界。先沿 $x$ 以尺度 $\alpha$ 卷积，得 $w_n=\kappa_\alpha*_x v_n$。BV 平移估计给出 $\|w_n-v_n\|_1\le C\alpha$。对第二个等式作卷积，得到 $|D_yw_n|\le C(1+\nu_n/\alpha)$，这里的不等式表示在相应内区上的测度质量估计。沿 $y$ 以尺度 $\varepsilon$ 再平滑；对 $v_n-w_n$ 使用卷积的 $L^1$ 有界性，对 $w_n$ 使用刚得的变差界，合计为

$$
\|v_n-\rho_\varepsilon*_y v_n\|_1
\le C\{\alpha+\varepsilon+\varepsilon\nu_n/\alpha\}.
$$

取 $\alpha=\varepsilon$，即得 $C(\varepsilon+\nu_n)$。把这个误差代入同一个精确重建式 (3) 即得 (4)。在已取到 $u_n,g_n$ 强收敛的子列上，先固定平滑尺度，让 $n,m\to\infty$，再令 $\varepsilon\downarrow0$。

**方程能传递到哪一步。** $S_n=-\partial_x\lambda_n/2$ 因反应律和局部上界而在 $L^\infty_{\rm loc}$ 一致有界。取弱星子列 $\lambda_n\rightharpoonup^*\lambda$、$S_n\rightharpoonup^*S$，则 $S=-\partial_x\lambda/2$。速度两分量强收敛给出非线性通量收敛，且有 $u_nS_n\to uS$ 于分布。$\nu_n\partial_{xx}u_n=D_xe_n\to0$。黏性熵式中的散度误差 $D_x(u_n e_n)\to0$，耗散项 $-\nu_n|\partial_xu_n|^2\le0$。因此两条流动方程和机械熵不等式都传递到极限。此时在可能发生点火切换的区域，仍需识别 $S=R(u,\lambda)/2$ 并证明 $\lambda_n$ 的强收敛。

在一个共同点火的内区盒 $J\times K\times L$，反应分量的这一步也有简单判据。取 $b$ 为纵向区间右端，假设各 $\lambda_n$ 在右端有强 $L^1(K\times L)$ 收敛的迹，且该迹一致不超过 $1-\delta$（$\delta>0$）。沿 $x$ 积分得到

$$
A_0(\lambda_n(x,y,\tau))
=A_0(\lambda_n(b,y,\tau))+k\int_x^b e^{\theta\sqrt q\,u_n(z,y,\tau)}dz .
$$

$A_0$ 在右端迹的取值区间上 Lipschitz，$A_0^{-1}$ 全局 Lipschitz。Fubini 因此把 $u_n$ 和右端迹的强收敛传给盒内的 $\lambda_n$。共同点火意味着 $\sqrt q\,u_n+q\lambda_n\ge1$ 几乎处处，此性质传给极限且阈值点按原约定开火。光滑的已点火反应率在有界值域上 Lipschitz，故 $S_n\to R(u,\lambda)/2$ 局部强 $L^1$。共同点火、右端迹和 BV 界在这里都是对正时间解列的条件。

## 5. 证明的范围

命题 1 处理指定热核正则化在初始时刻的相容性、唯一点火界面及强逼近。命题 2–3 把交汇点处的两分量估计缩减为纵向分量的尺度 BV 界、其沿随动方向的分布极限，以及入射侧一个条带的横向平均迹。命题 4 在正时间的黏性极限中也消去了对横向速度强紧性的独立假设。完整定理 C 仍需对同一允许初值构造延续到交汇的消失黏性解，对每个这样的解找到反应层内部交汇，并从该解证明上述条件或同等有效的估计。高斯、BV、空间卷积和分布极限采用纸面证明。Lean 核验光滑纵向切片的加权积分恒等式、重建估计及其容许渐消误差版本蕴含柯西收敛、点火界面的实分析判据、反应原函数的逆稳定性判据。[Lean 源码](TriplePoint.lean) · [核验记录](TriplePoint-audit.txt)
