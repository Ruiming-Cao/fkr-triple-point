# 最终目标定理 C · 弱放热爆震内部交汇点的局部波系选择

**状态：待证猜想。** 本文件固定 13 轮计划第 12 轮的成功条件。结论针对 Faria–Kasimov–Rosales 二维渐近方程的一类精确初边值问题。第 5 轮构造的单个齐次局部解是辅助结果。

## 1. 待证命题

记 $W=(u,v,\lambda)$，$h(W)=(u,v)$。下文定义数据类 $\mathcal D$、消失黏性解集 $\mathcal V_T(d)$、交汇事件 $J(W;P,c)$ 和波系族 $\mathcal G(c)$。目标是证明

$$
\begin{aligned}
\exists\,d_*\in\mathcal D\ \exists\,T>0:\quad&
   \mathcal V_T(d_*)\ne\varnothing\\
&{}\land\ \forall W\in\mathcal V_T(d_*),\
   \exists P=(z_*,\tau_*),\ 0<\tau_*<T,\ \exists c\in\mathbb R^2:\\
&\qquad J(W;P,c)\ \land\\
&\qquad \forall (r_n)_{n\ge1},\quad
       (r_n>0,\ r_n\to0)\ \Longrightarrow\\
&\qquad\quad \exists\, n_1<n_2<\cdots,\ \exists\,G\in\mathcal G(c):
       \quad \mathcal B^{P,c}_{r_{n_j}}h(W)\longrightarrow
       G\quad\text{强收敛于 }L^1_{\rm loc}(\mathbb R^2\times\mathbb R).
\end{aligned}
$$

数据 $d_*$ 对所有解相同。交汇事件和速度可随解而变，在选取放大尺度之前确定。极限剖面可随子列变化，三道非零压缩激波与一束正开角膨胀扇的构型对所有极限相同。在局部 $L^1$ 度量下，上述尺度命题等价于放大族在 $r\to0$ 时序列相对紧，且其全部聚点都在 $\mathcal G(c)$ 中。取 $r_n=1/n$ 即得到至少一个极限。

## 2. 固定反应模型与独立初值

采用 $\Omega=\mathbb R_x\times(0,20)_y$，两侧刚壁 $v=0$，上游 $x\to+\infty$ 取 $(u,v,\lambda)\to(0,0,0)$，在有界时间内取有界流场。无黏方程及其选解用的正则化写成

$$
u_\tau+(u^2/2)_x+v_y=-\lambda_x/2+\nu u_{xx},\qquad
v_x=u_y,\qquad \lambda_x=-R(u,\lambda).
$$

取 $q=12/5,\ \theta=25/18$，设 $\Theta=\sqrt q\,u+q\lambda$，
$R=k(1-\lambda)\exp(\theta\Theta)\,\mathbf 1_{\{\Theta\ge1\}}$。取 $k>0$ 使平面自持 ZND 解的半反应长度为 1。具体地，令 $H(l)=1+\sqrt{1-l}$，则

$$
k=\int_0^{1/2}\frac{\exp[-\theta(\sqrt q\,H(l)+ql)]}{1-l}\,dl .
$$

文献图 5.8 给出上述 $q,\theta$ 和横向宽度，式 (4.1)–(4.3) 给出 ZND 剖面。本项目选定无限长通道、刚壁、上述归一化点火阈值和下述横向扰动族，作为可重复的数学问题。图 5.9 的像素无法指定完整初边值，因此这条命题的结论限定在这里定义的问题上。[原方程与点火约定](https://arxiv.org/pdf/1407.8466#page=13) · [平面 ZND 剖面](https://arxiv.org/pdf/1407.8466#page=16) · [图 5.8 参数及与图 5.9 的关系](https://arxiv.org/pdf/1407.8466#page=36)

令 $U_{\rm ZND}$ 为前导激波在 $x=0$ 的平面剖面。其前方 $u=\lambda=0$，后方 $u=H(\lambda)$，$\lambda(0^-)=0$ 且 $\lambda_x=-R(H(\lambda),\lambda)$。定义 $\mathcal D$ 为如下数据族。取

$$
\psi\in C_c^\infty((-\infty,0)\times(0,20)),\qquad
\partial_{xy}\psi\not\equiv0,\qquad
\|\partial_x\psi\|_\infty<1/2,\qquad
u_0=U_{\rm ZND}+\partial_x\psi .
$$

取 $v_0=\partial_y\psi$，从上游 $\lambda_0=0$ 沿 $x$ 解出 $\lambda_{0,x}=-R(u_0,\lambda_0)$。这样横向扰动满足 $v_{0,x}=u_{0,y}$，初始数据只含平面前导激波及其后方的光滑扰动。证明应在第 6 轮指定 $\psi_*$，或给出从这一独立数据族严格取得见证的存在性论证。

$\mathcal V_T(d)$ 取在 $0<\tau<T$ 上满足原数据、$0\le\lambda\le1$、分布方程和二次熵耗散不等式的局部有界无黏弱解，且能由同一正则化的有界黏性解沿 $\nu_j\downarrow0$ 在三个分量上强 $L^1_{\rm loc}$ 收敛得到。黏性初值的 $u$ 固定为一维热核 $H_{\nu_j}^{\rm heat}*_x u_0$，其中热核方差为 $2\nu_j$；$v,\lambda$ 由上游归一化及空间约束确定。黏性项按分布解释，要求 $u_x$ 在 $\tau>0$ 时局部平方可积且黏性解满足对应的能量耗散关系。无黏解的二次熵条件明确为

$$
\partial_\tau (u^2/2)+
\partial_x(u^3/3-v^2/2)+\partial_y(uv)
+\tfrac12 u\lambda_x\le0
$$

（对非负测试函数成立）。这里 $\lambda_x=-R$ 是局部有界函数，可以定义右侧源项乘积。

## 3. 交汇事件与切向构型

**交汇事件。** $J(W;P,c)$ 要求 $P$ 在通道及时间区间内部。其邻域内两张不同的压缩激波面在一段公共边 $\tau\mapsto(\gamma(\tau),\tau)$ 上相接，$\gamma(\tau_*)=z_*$，$\gamma'(\tau_*)=c$。波面分片 $C^1$，其开面上的两侧迹有非零跳跃，并满足跳跃条件和压缩取向。为限定于反应层内部，要求存在 $P$ 的开邻域 $N$ 和 $\delta>0$，使 $\delta\le\lambda\le1-\delta$ 在 $N$ 内几乎处处成立，且 $R>0$ 在 $N$ 内几乎处处成立。入射、出射的族别和扇形结构由结论 $G\in\mathcal G(c)$ 判定。

**放大。** 对二维速度扰动分量采用

$$
(\mathcal B_r^{P,c}h)(\xi,\eta,s)=
h\!\left(z_*+r\big((\xi,\eta)+s c\big),\ \tau_*+rs\right).
$$

每个时空紧集在 $r$ 足够小时都落在原解的定义域内。这里先选定无黏解，再作时空放大。$\lambda$ 通过原反应方程及事件定位参与命题；切向分类的分量是 $u,v$。

**允许的构型。** $G\in\mathcal G(c)$ 表示 $G(\xi,\eta,s)=g(\xi,\eta)$ 几乎处处，且 $g$ 关于空间正比例放大为零次齐次。在交点随动系中它是以下齐次方程的局部有界、满足二次熵耗散的分布解：

$$
\partial_\xi(u^2/2-c_xu)+\partial_\eta(v-c_yu)=0,\qquad
\partial_\xi v-\partial_\eta u=0 .
$$

其角向结构由四个常状态和一束连续的中心膨胀扇组成。三条不同的激波半射线连接状态 $1$–$2$、$2$–$3$、$1$–$4$；它们满足 Rankine–Hugoniot 条件，均有非零压缩跳跃，前两支为同族入射支。另一族的膨胀扇连接 $3$–$4$，两条扇边不同、开角严格为正，扇内特征向外展开。激波和扇边按同一平面中的循环次序拼接，扇外各区常值，扇内采用相应的非恒定中心简单波。允许几何反射和一致的状态重编号。第 3 轮的 Hunter–Brio 精确匹配例提供该族的候选成员，原反应解的边缘状态由演化确定。[Hunter–Brio，第 4 节](https://doi.org/10.1017/S0022112099008010)

## 4. 证明或反驳的判据

- **证明 C** 需要给出同一组数据上的非空解类，对其中每个解找到一个事件，使上述尺度命题成立。若原问题的解唯一，可用唯一性简化对 $W$ 的全称量词。
- **反驳固定见证版本**，可以对选定的 $d_*,T$ 给出一个可容许解，并证明其所有合格交汇事件均不满足尺度结论。某个事件出现另一构型，只能排除那个事件。
- **反驳完整存在命题 C**，需排除所有允许的 $(d_*,T)$。若最终只证明“已有两道同族激波在超声速点相遇且极限稳态时，可以匹配一个膨胀扇”，所得是附条件局部定理。它保留独立价值，原解是否进入该构型仍待证明。

## 5. Lean 命题

上述量词已写为 Lean 命题定义 **TriplePointC.FinalConjecture**。固定模型和选解、实际交汇事件及允许波系均有具体定义。原文中初始迹、开面上的两侧迹等用语所采用的分析约定见核验报告最后一节。定理 C 的真值仍待证明或反驳。[顶层声明](TriplePointC.lean) · [模型与选解](TriplePointCModel.lean) · [交汇事件](TriplePointCGeometry.lean) · [允许波系](TriplePointCProfile.lean) · [核验报告](定理C-完整表述与Lean语义核验.md)
