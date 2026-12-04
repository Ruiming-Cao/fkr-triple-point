# Triple-wave encounters in the Faria-Kasimov-Rosales model

**Conjecture C is open.** Can the evolution of a weakly nonlinear reactive flow produce an interior shock encounter whose velocity field, viewed at successively smaller scales, has three compressive shocks and a rarefaction fan? This repository gives a precise statement in Lean, proves component results, and identifies the hypotheses still needed for a proof.

Faria, Kasimov, and Rosales derived the underlying model and reported triple-point-like structures behind the leading shock. They left the nature of those structures open. Conjecture C asks an existence question for a specified channel, class of initial data, and selection rule. It would establish a mechanism in that problem. Identifying the structure in a particular numerical image would require additional evidence. [FKR paper](https://arxiv.org/abs/1407.8466)

## The model and the initial data

Write the flow as $(u,v,\lambda)$, where $u,v$ are the longitudinal and transverse velocities and $\lambda$ is the reaction progress. The channel is $\mathbb R\times(0,20)$, with zero normal velocity at the walls and an upstream state at rest. In the normalization used here the equations are

$$
u_t+(u^2/2)_x+v_y=-\lambda_x/2+\nu u_{xx},\qquad v_x=u_y,\qquad \lambda_x=-R(u,\lambda).
$$

The model fixes the heat-release parameter at $12/5$, the activation parameter at $25/18$, and the ignition threshold at $\sqrt{12/5}\,u+(12/5)\lambda=1$. The planar ZND profile is normalized to have unit half-reaction length. An admissible initial velocity is a planar profile plus the gradient of a smooth potential supported behind the leading shock, inside the channel. The definition bounds the longitudinal perturbation and requires genuine transverse dependence. Initial progress satisfies the reaction equation on each longitudinal row. [Model, rate law, and admissible data](outputs/TriplePointCModel.lean)

There are two limits. First, positive longitudinal viscosities $\nu_j$ tend to zero for a **fixed datum**. A selected inviscid flow satisfies the weak equations, traces and entropy inequality, and is the strong local limit of all three components along one such sequence. Second, for a **fixed selected flow**, a space-time scale $r$ tends to zero about an encounter. This second limit classifies the two velocities. Reaction progress locates the active layer. [Selection rule](outputs/TriplePointCModel.lean) / [Velocity blow-up and convergence](outputs/TriplePointC.lean)

## What the conjecture requires

1. Find one admissible datum $d$ and one time $T>0$ with at least one selected flow.
2. For **each** selected flow $W$ for this pair, find a point $p$ in the active reaction layer and a velocity $c$ of the common edge of two compressive shock sheets. The event includes traces on the sheets and a neighborhood with positive reaction rate and progress bounded away from zero and one. [Encounter](outputs/TriplePointCGeometry.lean)
3. Fix that $W,p,c$. For **every** sequence of positive scales tending to zero, extract a subsequence on which the velocity pair, evaluated in the translating frame, converges strongly in local space-time $L^1$ to an allowed profile. The subsequence and profile may depend on the scale sequence. [FinalConjecture](outputs/TriplePointC.lean)

An allowed profile is almost everywhere stationary in the moving frame and spatially homogeneous of degree zero. Its angular description has four states, two incoming compressive jumps (1-2 and 2-3), an outgoing compressive jump (1-4), and a nonconstant centered rarefaction fan (3-4) with positive opening angle. The formal definition fixes jump and entropy conditions and the cyclic ordering of the rays and fan edges. This specifies the geometry behind the physical description of an incident shock, reflected shock, and Mach stem. [Configuration and Allowed](outputs/TriplePointCProfile.lean)

## Results to build on

| Lean result | Mathematical content and scope |
|---|---|
| [Blow-up source](outputs/TriplePointCBlowupSource.lean), `selected_blowup_source_vanishes` | For a selected solution at an interior point, the rescaled reaction source tends strongly to zero in local $L^1$ along positive scales tending to zero. The conclusion concerns the source term. Velocity compactness is a separate proof obligation. |
| [Fan strength](outputs/TriplePointCFanStrength.lean), `outgoing_slope_negative` | Every configuration in the formalized class has strictly negative outgoing slope parameter $b_{14}$. To apply this to a limit of the actual flow, one must establish membership in that class. |
| [Section correction](outputs/TriplePointCInnerCauchyJet.lean), `first_correction` | Under the stated matching and equation hypotheses on the entry section, the difference of the second normal derivatives of longitudinal velocity equals the template's momentum residual. The same file derives a local quadratic separation under remainder bounds. |
| [Core Jacobian](outputs/TriplePointCCoreJacobian.lean), `three_point_det` and `entry_rank` | For three states the covariance determinant equals the product of the normalized weights times the squared determinant of the consecutive jump vectors. With positive weights and jump amplitudes and distinct slopes, the entry determinant is strictly positive. |

The associated local analytical constructions motivate the last two modules. Existence on a common analytic neighborhood and matching the core to distant incoming and outgoing waves require estimates beyond these Lean statements. In particular, the source tree contains no proof that an admissible full-channel datum generates the required section traces.

## Incoming-layer matching and mode transmission

For the prescribed analytic section trace and a fixed sufficiently small symmetric jump, the local analysis gives three results.

- A finite-rectangle obstruction rules out continuation across the entire transverse strip. A narrower branch through the 23 exterior can still match the isolated 23 layer. The obstruction concerns this prescribed trace.
- On that branch, when the normalized distance $(X-a)/\log(1/\nu)$ stays strictly below $2/[g_d(1-\Delta h_0)]$, the nominal 12 window approaches the middle constant state at growing sections. Here $g_d$ is the largest discrete exterior growth rate, $\Delta=1/\ell-1/k$, $h_0=\ell\sqrt{q_2}/(\ell+\sqrt{q_2})$, and $q_2=C-u_2$. The limiting longitudinal velocity error is at least half the jump if the window contains the target layer center. Matching at the bound or beyond remains open.
- In the frozen 23 layer, each regular growing exterior mode transmits with a strictly positive coefficient into the slowest central spatial mode. The fastest second-order viscosity variation for the prescribed trace retains that component, including tied discrete frequencies and a frequency at the continuous maximum. Its nonlinear evolution remains a proof obligation for matching at later sections.

[Incoming separation](outputs/TriplePointCIncomingSeparation.lean) and the [symmetric threshold](outputs/TriplePointCSymmetricEntryThreshold.lean) formalize the geometry of separating the entry windows. The [frozen spectrum](outputs/TriplePointCSteadyFrozenSpectrum.lean), [outer trace projection](outputs/TriplePointCOuterTraceProjection.lean), [outer wing](outputs/TriplePointCOuterWing.lean), and [middle transmission](outputs/TriplePointCMiddleTransmission.lean) modules verify supporting algebraic estimates. The [logistic scattering module](outputs/TriplePointCLogisticScattering.lean) proves the cubic split, the end-state dispersion identity, and the Frobenius recurrence. The continuation bounds, Gamma-function connection coefficient, and trace noncancellation are analytical results outside the current Lean formalization.

## Where to continue

The theorem `TriplePointC.OpenProblems67.assemble` gives a sufficient route to the conjecture. Its arguments preserve the dependence on the datum, the selected solution, and the encounter. [Assembly theorem and predicate definitions](outputs/TriplePointCOpenProblems67.lean)

| Obligation | A concrete next step | Deliverable |
|---|---|---|
| Construct a selected flow | Establish a common time interval covering the candidate encounter. Obtain viscosity-independent longitudinal amplitude and translation estimates, pass to one viscosity subsequence, and recover the initial and boundary traces. | `SelectedData d T` for one admissible pair. |
| Locate an encounter in each selected flow | On the local-core route, extend the core to a section with separated incoming layers and bound the matching error uniformly in viscosity. Then establish outgoing matching and show how admissible data generate the traces. | For each selected $W$, witnesses $p,c$ satisfying the interior and `Geometry.Encounter` conditions. |
| Prove velocity compactness at that encounter | Control the longitudinal velocity on arbitrary scale sequences and obtain simultaneous compactness for the transverse velocity, for example using localized measure-flux bounds. | `CompactAt W p c`. |
| Classify the limits | Prove stationarity and spatial homogeneity, identify the angular states, and verify the jump, fan-opening and weak entropy conditions. | `ClassifiedAt W p c` for the **same** $W,p,c$. |

A counterexample to a proposed local estimate can rule out that proof route. Refuting the existential conjecture itself requires excluding every admissible datum and time horizon.

## Build and check the code

Install Git and elan. Clone the repository and enter it:

```sh
git clone https://github.com/Ruiming-Cao/fkr-triple-point.git
cd fkr-triple-point
```

Create the local toolchain selector in the repository root. On Windows PowerShell:

```powershell
Set-Content -Encoding ascii lean-toolchain 'leanprover/lean4:v4.19.0'
```

On Linux or macOS:

```sh
echo 'leanprover/lean4:v4.19.0' > lean-toolchain
```

Then run these commands on any platform. The Lean [Lake configuration](lakefile.lean) pins mathlib to commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Lake generates the manifest and build directory locally. Initial dependency and cache downloads require network access.

```sh
lake update
lake exe cache get
lake build +TriplePointCOpenProblems67 +TriplePointCInnerCauchyJet +TriplePointCCoreJacobian +TriplePointCMiddleTransmission +TriplePointCLogisticScattering
lake env lean checks/OpenProblems67Audit.lean
lake env lean checks/InnerCauchyJetAudit.lean
lake env lean checks/CoreJacobianAudit.lean
```

The first audit prints axiom dependencies for the assembly interface. The section and rank audits cover five and two declarations respectively. Independent checks of the assembly theorem and these seven declarations reported only `propext`, `Classical.choice`, and `Quot.sound`. The assembly theorem still takes mathematical hypotheses as arguments.

The default target, `lake build`, covers all 107 research modules in [outputs/](outputs/). The [checks/](checks/) directory contains separate Lean files for inspecting axiom dependencies and checking interfaces. Build the imported modules before running an individual check with `lake env lean`. The assembly and core entry points have been checked on Windows with Lean 4.19.0 and the pinned dependencies. A clean online build of the full library remains unverified.

For a contribution, identify the obligation it advances and state its hypotheses explicitly. Place new mathematical modules in `outputs/`, add their names to the library roots in `lakefile.lean`, and provide a build command and an axiom check for the new theorem.
