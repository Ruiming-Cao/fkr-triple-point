# Triple-wave encounters in the Faria-Kasimov-Rosales model

**Conjecture C remains open.** This repository collects the derivations, counterexamples, Lean sources, and audit records through round 82 for a specified two-dimensional reactive channel. Faria, Kasimov, and Rosales supply the underlying weakly nonlinear model. The choice of data, solution class, and blow-up statement below belongs to this project. [Model paper](https://arxiv.org/abs/1407.8466) / [Mathematical statement and Lean correspondence](outputs/%E5%AE%9A%E7%90%86C-%E5%AE%8C%E6%95%B4%E8%A1%A8%E8%BF%B0%E4%B8%8ELean%E8%AF%AD%E4%B9%89%E6%A0%B8%E9%AA%8C.md)

## The statement to prove

Find one admissible datum $d$ and one time $T>0$ for which at least one vanishing-viscosity solution exists. For **every** selected solution $W$ for that same pair, find an interior encounter $p$ in the active reaction layer and a velocity $c$ of its common edge. Fix $W,p,c$. For **every** positive sequence of scales tending to zero, some strictly increasing subsequence of the moving-frame blow-ups of both velocities must converge strongly in local space-time $L^1$ to an allowed profile. The profile is stationary in that frame and contains three compressive shocks (incident, reflected, and Mach stem) and a rarefaction fan of positive opening angle. The subsequence and profile may depend on the scale sequence. [FinalConjecture](outputs/TriplePointC.lean) / [IsSelected](outputs/TriplePointCModel.lean) / [Encounter](outputs/TriplePointCGeometry.lean) / [Allowed](outputs/TriplePointCProfile.lean)

## Results available for reuse

| Result | What a contributor can use | Extent of the result |
|---|---|---|
| [Round 64](outputs/%E6%96%B0%E7%AC%AC64%E8%BD%AE-%E6%A8%AA%E9%80%9F%E5%BC%BA%E6%94%B6%E6%95%9B%E7%9A%84%E6%B5%8B%E5%BA%A6%E9%80%9A%E9%87%8F%E5%88%A4%E6%8D%AE.md) and [round 66](outputs/%E6%96%B0%E7%AC%AC66%E8%BD%AE-%E5%9B%BA%E5%AE%9A%E4%BA%A4%E7%82%B9%E7%9A%84%E6%89%87%E4%BE%A7%E4%B8%8E%E4%BA%94%E4%B8%AA%E9%80%9F%E5%BA%A6%E8%A7%82%E6%B5%8B.md) | A sufficient flux criterion for transverse velocity compactness and velocity observations that distinguish candidate profiles | The required uniform estimates still have to be established for the selected solution at the proposed encounter. |
| [Round 67](outputs/%E6%96%B0%E7%AC%AC67%E8%BD%AE-%E5%8F%8D%E5%BA%94%E8%A1%8C%E8%A7%A3%E4%B8%AD%E4%B8%A4%E9%81%93%E6%BF%80%E6%B3%A2%E7%9A%84%E5%B9%B6%E5%90%88.md) | Merger of two compressive shocks in one-dimensional reactive rows | The rows give candidate locations and times. The effect of the two-dimensional transverse flux on the shock surfaces and their traces remains open. |
| [Round 75](outputs/%E6%96%B0%E7%AC%AC75%E8%BD%AE-%E7%B2%BE%E7%A1%AE%E5%B1%80%E9%83%A8%E7%A8%B3%E6%80%81%E4%BA%A4%E6%B1%87%E4%B8%8E%E6%9C%89%E9%99%90%E9%98%B6%E5%8C%B9%E9%85%8D.md) | A local steady weak entropy solution with an encounter and an outgoing tangent configuration | The BV existence argument and nonlinear outer-branch induction are written proofs. Lean checks mode sensitivities and the entropy transformation. |
| [Round 77](outputs/%E6%96%B0%E7%AC%AC77%E8%BD%AE-%E5%85%B1%E7%94%A8%E4%B8%AD%E5%A4%AE%E5%8A%BF%E7%9A%84%E5%8F%8C%E5%85%A5%E5%B0%84%E9%BB%8F%E6%80%A7%E5%B1%82.md) and [round 81](outputs/%E6%96%B0%E7%AC%AC81%E8%BD%AE-%E9%BB%8F%E6%80%A7%E6%A0%B8%E5%BF%83%E7%9A%84%E5%BC%B1%E6%B5%8B%E8%AF%95%E5%88%86%E7%A6%BB%E4%B8%8E%E4%B8%89%E6%94%AF%E5%88%9A%E6%80%A7.md) | A two-layer incoming template and an obstruction caused by its momentum residual | These give a test for proposed corrections in the viscous core. |
| [Round 82](outputs/%E6%96%B0%E7%AC%AC82%E8%BD%AE-%E8%B7%A8%E8%BF%87%E4%BA%A4%E7%82%B9%E7%9A%84%E7%B2%BE%E7%A1%AE%E6%B4%BB%E8%B7%83%E9%BB%8F%E6%80%A7%E5%86%85%E5%B1%82.md) | A written construction of an exact local positive-viscosity core crossing the encounter, with lateral matching on a short longitudinal strip | Analytic existence, the common neighborhood, the weak-jump expansion, and lateral matching are written arguments. Lean checks the normal reduction, section correction, quadratic separation, and rank algebra. [Section audit](outputs/TriplePointC-round82-audit.txt) / [Rank audit](outputs/TriplePointC-round82-rank-audit.txt) |

## How to continue the proof

Start with the conditional theorem `TriplePointC.OpenProblems67.assemble`. Its hypotheses specify four sufficient proof obligations and preserve the dependence on the datum, solution, and encounter. [Lean interface](outputs/TriplePointCOpenProblems67.lean) / [Original task notes](outputs/%E5%AE%9A%E7%90%86C-%E7%AC%AC67%E8%BD%AE%E5%BE%85%E8%AF%81%E5%91%BD%E9%A2%98%E6%B8%85%E5%8D%95.md)

1. **Produce a selected solution on a common time interval.** One starting point is the round 67 datum. Establish existence up to a time beyond the proposed merger, with viscosity-independent longitudinal amplitude and translation bounds on that interval. To deliver `SelectedData d T`, pass to a single viscosity subsequence for both velocities and the reaction progress, then verify the traces, walls, upstream state, equations, and entropy condition.
2. **Prove an encounter for every selected solution.** A local task from round 82 is to extend the core longitudinally to separated incoming layers and to the outgoing shock and fan. A separate task is to show how admissible full-channel initial and boundary data generate the section traces. The deliverable for each $W$ is a point and edge velocity satisfying `Geometry.Encounter`, including an active reaction neighborhood, compressive traces, and a common edge of two shock sheets.
3. **Obtain strong compactness of both rescaled velocities.** Fix the $W,p,c$ from the second task. Prove `CompactAt W p c`, for example by establishing longitudinal compactness and the round 64 measure-flux bounds for the transverse velocity. The scale in this step tends to zero *after* the vanishing-viscosity solution has been selected.
4. **Identify the limits.** For this same $W,p,c$, use the round 66 observations to test candidates and verify stationarity, homogeneity, three nondegenerate jumps, a positive fan angle, and the weak entropy conditions. Proving `ClassifiedAt W p c` for every strong limit supplies the classification hypothesis of `assemble`.

For a new lemma, record its hypotheses, the Lean declaration (if formalized), and a command that checks it. For a counterexample, specify whether it eliminates a proposed estimate, a candidate encounter, or every admissible witness to the conjecture.

## Reproducing the Lean checks

Install Git and elan, then run the following commands from the repository root. The toolchain pins Lean 4.19.0. The Lake manifest pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records its dependencies. The first download requires network access.

```sh
lake exe cache get
lake build +TriplePointCOpenProblems67 +TriplePointCInnerCauchyJet +TriplePointCCoreJacobian
lake env lean work/round82-checked/Audit.lean
lake env lean work/round82-rank-checked/Audit.lean
```

The second command imports the conjecture through the assembly module and builds the two round 82 modules. The last two commands print axiom dependencies for five and two declarations respectively. The recorded dependencies are `propext`, `Classical.choice`, and `Quot.sound`. For all 100 research modules under `outputs/`, use `lake build`.

**Release verification.** Six modules were recompiled with the installed Windows toolchain and pinned dependencies: `TriplePointCModel`, `TriplePointCGeometry`, `TriplePointCProfile`, `TriplePointC`, `TriplePointCInnerCauchyJet`, and `TriplePointCCoreJacobian`. Independent Lean processes imported the rebuilt round 82 modules and checked all seven declarations. A clean online build of all 100 modules remains unverified.

## Repository contents

- [Research outputs](outputs/) contains 100 Lean source files, 141 Markdown notes, 86 text records, one SVG, and two round 67 handoff archives. The original notes are in Chinese. Round 68 through round 82 materials are available directly in this directory.
- [Supporting work](work/) contains audit sources, auxiliary calculations, and historical Windows scripts. The historical scripts refer to paths on the original machine. Use the root Lake project for a new checkout.
- The [historical index](%E5%AF%B9%E8%AF%9D%E6%96%87%E4%BB%B6%E7%B4%A2%E5%BC%95.md) and [round 67 handoff guide](outputs/%E5%AE%9A%E7%90%86C-Agent%E6%B4%BE%E5%B7%A5%E8%AF%B4%E6%98%8E.md) document earlier work assignments.
