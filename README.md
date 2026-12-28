# Formalization of `arXiv:2512.15464v3`

> **Version formalized** · [arXiv:2512.15464v3](https://arxiv.org/abs/2512.15464v3) (30 November 2026). Page, theorem and equation numbers refer to the [29-page preprint](https://arxiv.org/pdf/2512.15464v3).

Lean 4 (`v4.37.0`) formalization of *Capillary L<sub>p</sub>-Christoffel–Minkowski problem* by Yingxiang Hu and Mohammad N. Ivaki.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *Capillary L<sub>p</sub>-Christoffel–Minkowski problem*
- **Authors** · Yingxiang Hu and Mohammad N. Ivaki
- **Source** · [arXiv:2512.15464v3](https://arxiv.org/abs/2512.15464v3) · [PDF](https://arxiv.org/pdf/2512.15464v3)
- **Source paper license** · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- **Disclaimer of warranties** · [Section 5 of CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en#s5) applies to the material distributed under that license.
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The [proof guide](PROOFS.md) follows the paper section by section. The [formalization notes](#formalization-notes) explain why the regularity issue in LLN17 does not affect §6.
- **Formalization license** · The repository specifies no separate license for the original Lean code. The adaptation from PaperLib is covered by the [Apache License 2.0](LICENSES/Apache-2.0.txt).

<details>
<summary>Lean sources and credits</summary>

- [Oscillation.lean](CapillaryLp/Oscillation.lean) adapts the oscillation argument from `PrescribedLp/EKInterior.lean` and [PaperLib's Evans–Krylov estimate](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Analysis/PDE/MongeAmpere/Sb/EvansKrylovInterior.lean). Copyright © 2026 The PaperLib contributors. The adaptation is covered by the [Apache License 2.0](LICENSES/Apache-2.0.txt).
- The cutoff argument in [Superposition.lean](CapillaryLp/Superposition.lean) follows `PrescribedLp/Composition.lean` in the [companion formalization](https://github.com/mohammadivaki/prescribed-lp-curvature) of Hu and Ivaki, *Prescribed L<sub>p</sub> curvature problem*.
- The [fixed point index](CapillaryLp/IndexHomotopy.lean) uses [PaperLib's Leray–Schauder theory](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Dynamics/FixedPoints/LinearizationIndex.lean).

</details>

## Architecture

[**Theorem 1.1**](CapillaryLp/LLNCap.lean#L76) · All four formulations use the estimates in §§3–5 and the degree and uniqueness arguments in §6.

- [**A priori estimates**](CapillaryLp/WeakPower.lean#L120) · The [reflection argument](CapillaryLp/ReflectedHeight.lean#L67), the [bound on the sum of the principal radii](CapillaryLp/Radii.lean#L81), the [higher derivative estimates](CapillaryLp/PrescribedRegularity.lean#L80) and [strict convexity](CapillaryLp/FullRank.lean#L59) exclude solutions on the boundary of the [open set](CapillaryLp/AdmissibleDomain.lean#L124) in §6.
- [**Existence by degree**](CapillaryLp/LLNCap.lean#L26) · The homotopy starts at $q=1$. The [initial index](CapillaryLp/LLNDegree.lean#L27) is $1$ or $-1$. By [homotopy invariance](CapillaryLp/LLNIndex.lean#L79), the degree is nonzero at $q=p$.
- [**Uniqueness**](CapillaryLp/AFUnique.lean#L83) · The proof uses [Hölder’s inequality](CapillaryLp/KeyInequalities.lean#L142), equality in the Alexandrov–Fenchel inequality, evenness and homogeneity.

[CapillaryLp.lean](CapillaryLp.lean) imports the project. The [project metadata](formalization.yaml) lists the main declarations.

## Source Correspondence

The declarations below belong to the namespace `CapillaryLp`. The [proof guide](PROOFS.md) covers all 25 numbered items.

<details>
<summary>§§1–2 · Main result, capillary geometry and area measures, pp. 2–10</summary>

- [Theorem 1.1](CapillaryLp/LLNCap.lean#L76) · The [expanded statement](Verify.lean#L672-L710) includes the hypotheses on the datum, the translated Gauss map, the support function and both equations.
- [Definition 2.1](CapillaryLp/LocalSurface.lean#L44), [Definition 2.2](CapillaryLp/TranslatedGauss.lean#L41) and [Definition 2.3](CapillaryLp/WideMixed.lean#L58) · Capillary hypersurfaces, support functions and mixed volumes.
- [Theorem 2.4 and Remark 2.5](CapillaryLp/WideParallel.lean#L233) and [Lemma 2.6](CapillaryLp/WideSteiner.lean#L37) · Parallel hypersurfaces, the identity $s_{\Sigma_t}=s_\Sigma+t\ell$ and the local Steiner formula.
- [Definition 2.7](CapillaryLp/AreaOnCap.lean#L72), [Remark 2.8](CapillaryLp/SurfaceBoundaryMeasure.lean#L82) and [Theorem 2.9](CapillaryLp/GraphTheorem.lean#L70) · Area measures and [estimates along segments](CapillaryLp/Graph.lean#L96) for convex graphs.

</details>

<details>
<summary>§§3–5 · A priori estimates and strict convexity, pp. 11–23</summary>

- [Lemma 3.1](CapillaryLp/IntegralUpper.lean#L80), [Proposition 3.2](CapillaryLp/PrescribedRatio.lean#L81) and [Lemma 3.3](CapillaryLp/PrescribedHeight.lean#L55) · Upper and lower bounds for the maximum of the support function.
- [Theorem 3.4](CapillaryLp/RotationalResult.lean#L49) · A quadratic barrier bounds the height for rotationally symmetric hypersurfaces.
- [Theorem 3.5](CapillaryLp/LiftingFormula.lean#L46), [Lemma 3.6](CapillaryLp/BeltFormula.lean#L51) and [Lemma 3.7](CapillaryLp/SubspaceSupport.lean#L23) · Area measures of convex sets in a proper subspace and the measure of a spherical belt.
- [Lemma 3.8](CapillaryLp/SphericalMeasure.lean#L66), [Corollary 3.9](CapillaryLp/SubspaceSupport.lean#L47) and [Lemma 3.10](CapillaryLp/BeltSupport.lean#L114) · The formula for polytopes, the support of the area measure and a lower bound for the support function on a closed belt.
- [Theorem 3.11](CapillaryLp/ReflectedHeight.lean#L67) · The reflection argument yields lower bounds for the height and support function of even hypersurfaces.
- [Lemma 4.1](CapillaryLp/PrescribedRegularity.lean#L62) and [Proposition 4.2](CapillaryLp/PrescribedRegularity.lean#L80) · The [covariant commutation formula](CapillaryLp/TraceLaplacian.lean#L66) and the [boundary estimate for $F^{\mu\mu}$](CapillaryLp/ConormalMinor.lean#L114-L173) bound the sum of the principal radii. Proposition 4.2 bounds the higher derivatives.
- [Theorem 5.1](CapillaryLp/CapFullRank.lean#L79) · The [spherical viscosity inequality](CapillaryLp/RankCovariant.lean#L74) and the [Hopf estimate](CapillaryLp/RankGeodesic.lean#L17) imply strict convexity. At the boundary, the proof derives the [tangential sum](CapillaryLp/RankBoundary.lean#L110) before setting [$\tau_{\mu\mu}=0$](CapillaryLp/RankRim.lean#L28).

</details>

<details>
<summary>§6 · Existence, linearization and uniqueness, pp. 23–25</summary>

- [Degree construction, p. 24](CapillaryLp/LLNCap.lean#L39) · For $1\leq q\leq p$, the datum is $\psi_q=\phi^{(q+k-1)/(p+k-1)}$. The [construction of Li, Liu and Nguyen](CapillaryLp/LLNFormula.lean#L39) reduces the boundary value problem to finding a zero of $s\mapsto s+K(q,s)$, where $K$ is the [compact map](CapillaryLp/LLNReduction.lean#L21).
- [Lemma 6.1](CapillaryLp/RobinRegularity.lean#L93) · The full pair $(L,-M)$ has [Fredholm index zero](CapillaryLp/RobinFredholm.lean#L74) on the even spaces for $m=2$. The trivial kernel and [boundary regularity](CapillaryLp/RobinRegularity.lean#L65) imply the [isomorphism at $q=1$](CapillaryLp/LLNInitial.lean#L31) for $m=4$.
- [Uniqueness, pp. 24–25](CapillaryLp/AFUnique.lean#L83) · The [two integral inequalities](CapillaryLp/KeyInequalities.lean#L187) and the [equality case](CapillaryLp/WideEquality.lean#L66) imply uniqueness.
- The [proof by continuity](CapillaryLp/OnCap.lean#L84) and the [degree argument in the affine chart](CapillaryLp/DegreeContinuation.lean#L567) are additional proofs. The affine argument uses a different normalization.

</details>

## Formalization Notes

### Regularity of the oblique coefficient in LLN17

In [Theorem 2](https://sites.math.rutgers.edu/~yyli/2015b.pdf#page=5), Li, Liu and Nguyen assume that the oblique coefficients $b_i$ belong to $C^{1,\alpha}(\partial\Omega)$. In [Step 2 of the proof of Proposition 6.1](https://sites.math.rutgers.edu/~yyli/2015b.pdf#page=15), the expansion in (6.5) involves $\Delta_T b_i$, which need not exist classically under this assumption. The argument as written does not justify the dependence of the constants in (6.6) and (6.7) on the indicated norms alone.

This regularity issue does not affect the proof in Section 6 of our paper. In stereographic coordinates, the [oblique coefficient](CapillaryLp/LLNPull.lean#L198) is $b_i(x)=x_i/\sin\theta$ on $\partial\Omega$, where $\Omega=B_{\tan(\theta/2)}(0)$. It is smooth and independent of $q$ and $s$. The [interior coefficients](CapillaryLp/LLNPrincipal.lean#L81) are uniformly bounded in $C^{2,\alpha}(\overline{\Omega})$. For this family, we prove the [uniform isomorphism](CapillaryLp/LLNUniform.lean#L35) and [relative compactness of the image](CapillaryLp/LLNCompact.lean#L77) of $K$ in Lean.

- Y.-Y. Li, J. Liu and L. Nguyen, [*A degree theory for second order nonlinear elliptic operators with nonlinear oblique boundary conditions*](https://doi.org/10.1007/s11784-016-0382-0), J. Fixed Point Theory Appl. **19** (2017), 853–876. See [Section 3](https://sites.math.rutgers.edu/~yyli/2015b.pdf#page=4) for the construction of the degree.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

1. `lake exe cache get`
2. `lake build CapillaryLp`
3. `lake env lean Verify.lean`
4. `lake env lean --run Replay.lean`

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins [PaperLib](https://github.com/google-deepmind/formal-papers), [TauCeti](https://github.com/TauCetiProject/TauCeti) and [mathlib](https://github.com/leanprover-community/mathlib4).

[Verify.lean](Verify.lean) checks all 8,410 declaration entries in 647 modules, traces 43 proofs and checks 212 declaration references in [formalization.yaml](formalization.yaml). The [dependency checks](Verify.lean#L580-L631) follow the proof of Theorem 1.1 through Lemma 4.1 for the family of data, Theorem 5.1 and Lemma 6.1. No proof contains `sorry` or `admit`. There are no custom axioms. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](Replay.lean) rechecks 8,388 distinct declarations in the Lean kernel over the external imports. The remaining entries consist of 14 identical repetitions and 8 compiler-generated runtime implementations. The axiom audit includes the runtime implementations. See the [verification transcript](VERIFICATION.txt) and [checksums](SHA256SUMS).

<details>
<summary>Inspect the theorem statements and axioms in Lean</summary>

`import CapillaryLp`<br>
`open CapillaryLp`<br>
`#check theorem_1_1`<br>
`#check theorem_1_1_by_lln17`<br>
`#check DiskSpace.section_6_lln`<br>
`#check DiskSpace.LLN.continuation_from_one`<br>
`#check DiskSpace.LLN.uniform_iso`<br>
`#check DiskSpace.LLN.K_compact`<br>
`#check theorem_1_1_on_cap`<br>
`#check theorem_1_1_by_degree`<br>
`#print axioms theorem_1_1_by_lln17`<br>
`#print axioms DiskSpace.LLN.continuation_from_one`

</details>
