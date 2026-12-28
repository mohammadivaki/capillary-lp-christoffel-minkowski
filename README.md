# Capillary L<sub>p</sub>-Christoffel–Minkowski problem

Lean 4 formalization of *Capillary L<sub>p</sub>-Christoffel–Minkowski problem* by Yingxiang Hu and Mohammad N. Ivaki, [arXiv:2512.15464v3](https://arxiv.org/pdf/2512.15464v3).

[Theorem 1.1](CapillaryLp/CapMain.lean#L84) · [Proofs by section and page](PROOFS.md) · [Degree argument in Section 6](CapillaryLp/LLNCap.lean#L25) · [Verification](#verification)

## Theorem 1.1

Let $1\leq k<n$, $1<p<k+1$ and $0<\theta<\pi/2$. Suppose $\phi$ is smooth, positive and even on the translated spherical cap $\mathcal{C}_\theta$. For $b=\phi^{-1/(p+k-1)}$, assume that

$$
\begin{aligned}
\nabla^2 b + b g &\geq 0 &&\text{in }\mathcal{C}_\theta,\\
\nabla_\mu b &\leq \cot\theta\, b &&\text{on }\partial\mathcal{C}_\theta.
\end{aligned}
$$

There is a unique even, smooth, strictly convex capillary hypersurface of contact angle $\theta$ in the closed upper half-space whose support function $s$ satisfies

$$
\begin{aligned}
\sigma_k\big((\nabla^2s+sg)^\sharp\big)&=s^{p-1}\phi &&\text{in }\mathcal{C}_\theta,\\
\nabla_\mu s&=\cot\theta\,s &&\text{on }\partial\mathcal{C}_\theta.
\end{aligned}
$$

Here $\mu$ is the outward unit conormal, and $\sigma_k$ is the unnormalized elementary symmetric function. Evenness refers to reflection of the first $n$ coordinates. Uniqueness concerns the hypersurface as a subset of $\mathbb{R}^{n+1}$.

```lean
import CapillaryLp

#check CapillaryLp.theorem_1_1_by_lln17
#check CapillaryLp.DiskSpace.section_6_lln
#check CapillaryLp.theorem_1_1_on_cap
#check CapillaryLp.theorem_1_1_by_degree
#print CapillaryLp.Wide.AdmissibleOnCap
#print CapillaryLp.Wide.OnCap
#print CapillaryLp.Wide.CapEquation
```

The [expanded statement](Verify.lean) includes the hypotheses on $\phi$, the contact angle, the bijectivity of the translated Gauss map, the maximum formula for $s$ and both equations.

## Existence by degree

The proof of [`theorem_1_1_by_lln17`](CapillaryLp/LLNCap.lean#L72) follows Section 6 of v3. For $1\leq q\leq p$, put $\psi_q=\phi^{(q+k-1)/(p+k-1)}$ and write $E_q(s)$ for the interior and boundary equations. On the stereographic ball $B_{\tan(\theta/2)}(0)$ the [operators of Li, Liu and Nguyen](CapillaryLp/LLNFormula.lean#L39) define the map

$$
\Phi_q(s)=s+P_{q,s}^{-1}\bigl(JE_q(s)-P_{q,s}s\bigr).
$$

The [proof of invertibility](CapillaryLp/LLNUniform.lean#L35) uses a single shift for the entire family on the even Hölder spaces. The [continuation argument](CapillaryLp/LLNCap.lean#L25) starts from the solution at $q=1$. By linearization, excision and homotopy invariance, the Leray–Schauder degree of $\Phi_q$ at zero is constant on $[1,p]$ and equals $1$ or $-1$. In particular, $E_p$ has a zero.

The [proof guide](PROOFS.md) also describes the [proof by continuity](CapillaryLp/CapMain.lean#L84) and the [degree argument in the affine chart](CapillaryLp/DegreeContinuation.lean#L567). The latter uses a different normalization.

**Regularity of the oblique coefficient in LLN17.** In [Theorem 2](https://sites.math.rutgers.edu/~yyli/2015b.pdf#page=5), Li, Liu and Nguyen assume that the oblique coefficients $b_i$ belong to $C^{1,\alpha}(\partial\Omega)$. In [Step 2 of the proof of Proposition 6.1](https://sites.math.rutgers.edu/~yyli/2015b.pdf#page=15), the expansion in (6.5) involves $\Delta_T b_i$, which need not exist classically under this assumption. The argument as written does not justify the dependence of the constants in (6.6) and (6.7) on the indicated norms alone.

This regularity issue does not affect the proof in Section 6 of our paper. In stereographic coordinates, the [oblique coefficient](CapillaryLp/LLNPull.lean#L198) is $b_i(x)=x_i/\sin\theta$ on $\partial\Omega$, where $\Omega=B_{\tan(\theta/2)}(0)$. It is smooth and independent of $q$ and $s$. The [interior coefficients](CapillaryLp/LLNPrincipal.lean#L81) are uniformly bounded in $C^{2,\alpha}(\overline{\Omega})$. For this family, we prove the [uniform isomorphism](CapillaryLp/LLNUniform.lean#L35) and [relative compactness of the image](CapillaryLp/LLNCompact.lean#L77) of $K$ in Lean.

## Verification

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.37.0, PaperLib, TauCeti and Mathlib. With Lean installed through Elan, run the following commands in this directory.

```sh
lake exe cache get
lake build CapillaryLp
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The first command downloads cached dependencies. Lake can build missing dependencies from source. [CapillaryLp.lean](CapillaryLp.lean) imports the library. [Verify.lean](Verify.lean) checks that the root imports every source module, inspects all declarations for placeholders and additional axioms, and traces the dependencies of selected proofs. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](Replay.lean) checks the project declarations again with Lean's kernel in an environment containing the external imports. Lean's replay procedure omits compiler-generated runtime implementations. The axiom audit includes them. These checks concern the formal statements and proofs. The comparison with the paper is recorded separately in [PROOFS.md](PROOFS.md).

The [verification transcript](VERIFICATION.txt) records 7,583 entries across 594 modules. Of these, 12 are identical repetitions and 8 are compiler-generated runtime implementations. Kernel replay checked the remaining 7,563 distinct declarations. The [checksums](SHA256SUMS) cover the project sources, documentation and transcript.

## Sources and acknowledgments

The Lean proofs and documentation were prepared with AI assistance. The [project metadata](formalization.yaml) records the source version and dependency revisions.

- Y.-Y. Li, J. Liu and L. Nguyen, [*A degree theory for second order nonlinear elliptic operators with nonlinear oblique boundary conditions*](https://doi.org/10.1007/s11784-016-0382-0), J. Fixed Point Theory Appl. **19** (2017), 853–876. See [Section 3](https://sites.math.rutgers.edu/~yyli/2015b.pdf#page=4) for the construction of the degree.
- [Oscillation.lean](CapillaryLp/Oscillation.lean) adapts the oscillation argument from `PrescribedLp/EKInterior.lean` and [PaperLib's Evans–Krylov estimate](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Analysis/PDE/MongeAmpere/Sb/EvansKrylovInterior.lean). Copyright © 2026 The PaperLib contributors. The adaptation is covered by the [Apache License 2.0](LICENSES/Apache-2.0.txt).
- The cutoff argument in [Superposition.lean](CapillaryLp/Superposition.lean) follows `PrescribedLp/Composition.lean` in the [companion formalization](https://github.com/mohammadivaki/prescribed-lp-curvature) of Hu and Ivaki, *Prescribed L<sub>p</sub> curvature problem*.
- The [fixed point index](CapillaryLp/IndexHomotopy.lean) uses [PaperLib's Leray–Schauder theory](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Dynamics/FixedPoints/LinearizationIndex.lean).
