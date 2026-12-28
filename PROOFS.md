# Proofs in Lean for arXiv:2512.15464v3

The numbering and page references follow [Yingxiang Hu and Mohammad N. Ivaki, *Capillary Lₚ-Christoffel–Minkowski problem*, v3](https://arxiv.org/pdf/2512.15464v3). All declaration names below are relative to the namespace `CapillaryLp`. The links point to source files imported by [CapillaryLp.lean](CapillaryLp.lean).

## Theorem 1.1 · p. 2

The Lean theorem [`theorem_1_1_on_cap`](CapillaryLp/CapMain.lean#L8) proves existence and uniqueness of the even, strictly convex capillary hypersurface as a subset of $\mathbb{R}^{n+1}$ for $1\leq k<n$, $1<p<k+1$ and $0<\theta<\pi/2$. In [`Wide.AdmissibleOnCap`](CapillaryLp/CapOperators.lean#L58), the datum $\phi$ is smooth, positive and even on $\mathcal{C}_{\theta}$. For $b=\phi^{-1/(p+k-1)}$, the remaining hypotheses are

$$
\begin{aligned}
\nabla^2b+bg&\geq 0&&\text{in }\mathcal{C}_{\theta},\\
\nabla_{\mu}b&\leq \cot\theta\,b&&\text{on }\partial\mathcal{C}_{\theta}.
\end{aligned}
$$

In [`Wide.OnCap`](CapillaryLp/OnCap.lean#L43), the normal and the enclosed body are quantified existentially. For the support function $s$, [`Wide.CapEquation`](CapillaryLp/CapOperators.lean#L66) requires

$$
\begin{aligned}
\sigma_k(\tau^{\sharp}[s])&=s^{p-1}\phi&&\text{in }\mathcal{C}_{\theta},\\
\nabla_{\mu}s&=\cot\theta\,s&&\text{on }\partial\mathcal{C}_{\theta}.
\end{aligned}
$$

The values of $\phi$ outside the cap are arbitrary. The proof of [`Wide.onCap_exists_unique`](CapillaryLp/OnCap.lean#L67) also covers $p=1$.

For acute angles, the [chart](CapillaryLp/CapCoordinates.lean) and the [lift of the support function](CapillaryLp/Equation.lean) are

$$
w(x)=\sqrt{1+\|x\|^2},\quad
\zeta(x)=\frac{(x,1)}{w(x)}-\cos\theta\,e_{n+1},\quad
u(x)=w(x)s(\zeta(x)),\quad \|x\|\leq \tan\theta.
$$

The [metric, connection and unit conormal](CapillaryLp/CapConnection.lean) determine the derivatives in the chart. By [`tau_eq`](CapillaryLp/Round.lean#L26), the matrix of $\tau[s]$ is $D^2u/w$ in the chart. The proof of [`sigma_eigen`](CapillaryLp/Round.lean#L63) relates the mixed discriminant to the eigenvalues of $\tau^{\sharp}[s]$. The Robin condition becomes $Du(x)[x]=u(x)$ on the boundary. The same proof applies in Gauss coordinates ([`theorem_1_1`](CapillaryLp/Main.lean#L20)), for graphs ([`theorem_1_1_graph`](CapillaryLp/GraphResult.lean#L14)) and for hypersurfaces with the datum in the chart ([`theorem_1_1_surface`](CapillaryLp/SurfaceResult.lean#L14)).

## Section 2 · Geometry and area measures

| Item | Lean declarations | Scope |
| --- | --- | --- |
| Definition 2.1, p. 3 | [`CapillaryHypersurface`](CapillaryLp/RegularCapillary.lean#L41), [`CapillarySurface`](CapillaryLp/LocalSurface.lean#L44) | Local charts, a unit normal and the contact angle. Strict convexity requires a convex enclosed body with nonempty interior and a positive definite second fundamental form. |
| Definition 2.2, p. 4 | [`Wide.capSupport`](CapillaryLp/TranslatedGauss.lean#L41), [`Wide.gauss_diffeomorphism`](CapillaryLp/TranslatedGauss.lean#L99), [`Wide.support_max`](CapillaryLp/TranslatedGauss.lean#L111) | For $0<\theta<\pi$, the translated Gauss map is a diffeomorphism. The inverse determines the support function, which equals the maximum of the linear functional on the hypersurface. |
| Definition 2.3, p. 4 | [`determinant_polarization`](CapillaryLp/DiscriminantUnique.lean#L60), [`Wide.capillaryVolume`](CapillaryLp/WideMixed.lean#L58), [`Wide.definition_2_3_support`](CapillaryLp/WideMixed.lean#L103) | Polarization of the determinant and the integral with $k$ copies of $s$ and $n-k$ copies of $\ell$. For acute angles, [`Wide.capillaryVolume_eq`](CapillaryLp/WideClassical.lean#L58) relates the integral to the classical mixed volume. |
| Theorem 2.4, p. 5 | [`Wide.theorem_2_4`](CapillaryLp/WideParallel.lean#L233) | For $0<\theta<\pi$ and $t>0$, the offset is strictly convex and capillary. Its enclosed body is both the intersection with the half-space and the Minkowski sum in the theorem. |
| Remark 2.5, p. 7 | [`Wide.theorem_2_4`](CapillaryLp/WideParallel.lean#L233) | The identity for the Minkowski sum is part of Theorem 2.4. The historical attribution and illustration require no separate mathematical statement. |
| Lemma 2.6, p. 7 | [`Wide.lemma_2_6`](CapillaryLp/WideSteiner.lean#L37) | Local Steiner formula for $0<\theta<\pi$, every Borel set and every positive radius. |
| Definition 2.7, p. 9 | [`definition_2_7`](CapillaryLp/SurfaceMeasure.lean#L57), [`Wide.definition_2_7`](CapillaryLp/AreaOnCap.lean#L72) | The integral over the hypersurface and the density on the cap both include the factor $\binom{n}{k}^{-1}$, for $0\leq k\leq n$ and acute angles. |
| Remark 2.8, p. 9 | [`remark_2_8_surface`](CapillaryLp/SurfaceBoundaryMeasure.lean#L82), [`CapillarySurface.rim_cone`](CapillaryLp/SurfaceBoundaryMeasure.lean#L62), [`CapillarySurface.top_area`](CapillaryLp/SurfaceBoundaryMeasure.lean#L72) | Absolute continuity, zero mass on the rim, the weighted restriction of the classical measure, the normal cone and the bottom face contribution to $S_n$. |
| Theorem 2.9, p. 9 | [`theorem_2_9_surface`](CapillaryLp/GraphTheorem.lean#L70) | Gradient and distance estimates for a convex $C^1$ graph. For an even hypersurface of height $H$, the base contains the disk of radius $H/\tan\theta$ and the enclosed region contains the scaled model cap. |

**Theorem 2.4.** In [principal directions](CapillaryLp/OffsetImmersion.lean#L94), we have $d\phi_t(v_i)=(1+t\kappa_i)v_i$. If $\phi_t(x)=\phi_t(x')$, the [inner product identity](CapillaryLp/WideSupport.lean#L74) and convexity yield $\langle\nu(x'),\nu(x)\rangle=1$. Hence $\nu(x')=\nu(x)$ and the injectivity of the Gauss map gives $x'=x$. Using a [supporting normal](CapillaryLp/WideProjection.lean#L99) to $K_t$, we obtain [the boundary identity](CapillaryLp/WideCut.lean#L68) $\partial L_t\setminus P=\Sigma_t\setminus P$. Taking the [closure](CapillaryLp/WideParallel.lean#L66) gives $\Sigma_t$. Finally, the [support function of the offset](CapillaryLp/WideParallel.lean#L142) and that of the [Minkowski sum](CapillaryLp/WideParallel.lean#L186) both equal $s_\Sigma+t\ell$. Hence the [two bodies coincide](CapillaryLp/WideParallel.lean#L207).

The [acute-angle case](CapillaryLp/SurfaceParallel.lean#L28) follows from Theorem 2.4 by identifying the model body in Gauss coordinates. The [coordinate identities](CapillaryLp/Parallel.lean#L80) hold for $C^2$ support functions.

**Theorem 2.9.** We [integrate](CapillaryLp/Graph.lean#L96) along the segment from a [nearest boundary point](CapillaryLp/Graph.lean#L150) to $x'$. Since $f=0$ on $\partial\Omega$ and $|Df|\leq\tan\theta$, we obtain $|f(x')|\leq\operatorname{dist}(x',\partial\Omega)\tan\theta$. In the even case, evaluating this estimate at the origin gives the [inscribed disk](CapillaryLp/Graph.lean#L172). Integrating [along the radius](CapillaryLp/Graph.lean#L197) from $0$ to $x'$ yields $f(x')\leq -H+|x'|\tan\theta$, which gives the [cone inclusion](CapillaryLp/ConvexSlope.lean#L92). The [graph formulation](CapillaryLp/Cone.lean#L81) uses the same two integrals.

## Section 3 · Bounds for the support function and the height

The predicate [`Wide.PrescribedCap`](CapillaryLp/PrescribedCap.lean#L45) expresses (3.1) for the support function of the hypersurface. For a positive support function at an acute angle, [`Wide.prescribed_iff`](CapillaryLp/PrescribedCap.lean#L80) proves equivalence with the interior and boundary equations. For fixed $n,k,p,\theta$ and bounds $0<\phi_0\leq \phi\leq \phi_1$, the height and support bounds are uniform in $q\in[1,p]$ and the hypersurface.

| Item | Lean declarations | Scope |
| --- | --- | --- |
| Lemma 3.1, p. 11 | [`Wide.lemma_3_1`](CapillaryLp/PrescribedHeight.lean#L44), [`Wide.lemma_3_1_integral`](CapillaryLp/IntegralUpper.lean#L80) | Uniform upper bound. The integral proof includes [`Wide.ibp_q`](CapillaryLp/CapMoments.lean#L63). |
| Proposition 3.2, p. 12 | [`Wide.proposition_3_2`](CapillaryLp/PrescribedRatio.lean#L81) | The quotient of $s$ by the model support function $\ell$ satisfies the equation in Proposition 3.2 and has zero conormal derivative. |
| Lemma 3.3, p. 12 | [`Wide.lemma_3_3`](CapillaryLp/PrescribedHeight.lean#L55) | The maximum of $s$ exists and satisfies the explicit lower bound with exponent $1/(k+1-p)$. |
| Theorem 3.4, p. 13 | [`Wide.theorem_3_4_barrier`](CapillaryLp/RotationalResult.lean#L49), [`Wide.theorem_3_4`](CapillaryLp/PrescribedHeight.lean#L85) | The proof combines the integral estimate in Lemma 3.1 with the graph estimate in Theorem 2.9 and the quadratic barrier. |
| Theorem 3.5, p. 14 | [`Steiner.theorem_3_5`](CapillaryLp/LiftingFormula.lean#L46) | Lifting the area measure from a proper subspace for nonnegative measurable integrands. The proof includes the binomial coefficient ratio. |
| Lemma 3.6, p. 15 | [`Steiner.lemma_3_6`](CapillaryLp/BeltFormula.lean#L51) | Exact belt measure and positivity for measurable spherical sets of positive measure. |
| Lemma 3.7, p. 15 | [`Steiner.lemma_3_7`](CapillaryLp/SubspaceSupport.lean#L23) | The area measure vanishes for $k$ larger than the dimension of the linear span. |
| Lemma 3.8, p. 16 | [`Steiner.lemma_3_8`](CapillaryLp/SphericalMeasure.lean#L66) | Face sum, support inclusion and spherical images for polytopes of arbitrary dimension. |
| Corollary 3.9, p. 16 | [`Steiner.corollary_3_9`](CapillaryLp/SubspaceSupport.lean#L47) | The formula and support inclusion hold for any nonempty compact convex set contained in the proper subspace. |
| Lemma 3.10, p. 16 | [`Steiner.lemma_3_10`](CapillaryLp/BeltSupport.lean#L114) | The constant is independent of the two angles. The lower bound holds eventually throughout the closed belt. |
| Theorem 3.11, p. 17 | [`Wide.theorem_3_11_reflection`](CapillaryLp/ReflectedHeight.lean#L67), [`Wide.theorem_3_11`](CapillaryLp/PrescribedHeight.lean#L70) | The reflection proof applies the area measure estimates. A second proof relies on [`uniform_height`](CapillaryLp/Noncollapse.lean#L66) in the affine chart. Both include the two bounds on $s$. |

The proof of Theorem 1.1 uses [the integral estimate](CapillaryLp/DiskIntegralUpper.lean#L88) and [the maximum of $s/\ell$](CapillaryLp/Touch.lean#L81). In Lemma 3.1 the symmetry of the mixed volumes expresses the integration by parts identity. The Newton–Maclaurin inequality and [two applications of Hölder’s inequality](CapillaryLp/MomentHolder.lean#L33) bound the first moment of $s$ uniformly in $q$. The case $q=1$ is treated separately.

In [Lemma 3.10](CapillaryLp/BeltSupport.lean#L114), uniform convergence bounds $h_i$ from below by $2c_\star$ on the unit sphere of $L$ and from above by $c_\star\tan\beta_1$ on the unit sphere of $L^\perp$. Symmetry then implies $h_i\geq c_\star\sin\beta_1$ on the closed belt.

In [Theorem 3.11](CapillaryLp/ReflectedHeight.lean#L67), we first [pass to a subsequence](CapillaryLp/ReflectedSequence.lean#L45) along which $q_i$ converges. Suppose the reflected bodies converge to a horizontal set spanning a subspace $L$ of dimension $m$. The proof [excludes all three cases](CapillaryLp/AreaObstruction.lean#L26). If $m<k$, the [local Steiner formula on Borel sets](CapillaryLp/TubeDimension.lean#L89) implies that the area measure vanishes. If $m=k$, the [formula for a polytope](CapillaryLp/SubspaceApproximation.lean#L50) and [approximation in $L$](CapillaryLp/SubspaceApproximation.lean#L90) locate the support of the area measure.

If $m>k$, the limit has [nonempty interior in $L$](CapillaryLp/SupportLimit.lean#L55). Thus its [intrinsic area measure has positive mass](CapillaryLp/IntrinsicArea.lean#L87). The estimates for [open sets](CapillaryLp/AreaLimit.lean#L87) and [closed sets](CapillaryLp/AreaLimit.lean#L97) enter the [weighted belt comparison](CapillaryLp/WeightedBelt.lean#L79). For fixed $\beta_1$, the ratio of the two angular integrals [converges to $\sin^k\beta_1$](CapillaryLp/SmallBelt.lean#L52) as $\beta_2\downarrow\beta_1$. Letting $\beta_1\downarrow0$ yields the contradiction.

The project includes proofs of Theorem 3.5 and Lemma 3.8, cited in v3 from [GKW11, Thm. 6.2] and [Sch14, (4.20), (4.24)], respectively. The definition [`Steiner.areaMeasure`](CapillaryLp/LocalArea.lean#L34) uses the binomial normalization. Both the local Steiner formula in [`Steiner.standard_steiner`](CapillaryLp/LocalSteiner.lean#L47) and weak continuity in [`Steiner.area_cont`](CapillaryLp/AreaContinuity.lean#L53) hold for nonempty compact convex sets, including sets with empty interior.

## Sections 4 and 5 · Regularity and strict convexity

| Item | Lean declaration | Scope |
| --- | --- | --- |
| Lemma 4.1, p. 19 | [`Wide.lemma_4_1`](CapillaryLp/PrescribedRegularity.lean#L62) | Uniform bound on the sum of the principal radii for a positive $C^2$ datum. |
| Proposition 4.2, p. 21 | [`Wide.proposition_4_2`](CapillaryLp/PrescribedRegularity.lean#L80) | For a smooth positive datum, [`DerivativeBounds`](CapillaryLp/EveryExponent.lean#L23) bounds all derivatives through order $m$ on the closed disk, including their Hölder seminorms for $0<\alpha\leq 1$. |
| Theorem 5.1, p. 21 | [`Wide.theorem_5_1`](CapillaryLp/CapFullRank.lean#L79) | Suppose $q\geq 1$ and the positive $C^2$ datum satisfies the two structural inequalities with $p$ replaced by $q$. For every positive $C^4$ solution with $\tau[s]\geq 0$, all eigenvalues of $\tau^{\sharp}[s]$ are positive up to the boundary. No evenness assumption is needed. |

**Lemma 4.1.** The proof of Theorem 1.1 uses [Lemma 4.1 for a family of data](CapillaryLp/Radii.lean#L81) since $\psi_q$ varies with $q$. Put $F=\sigma_k^{1/k}$ and $\tau=\nabla^2s+sg$. For [$k=1$](CapillaryLp/Radii.lean#L63), the equation and Lemma 3.1 bound $\sigma_1$. For $k\geq 2$, consider a maximum of $\sigma_1$. In the interior, [commuting the covariant derivatives](CapillaryLp/TraceLaplacian.lean#L66) yields, for every tangent vector $b$,

$$
\nabla^2\sigma_1(b,b)=(\Delta\tau)(b,b)-n\tau(b,b)+\sigma_1g(b,b).
$$

By concavity and the [lower bound for the trace of the linearization](CapillaryLp/TraceProduct.lean#L127), the [pointwise inequality](CapillaryLp/TraceLaplacian.lean#L198) at an [interior maximum](CapillaryLp/TraceLaplacian.lean#L272) implies

$$
\binom{n}{k}^{1/k}\sigma_1\leq nF-\Delta F.
$$

The proof [expands the spherical Laplacian](CapillaryLp/TraceSpherical.lean#L109) of $s^{(q-1)/k}\phi^{1/k}$ and [estimates the five terms](CapillaryLp/TraceInterior.lean#L18).

At a boundary maximum, [tangential differentiation of the Robin condition](CapillaryLp/RimSpherical.lean#L63) implies $\tau(a,\mu)=0$. For tangent vectors $a,b$ to the boundary, the [Codazzi identity](CapillaryLp/RimSpherical.lean#L38) and [a second differentiation](CapillaryLp/RimSpherical.lean#L148) yield

$$
(\nabla_\mu\tau)(a,b)=\cot\theta\bigl(\tau(\mu,\mu)g(a,b)-\tau(a,b)\bigr).
$$

In the [orthonormal eigenframe](CapillaryLp/AdaptedFrame.lean#L22) with first vector $\mu$, put $T=F^{\mu\mu}$, $r=\tau_{\mu\mu}$ and [$Z=\sum_i F^{ii}$](CapillaryLp/BoundaryMaximum.lean#L80). At a [boundary maximum](CapillaryLp/BoundaryMaximum.lean#L101), we have

$$
0\leq T\nabla_{\mu}\sigma_1\leq \cot\theta\bigl((n+1)F-T\sigma_1-Zr\bigr)+\nabla_{\mu}F.
$$

The [conormal derivative of the prescribed power](CapillaryLp/ConormalData.lean#L18) bounds $(n+1)F\cot\theta+\nabla_{\mu}F$ from above by a uniform constant $K$. By [Maclaurin’s inequality](CapillaryLp/TraceMinors.lean#L63) for the [minors omitting the conormal direction](CapillaryLp/ConormalMinor.lean#L59), we have

$$
0<c_1\leq \sigma_k\leq c_2rT+c_3T^{k/(k-1)}.
$$

Since $T> 0$, [division by $T$](CapillaryLp/ConormalMinor.lean#L114) and [substitution of the lower bound for $r$](CapillaryLp/ConormalMinor.lean#L128) yield

$$
0\leq T\nabla_{\mu}\sigma_1\leq
\frac{\cot\theta}{c_2}Z\left(-\frac{c_1}{T}+c_3T^{1/(k-1)}\right)+K.
$$

The lower bound $Z\geq \binom{n}{k}^{1/k}$ implies a [uniform positive lower bound for $T$](CapillaryLp/ConormalMinor.lean#L142) and an [upper bound for $\sigma_1$](CapillaryLp/ConormalData.lean#L146).

**Theorem 5.1.** The [Rayleigh minimum](CapillaryLp/RankSpectrum.lean#L50) equals the least eigenvalue of $\tau^{\sharp}[s]$. The [spherical viscosity inequality](CapillaryLp/RankCovariant.lean#L74) follows from the [reciprocal equation in affine coordinates](CapillaryLp/RankViscosity.lean#L109). The [strong minimum principle](CapillaryLp/RankStrict.lean#L57) and positivity at an interior minimum of $s$ imply strict convexity in the interior.

At a boundary point, choose an [orthonormal eigenframe](CapillaryLp/RankFrame.lean#L15) with first vector $\mu$. For $f=s^{(q-1)/k}\phi^{1/k}$, differentiating $F=f$ in the conormal direction and [summing the tangential terms](CapillaryLp/RankBoundary.lean#L110) yields

$$
F^{\mu\mu}\nabla_{\mu}\tau_{\mu\mu}
=\nabla_{\mu}f+\sum_{\alpha\geq 2}F^{\alpha\alpha}(\tau_{\alpha\alpha}-\tau_{\mu\mu})\cot\theta.
$$

If $\tau_{\mu\mu}=0$, then by [Euler’s identity](CapillaryLp/RankBoundary.lean#L131) and the [positivity of $F^{\mu\mu}$](CapillaryLp/RankTensor.lean#L117), we have

$$
\nabla_{\mu}\tau_{\mu\mu}=\frac{\nabla_{\mu}f+f\cot\theta}{F^{\mu\mu}}.
$$

By the Robin condition on $s$, the [logarithmic boundary condition](CapillaryLp/RankLog.lean#L134) takes the form

$$
\nabla_{\mu}\log f\geq -\cot\theta
\quad\Longleftrightarrow\quad
\nabla_{\mu}\log\phi\geq -(k+q-1)\cot\theta.
$$

By the [hypothesis on $\phi$](CapillaryLp/RankLog.lean#L151), the [conormal derivative of $\tau_{\mu\mu}$](CapillaryLp/RankRim.lean#L39) is nonnegative. For a [tangential null direction](CapillaryLp/RankRim.lean#L53), the same sign follows from the boundary identity for $\nabla_{\mu}\tau$. In either case, [parallel transport](CapillaryLp/RankRim.lean#L71) along the inward geodesic contradicts the [Hopf estimate](CapillaryLp/RankGeodesic.lean#L97). In §6, [strict convexity](CapillaryLp/WeakPower.lean#L33) follows from [Theorem 5.1](CapillaryLp/FullRank.lean#L59) applied to $\psi_q$.

## Section 6 · Existence, linearization and uniqueness

**Lemma 6.1, p. 25.** The proof of [`DiskSpace.lemma_6_1_start`](CapillaryLp/FrechetResult.lean#L59) constructs the initial solution and proves the isomorphism for $m\in\{2,4\}$ and $0<\alpha<1$. In [`DiskSpace.FrechetIso`](CapillaryLp/FrechetSystem.lean#L33), the derivative is a continuous linear equivalence onto the product of the even interior and boundary spaces of orders $m-2$ and $m-1$. The [interior spaces](CapillaryLp/ClosedSpaces.lean) are closed spaces of even Hölder functions on the disk. The [boundary space](CapillaryLp/BoundarySpace.lean) consists of traces, with the quotient norm. The [intrinsic linearization](CapillaryLp/InitialSphere.lean#L64) has interior part $a^{ij}\nabla^2_{ij}v+\operatorname{tr}(a)v$, where $a^{ij}=\sigma_k^{ij}(\tau^\sharp[s_1])$. The boundary part is $-Mv$, where $Mv=\nabla_{-\mu}v+\cot\theta\,v$.

For $m=2$, [stereographic projection](CapillaryLp/RobinFredholm.lean#L63) transports the full pair $(L,-M)$ to the disk $B_{\tan(\theta/2)}(0)$. The [interior operator](CapillaryLp/LLNInitial.lean#L21) includes the first and zeroth order terms from the change of coordinates. The [coefficient of the inward normal derivative](CapillaryLp/StereoRobinSpace.lean#L18) in $M$ is $1/(1+\cos\theta)$. This coefficient determines the factor in the [even extension of arbitrary boundary data](CapillaryLp/StereoLift.lean#L59).

The [shifted interior and boundary operators](CapillaryLp/RobinReflection.lean#L16) commute with reflection. By [uniqueness](CapillaryLp/RobinReflection.lean#L43), reflection preserves the [solution for even data](CapillaryLp/RobinReflection.lean#L71). Thus the [shifted isomorphism](CapillaryLp/RobinPair.lean#L119) acts on the full even space of order two. In spherical coordinates, the shift subtracts $(k/2)\sigma_k(\tau^{\sharp}[s_1])v/s_1$ from $Lv$ and leaves $-Mv$ unchanged. The [compactness of the zeroth order term](CapillaryLp/RobinPair.lean#L44) implies that the full pair is [Fredholm of index zero](CapillaryLp/RobinFredholm.lean#L74). The [triviality of the kernel](CapillaryLp/RobinPair.lean#L78) implies [invertibility](CapillaryLp/RobinFredholm.lean#L102).

For $m=4$, the [solution at order two](CapillaryLp/RobinRegularity.lean#L27) belongs to $C^{4,\alpha}$ by [boundary regularity](CapillaryLp/RobinRegularity.lean#L65). The proof of the initial index uses [Lemma 6.1](CapillaryLp/RobinRegularity.lean#L93) at [$q=1$](CapillaryLp/LLNInitial.lean#L31).

### The degree argument on p. 24

The proof of [`theorem_1_1_by_lln17`](CapillaryLp/LLNCap.lean#L76) follows [Section 6 of v3](https://arxiv.org/pdf/2512.15464v3#page=24). Fix $0<\alpha<1$. For $1\leq q\leq p$, put

$$
\psi_q=\phi^{(q+k-1)/(p+k-1)},\qquad
E_q(s)=\bigl(\sigma_k(\tau^\sharp[s])-s^{q-1}\psi_q,\ \nabla_\mu s-\cot\theta\,s\bigr).
$$

For $a=(q+k-1)/(p+k-1)$, the [bounds along the path](CapillaryLp/WeakPower.lean#L96) are $\phi_0\leq\phi_0^a\leq\psi_q\leq\phi_1^a\leq\phi_1$, with $0<\phi_0<1<\phi_1$. At $q=1$, the [initial problem](CapillaryLp/WeakPower.lean#L80) has datum $\phi^{k/(p+k-1)}$.

The [a priori estimates](CapillaryLp/AdmissibleDomain.lean#L358) determine $C,c_0,\delta_0>0$. For $R>C$, the [open set](CapillaryLp/AdmissibleDomain.lean#L124) $\mathcal O$ consists of the even $C^{4,\alpha}$ functions satisfying

$$
\|s\|_{C^{4,\alpha}}<R,\qquad
2s>c_0,\qquad \tau^\sharp[s]>0,\qquad
\sigma_k(\tau^\sharp[s])>\delta_0.
$$

Every zero of $E_q$ in $\overline{\mathcal O}$ [belongs](CapillaryLp/AdmissibleDomain.lean#L375) to $\mathcal O$. The Robin condition is part of $E_q$ and imposes no restriction on the domain of the degree.

**The operators of Li, Liu and Nguyen.** In the [stereographic chart](CapillaryLp/LLNChart.lean), $z=x/(1+w(x))$ and $\Omega=B_{\tan(\theta/2)}(0)$. Write $\nu$ for the outward unit normal to $\partial\Omega$ and $\Delta_{\partial\Omega}$ for its Laplace–Beltrami operator. Under the [change of coordinates on the Hölder spaces](CapillaryLp/LLNPull.lean), the [boundary equation](CapillaryLp/LLNPull.lean#L198) becomes $\beta\cdot Ds-\cot\theta\,s=0$, where

$$
\beta(z)=\frac{z}{\sin\theta},\qquad
\beta\cdot\nu=\frac{1}{1+\cos\theta}>0.
$$

Let $A_s$ denote the [derivative of the interior operator with respect to the Hessian](CapillaryLp/LLNPrincipal.lean#L102). Both $A_s$ and $\beta$ are independent of $q$, since $q$ occurs only in the zeroth order term. Write $P_s=P_{q,s}$. The [definitions](CapillaryLp/LLNFormula.lean#L39) follow [LLN17, (3.1), (3.2) and (3.8)](https://sites.math.rutgers.edu/~yyli/2015b.pdf#page=4). The last two components in each formula are restricted to $\partial\Omega$.

$$
\begin{aligned}
J(f,g)&=\bigl(\Delta f,\ \partial_\nu f+f,\ \Delta_{\partial\Omega}g-g\bigr),\\
(P_s v)_1&=\sum_{i,j}A_s^{ij}\bigl(\partial_{ij}\Delta v-N\partial_{ij}v\bigr),\\
(P_s v)_2&=\sum_{i,j}A_s^{ij}\partial_\nu(\partial_{ij}v),\\
(P_s v)_3&=\sum_i\beta_i\Delta_{\partial\Omega}(\partial_i v)-N\beta\cdot Dv-Nv.
\end{aligned}
$$

For even $s$, both operators [commute with reflection](CapillaryLp/LLNFormulaParity.lean#L87) under $z\mapsto-z$. The proofs for the [Robin problem](CapillaryLp/LLNRobin.lean#L53) and the [equation on the sphere](CapillaryLp/LLNSphere.lean#L80) establish that $J$ [is an isomorphism](CapillaryLp/LLNSectionSix.lean#L28) on the even spaces.

**One shift for the whole family.** The proof of [`DiskSpace.LLN.uniform_iso`](CapillaryLp/LLNUniform.lean#L35) establishes the case of [LLN17, Theorem 2](https://sites.math.rutgers.edu/~yyli/2015b.pdf#page=5) needed here. The domain is a ball, the coefficients are even and uniformly elliptic with a uniform $C^{2,\alpha}$ bound, and the oblique field is $z\mapsto dz$ for a fixed $d>0$. The proof uses the [maximum principle and Hölder estimates](CapillaryLp/LLNKernel.lean) to prove injectivity for every sufficiently large $N$. The [second order problem](CapillaryLp/LLNFourthIso.lean#L42) with data

$$
B_s v=\left(\sum_{i,j} A_s^{ij}\partial_{ij}v,\ \beta\cdot Dv+v\right)
$$

is invertible by continuity. Since $JB_s-P_s$ [is compact](CapillaryLp/LLNComparison.lean#L96), the [Fredholm alternative](CapillaryLp/LLNFredholm.lean#L17) implies surjectivity of $P_s$. This proves the required isomorphism directly for the capillary problem. The [common shift](CapillaryLp/LLNUniform.lean#L43) also works on the [compact closure of the coefficient family](CapillaryLp/LLNCoefficient.lean#L141) in $C^{1,\alpha}$. By [continuity of inversion](CapillaryLp/LLNCommon.lean), the family of inverses is relatively compact in operator norm.

**Compactness and degree.** On $[1,p]\times\overline{\mathcal O}$, [define](CapillaryLp/LLNReduction.lean#L19)

$$
K(q,s)=P_s^{-1}\bigl(JE_q(s)-P_s s\bigr),\qquad
\Phi_q(s)=s+K(q,s)=P_s^{-1}JE_q(s).
$$

In $JE_q(s)-P_s s$ the fourth derivatives cancel in the interior and the third derivatives cancel in both boundary components. The [first two components](CapillaryLp/LLNInterior.lean#L58), the [last boundary component](CapillaryLp/LLNFormulaUniform.lean#L46) and the [power term](CapillaryLp/LLNPower.lean#L25) are treated separately. The [compactness proof](CapillaryLp/LLNCompact.lean#L77) combines these estimates with relative compactness of the inverses. Thus $K$ is [jointly continuous](CapillaryLp/LLNReduction.lean#L56) with relatively compact image. The degree of $\Phi_q$ at zero is the fixed point index of $-K(q,\cdot)$.

Let $s_1$ be the unique even solution at $q=1$. Since $E_1(s_1)=0$, [differentiation](CapillaryLp/LLNReduction.lean#L66) at $s_1$ yields

$$
D_s\Phi_1(s_1)=P_{s_1}^{-1}J D_sE_1(s_1).
$$

Continuity of $s\mapsto P_s^{-1}$ suffices for this identity. By the [isomorphism in Lemma 6.1](CapillaryLp/LLNInitial.lean#L31), the right hand side is invertible. The [linear index calculation](CapillaryLp/LLNSign.lean#L272) uses a product homotopy with the inverse. The product of the two indices equals $1$, and both indices are integers. By [excision](CapillaryLp/LLNDegree.lean#L27) and [homotopy invariance](CapillaryLp/LLNIndex.lean#L79),

$$
d(q)=\deg_{\mathrm{LS}}(\Phi_q,\mathcal O,0)=d(1)\in\{-1,1\}
\qquad (1\leq q\leq p).
$$

In particular, $E_p$ has a zero in $\mathcal O$. The fields of [`LLN.Computation`](CapillaryLp/LLNComputation.lean#L15) record all these conclusions for the same shift. The proof of [`DiskSpace.section_6_lln`](CapillaryLp/LLNCap.lean#L39) uses continuity to construct $s_1$. The [degree argument](CapillaryLp/LLNCap.lean#L26) from $s_1$ assumes existence only at $q=1$.

### Further proofs of existence

**Continuity.** The [alternative proof of Theorem 1.1](CapillaryLp/OnCap.lean#L84) uses continuity throughout. The proof of [`existence`](CapillaryLp/Existence.lean#L19) proceeds by continuity from the model cap. For $0\leq t\leq 1$, the [interpolation](CapillaryLp/Interpolation.lean) is

$$
q(t)=1+t(p-1),\quad
b_t=(1-t)\binom{n}{k}^{-1/k}+tb,\quad
\phi_t=b_t^{-(q(t)+k-1)}.
$$

The implicit function theorem on the even $C^{2,\alpha}$ space with homogeneous Robin data proves [`DiskSpace.Continuation.local_exists`](CapillaryLp/PathOpen.lean#L21). The uniform estimate in [`DataPath.holder`](CapillaryLp/PathHolder.lean#L78) permits passage to a limit. By [`DiskSpace.Level.solution`](CapillaryLp/Regularity.lean#L48), the limit is smooth and strictly convex. The set of parameters for which a solution exists is closed by [`DiskSpace.Continuation.closed`](CapillaryLp/PathClosed.lean#L52).

**The family in the paper.** For $\psi_q=\phi^{(q+k-1)/(p+k-1)}$, the declaration [`section_6`](CapillaryLp/EndpointResult.lean#L39) proves existence and uniqueness on the entire interval $[1,p]$. For any positive even $C^4$ solution with $\tau[s]\geq 0$, [`WeakSupport.smooth_rep`](CapillaryLp/WeakPower.lean#L65) constructs a smooth representative by [`DiskSpace.Level.solution`](CapillaryLp/Regularity.lean#L48). The bounds in [`section_6_estimates`](CapillaryLp/WeakPower.lean#L120) are uniform in $q$.

The bounded open set is [`DiskSpace.Operators.domain`](CapillaryLp/AdmissibleDomain.lean#L124). The declarations [`DiskSpace.Operators.uniform_elliptic`](CapillaryLp/AdmissibleDomain.lean#L678) and [`DiskSpace.Operators.Margin.boundary`](CapillaryLp/AdmissibleDomain.lean#L381) prove uniform ellipticity on the closure and exclude boundary zeros. The proof of [`DiskSpace.section_6_system`](CapillaryLp/PowerEquation.lean#L765) treats the nonlinear map on even $C^{4,\alpha}$ functions. Its unique zero at each exponent lies in the open set and has invertible linearization. The map from the exponent to the support function is smooth by [`DiskSpace.section_6_fourth`](CapillaryLp/PowerEquation.lean#L779).

**Degree in the affine chart.** The proof of [`theorem_1_1_by_degree`](CapillaryLp/DegreeContinuation.lean#L567) starts with the solution at $q=1$. The argument in [`DiskSpace.Frozen.continuation`](CapillaryLp/DegreeContinuation.lean#L516) then uses this solution and the uniform estimates to continue to $q=p$. The degree is computed for the following reduction of the boundary problem.

Write $F(q,s)$ for the interior equation and $Bs$ for the homogeneous Robin condition, both in [`DiskSpace.FamilySystem.equation`](CapillaryLp/PowerEquation.lean#L115). Let $s_1$ be the initial solution and $D=D_sF(1,s_1)$. By [`start_exists`](CapillaryLp/DegreeContinuation.lean#L89), the map $T=(D,B)$ is an isomorphism. Write $S y=T^{-1}(y,0)$.

In the affine chart let $R=\tan\theta$, $u=ws$ and $\Sigma(u)=\sigma_k(\tau^\sharp[s])$. Write $L_u=D\Sigma(u)$ and let $a_u(x)$ be the coefficient matrix of $L_u$. For $d=1/2$, the [shifted operator](CapillaryLp/FrozenOperator.lean#L721) on even $C^{2,\alpha}$ functions is

$$
P_u y=\left(
L_u y-d\frac{\Sigma(u)}{u}y,\;
\left.\langle a_u(x)x,x\rangle\big(Dy(x)[x]-y(x)\big)\right|_{\|x\|=R}
\right).
$$

For $s\in\overline{\mathcal O}$ with $Bs=0$, the [inverse](CapillaryLp/FrozenOperator.lean#L981) exists, and the [family of inverses](CapillaryLp/FrozenOperator.lean#L1246) is relatively compact in operator norm. Put $u_1=ws_1$. On this subspace the [fixed point map](CapillaryLp/IndexDerivative.lean) is

$$
A(q,s)=S\left(Ds-P_u^{-1}P_{u_1}F(q,s)\right).
$$

In $P_u(Ds)-P_{u_1}\Sigma(u)$ the fourth derivatives cancel in the [interior](CapillaryLp/JetIdentities.lean#L259) and the third normal derivative cancels on the [boundary](CapillaryLp/JetIdentities.lean#L540). These identities and the [compactness of the power term](CapillaryLp/DegreeContinuation.lean#L6) imply [relative compactness of the image](CapillaryLp/DegreeContinuation.lean#L281) of $A$.

The [extension](CapillaryLp/IndexReduction.lean) to the full space takes values in $\ker B$. On $[1,p]\times\overline{\mathcal O}$ we have $A(q,s)=s$ if and only if $F(q,s)=0$ and $Bs=0$. Since $D_sA(1,s_1)=0$, the derivative of $I-A(1,\cdot)$ at $s_1$ is the identity. By [excision](CapillaryLp/IndexInitial.lean) and [homotopy invariance](CapillaryLp/IndexHomotopy.lean),

$$
\deg_{\mathrm{LS}}(I-A(q,\cdot),\mathcal O,0)=1,\qquad 1\leq q\leq p.
$$

This is the normalization in [`DiskSpace.section_6_degree`](CapillaryLp/DegreeContinuation.lean#L533). The value $+1$ refers to the normalization by $T$.

### Uniqueness

The [mixed volume identity](CapillaryLp/KeyInequalities.lean#L70) uses the factor $(n+1)\binom{n}{k}$ from Definition 2.3. For two even solutions, put $I_j=\int_{\mathcal C_\theta}s_j^p\phi$ for $j=1,2$. The [Alexandrov–Fenchel inequality](CapillaryLp/KeyInequalities.lean#L99) and [Hölder’s inequality on the cap](CapillaryLp/KeyInequalities.lean#L142) imply

$$
I_1^{k/(k+1)} I_2^{1/(k+1)}
\leq \int_{\mathcal C_\theta} s_2s_1^{p-1}\phi
\leq I_2^{1/p} I_1^{(p-1)/p}.
$$

Since [$(p-k-1)/(p(k+1))<0$](CapillaryLp/HolderComparison.lean#L63), we obtain $I_1\leq I_2$. [Interchanging the solutions](CapillaryLp/IntegralUnique.lean#L55) yields $I_1=I_2$. Equality holds in the Alexandrov–Fenchel inequality. By [the equality case and evenness](CapillaryLp/AFEven.lean#L51), $s_2=c s_1$ for some $c>0$. The equation implies $c^k=c^{p-1}$, and [$p<k+1$ implies $c=1$](CapillaryLp/AFUnique.lean#L49). This proves [uniqueness in Theorem 1.1](CapillaryLp/AFUnique.lean#L83).

The [endpoint proof](CapillaryLp/EndpointUnique.lean#L50) applies at $p=1$. The separate proof of [`Wide.prescribed_unique`](CapillaryLp/IntegralUnique.lean#L70) uses equality in Young’s inequality for positive support functions without assuming evenness.
