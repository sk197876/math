# The cube decomposition at exponent one

The Rocq proof derives the decomposition on a starting cube from Giusti 2.10. Countable additivity for Lebesgue measure and for the measure with density $f$ gives the volume bound for the union. For the input to the Newtonian Hessian estimate, $f$ vanishes outside a bounded cube. One larger starting cube of dyadic side suffices for that case. The blueprint treats general summable functions by tiling the entire space with starting cubes.

[Source](../theories/CubeDecomposition.v) · [Blueprint](../blueprint/cz_blueprint.tex)

## Finite measures at a fixed scale

For [Lemma 2.4](../../OpenAI2026aer/blueprint/local_potential.tex)
the datum can be a finite measure. We regularise the kernel at a
scale $h>0$. The following variant of Chapter I, Lemma 1 works with
the measure itself.

Let $\mu$ have compact support and let $t>0$. At each point $a$ of
the support decrease the radius through the numbers $8^j h$ until
$\mu(B(a,r))>t r^m$ or $r=h$. The preceding radius satisfies
$\mu(B(a,8r))\le t(8r)^m$. Select disjoint closed balls by Federer
2.8.4 and 2.8.5. Their fivefold enlargements cover the support.
Since the centres are $h$-separated, compactness makes this family
finite.

Only the balls with $r>h$ enter the exceptional set. The sum of
the volumes of their sixteenfold enlargements is bounded by
$\omega_m 16^m\mu(\mathbf R^m)/t$. For $r=h$ the cancellation
estimate will use the smooth kernel also near the centre.

[Stopping radii](../theories/StoppingRadii.v) ·
[Cover and exceptional set](../theories/StoppingCover.v)

Assign each point of the compact set $K$ to the first fivefold
ball that contains it. For each centre $a_i$ this gives a Borel
set $A_i$. Write $Q_i=B(a_i,r_i)$, $w_i=\mu(A_i)$ and
$c_i=w_i/\mathscr L^m(Q_i)$. Then
\[
  0\le c_i\le 8^m t/\omega_m,\qquad
  f=\sum_i c_i\mathbf 1_{Q_i},\qquad
  \int f=\mu(K),\qquad
  \int f^2\le (8^m t/\omega_m)\mu(K).
\]
Indeed, disjointness of the $Q_i$ gives
$f^2=\sum_i c_i^2\mathbf 1_{Q_i}$. It also follows that
$\mu\llcorner A_i-c_i\mathscr L^m\llcorner Q_i$ has total mass zero.

[Partition](../theories/StoppingPartition.v) ·
[Cell masses](../theories/StoppingCells.v) ·
[Density](../theories/GoodDensity.v)

## Weak estimate for a regularised kernel

[The estimate](../theories/FiniteMeasureWeak.v) holds on any bounded
observation set for a kernel $k$ satisfying two bounds. The square
of its $L^2$ operator norm on finite sums of nonnegative multiples
of ball indicators is at most $P$. Moreover,
\[
  |k(x,y)-k(x,a)|(r+|x-a|)^{m+1}\le Cr
\]
for $|y-a|\le5r$, $r\ge h$ and either $r=h$ or $|x-a|>16r$.
The conclusion is
\[
  t\mathscr L^m\{x:\big|\textstyle\int_K k(x,y)\,d\mu(y)\big|>t\}
  \le \big(\omega_m16^m+2P8^m/\omega_m+
       4C\omega_m(1+2^{m+1})\big)\mu(\mathbf R^m),
\]
where the set on the left is restricted to the observation set.

Subtract the centre value on each cell and its reference ball.
Integrate the resulting bound by summing on concentric balls.
The innermost ball is included. This gives a majorant $H$ for
the difference of the two operators away from the exceptional
set. If $G$ is the operator applied to the good density, Chebyshev's
inequality for $2(G^2/t+H)$ gives the assertion.

[Cancellation](../theories/CellCancellation.v) ·
[Radial integral](../theories/CancellationTail.v) ·
[Majorant](../theories/BadEstimate.v) ·
[Superlevel estimate](../theories/WeakMajorant.v)

## Homogeneous kernels outside the unit ball

Suppose $k$ is of class one and agrees outside the unit ball
with a kernel homogeneous of degree $-m$. For $0<h\le1$ put
$k_h(x)=h^{-m}k(x/h)-k(x)$. Then $k_h$ vanishes outside the
unit ball. On the ball of radius two the derivative of $k$ is
bounded. Outside that ball use homogeneity to transfer the
derivative estimate from the sphere of radius two. Dilation yields
\[
  \|\mathrm D k_h(x)\|(h+|x|)^{m+1}\le C
\]
with $C$ independent of $h$. The mean value inequality gives
the oscillation bound above for $k_h(x-y)$.

[Derivative estimate](../theories/ExteriorKernel.v) ·
[Dilation](../theories/KernelDilation.v) ·
[Oscillation](../theories/KernelOscillation.v) ·
[Uniform weak estimate](../theories/RegularisedWeak.v)

## The square integral estimate for a symmetric differential

In the application the kernel is an entry of a symmetric matrix
$A_{ij}=\partial_i F_j$ with $F$ smooth and compactly supported.
Let $q\ge0$ be smooth with compact support, $|\operatorname{tr} A|\le q$
and $\int q=b>0$. For a finite positive linear combination $f$ of
characteristic functions of balls, differentiation gives
$\partial_i(F_j*f)=A_{ij}*f$. Two integrations by parts and symmetry
give
\[
  \sum_{i,j}\int (A_{ij}*f)^2=\int ((\operatorname{tr} A)*f)^2.
\]
At each point apply the integral Cauchy inequality with weight
$q(x-y)$. Integration in $x$ and Fubini's theorem bound the right
hand side by $b^2\int f^2$. Thus one can take $P=b^2$ for every
entry. This proves the estimate for the inputs used in the stopping
argument without recourse to Fourier inversion.

[Symmetric differential](../theories/SymmetricEnergy.v) ·
[Convolution](../theories/ConvolutionEnergy.v) ·
[Fubini](../theories/ConvolutionFubini.v) ·
[Young's inequality](../theories/YoungConvolution.v) ·
[Square integral estimate](../theories/MatrixSquare.v)

## The regularised Newtonian field

Let $g$ be the nonincreasing smooth cutoff of Federer 3.1.11,
p. 223, equal to one on $(-\infty,0]$ and zero on $[1,\infty)$.
For $x\in\mathbf R^m$ put
\[
  t=|x|^2,\qquad T=t+g(t),\qquad G_j(x)=x_j T^{-m/2}.
\]
Since $T>0$, the field is smooth at the origin as well. Write
$A_{ij}=\partial_iG_j$. Direct differentiation gives
\[
  A_{ij}=\delta_{ij}T^{-m/2}
    -m x_i x_j T^{-m/2-1}(1+g'(t)),\qquad
  \eta=\operatorname{div} G=mT^{-m/2-1}(g(t)-t g'(t)).
\]
Thus $\eta\ge0$, $\eta(0)=m$ and $\eta$ vanishes for $|x|>1$.
Consequently $a=\int\eta>0$ for $m>0$.

For $0<h\le1$ let
\[
  W_h(x)=h^{1-m}G(x/h)-G(x),\qquad
  \eta_h(x)=h^{-m}\eta(x/h).
\]
Outside the unit ball $G(x)=x/|x|^m$. In particular $W_h$ has
compact support. Its divergence is $\eta_h-\eta$ and has integral
zero. We infer that $\int\eta_h=a$. The majorant $\eta_h+\eta$
in the square integral estimate gives $P=4a^2$ for the entries of
$\mathrm D W_h$. Applying the weak estimate above and summing the
constants over the finitely many ordered pairs gives a common
constant, independent of $h$, for all the entries.

[Radial profile](../theories/RadialDenominator.v) ·
[Differential](../theories/NewtonianDifferential.v) ·
[Trace](../theories/NewtonianTrace.v) ·
[Mass](../theories/NewtonianMass.v) ·
[Uniform weak estimate](../theories/NewtonianWeak.v)
