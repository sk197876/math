# Rocq formulation and proof choices

- Theorem 1.1 takes Allard's local integral varifold on the Grassmann bundle over the open set `U`. Its stationarity hypothesis is zero total first variation on `U`. The ambient dimension exceeds the positive varifold dimension.
- A regular point lies on the smooth submanifold in its open neighbourhood. Minimality is expressed by the vanishing trace of Allard's second fundamental form in an orthonormal tangent frame. The trace condition agrees with Allard's mean-curvature predicate by 2.5(2)–(3). The statement uses equality of the measures on every subset of the Grassmann bundle over the neighbourhood.
- For Lemma 2.1(3) the argument of the smooth cutoff is the squared distance divided by the squared radius. Its primitive gives the weak test, including the differential at the centre. The proof differentiates with respect to the inverse squared radius. Uniform continuity of the derivative of the cutoff on a compact interval gives a uniform estimate for the remainder. One compactly supported multiple of the function bounds the integrated error at all smaller radii. To obtain the lower bound we use a positive constant below the value at the centre and the mass estimate for an open ball.
- Lemma 2.2 holds for a reference surface of class three. The second derivative of an extension of the tangent projector is symmetric. Taking its normal component after differentiating the formula for the second fundamental form gives the Codazzi identity. The proof of the mixed term differentiates the tangency of the lift at the projected point. These calculations avoid third derivatives of charts.
- In the integral of the divergence on the base, the differential of the forward chart inverts the differential of the parametrisation on the tangent space. Allard 2.4(1) gives the derivative of the Jacobian. The Euclidean integral in the chart uses Simon (1983), §7, pp. 43, 46. Induction on a finite cover of the support splits the field using one smooth cutoff at a time.
- The compact set in Lemma 2.2 may be any compact subset of the surface containing the relative support of the field. The signed functionals in the statement are specified by their finite integrals. The coefficient of the reference measure may be any real number, since the integral of the divergence on the base vanishes.
- In Lemma 2.3 the two projections restricted to the opposite planes are adjoints. Their exterior powers have the same norm by Federer 1.7.6. The proof computes the Jacobian on the horizontal eigenframe and uses multiplicativity through the horizontal space. Only the determinant of the identity minus the shape operator occurs in the denominator. The bound on its quadratic remainder follows by induction on the number of factors, using also the bound on the first order error at the preceding step.
- For Lemma 2.3(3) the proof applies Federer 3.2.20 to the sheets in Allard's representation on the disjoint pieces of an exhaustion. It first counts every preimage on each sheet with the coefficient of the sheet. At almost every point of each sheet the density is the sum of the coefficients of the sheets through the point and the tangent planes agree. The image of the exceptional set is null by local Lipschitz continuity. The image of the set where the Jacobian vanishes is null by Federer 3.2.22(3). Hence the sum over the sheets agrees almost everywhere on the base with the count in the blueprint. The proof of finiteness exhausts the image by compact sets.
- The final comparison of null sets uses Federer 2.10.19(3) on compact restrictions of the weight measure. The blueprint proves the same comparison by selecting disjoint balls using 2.8.4.
- The proof of the tangent limit in §7 first restricts the varifold to a compact neighbourhood of the point. At each point of the support of a tangent varifold, the lower limit inequality for open balls places its direction in the approximate tangent cone. Allard 4.12(2) gives stationarity of the tangent. The linear case of Allard 4.6(2)–(3) and the mass formula of 3.4(2) identify it on the whole Grassmann bundle. Compactness gives convergence of the dilations. This replaces the comparison with tangent graphs in the last paragraph of the blueprint.
- The typical-point assertions use the metric density strata. They agree up to a set of zero weight with the sets defined by the integer multiplicity. The support estimate uses the cone argument in Kolasiński, Lemma 9.6, (11)–(12). The estimates hold in the original coordinates and before dilation. At any sufficiently small scale `r` the cylinder lies in the open set and the projected defect bound holds for every `0 < s ≤ r`.
- For the volume estimate in Proposition 7.3 take a point of the region of influence in the ball of radius `r`. Choose a failed ball of radius `ℓ` containing the point. The closed ball about the point of radius `2ℓ` contains that failed ball and lies in the ball of radius `2r` if `r` is small enough. Apply Federer 2.8.4–2.8.5 to these closed balls. The lower bound for the projected defect loses the factor `2^m`. The advantage is that the centres of the covering balls now exhaust the set whose volume we estimate.
- For Proposition 7.4 contract the base point radially by the fraction `4uℓ/r` in normal coordinates, where `uℓ` is the radius of the inward ball. The depth at each point of this ball is at least `uℓ` and at least half the depth at each point of the original cell of diameter at most `uℓ`. For the lower bound on the height take the integer exponent `2 + m + (p − 1)` allowed in the proposition.
- For the weighted curvature estimate choose the order in Proposition 7.3 at least `max(6, m)`. Thus the exponent `h` of the height scale satisfies `h ≥ m + 4`. At each witness the square of the curvature bound is at most a constant times `ℓ^(2h + m)`. The integral of the squared displacement on the inward ball supplies this power and the radial weight at the original point. Integrating the resulting pointwise bound costs at most the mass of a fixed compact part of the tube. This replaces the summation over cells and dyadic scales.
- For Corollary 7.5 the normal test with a local extension of the mean curvature proves minimality at points of the support before the multiplicity is known. In coordinates the pushforward of the weight divided by the volume factor has zero distributional derivatives. Apply Allard 4.6(3) to this measure on a connected parameter neighbourhood and then use the area formula. The local constant is a positive integer by the unit density of the patch at almost every point and Allard 3.5(1)(c). This argument does not require the tangent limit at the centre.
- Class two suffices for the constancy of the weight. Apply Federer 3.1.19(5) and use Menne (2012), 2.6, for the vertical variations of the graph. The derivative vanishes at the centre of the orthogonal chart. On a smaller ball the graph satisfies the equation for the modified area integrand of Kolasiński, Lemma 7.4. The interior conclusion of Federer 5.2.15(7) gives smoothness. The normal test, which requires class three, now applies on the smooth patch. This proves Corollary 7.5 under the weaker differentiability hypothesis.
- The identity `r²ψ = 2p r²φ + ρ²ψ` gives the second weight comparison of §8 on the whole ball. Multiply it by `1 − h`. Bound this factor by the tilt in the first term and by four times the radial defect in the second. In the notation of the blueprint the resulting upper bound for the second moment with weight ψ is `H + δ²(2p E + 4R)`.
- In Lemma 8.1 take `β = 1/8` and `α = 1/4`. The bound for the local density has exponent `3/2`. Given the exponent `J` in the lower height estimate, take `κ = 1/(8(2J + 4))` in Theorem 3.1. The proof uses the first power of the logarithm in (3.2) with `ε = 1/40`. It keeps the multiplier norm on the entire error and uses the signed estimate only with multiplier one.
- On the thin part of Lemma 8.1 the identity for the two weights gives `r² φ_thin ≤ 16 σ² ρ² ψ`. The parallelogram identity on the complement of the varifold plane gives the radial stress bound. For the lift use the lower order estimate from Lemma 8.2 before integration. Thus the integral of the reference weight controls the curvature terms for the thin part and the bulk.
- In the calculation of the normal flux in Lemma 8.2 the proof applies Cauchy–Schwarz to three integrable functions. The square of the middle function is at most the product of the other two almost everywhere. Positivity of the integral of the corresponding quadratic polynomial gives the bound, including the case of zero height.
- The radial test uses an extension of the squared base distance of class one. Its differential is evaluated only on vectors tangent to the reference surface. On the central fibre we set the radial direction equal to zero. The normal frequency inequality retains the curvature constant `C` in Proposition 7.4 and the bound `k` for the second fundamental form. The coefficient of `r²` is `(1 + 2m k²)(1 + C)`.
- In the horizontal identity of Lemma 8.2 the lift error and the pairing of the tilt with the deviation of the covariant derivative from the identity are estimated together. Apply Young's inequality pointwise to the height and the product of the square root of the tilt with the length of the radial field. The latter square is at most `r² e`. The bound on the derivative of the signed mass uses the first inequality of Lemma 8.1 only for the divergence multiplier. Its norm enters both constants of that estimate.
- For the height test of Lemma 8.2 let `t` denote the squared base distance after projection, `W` half its ambient gradient and `q = |W|²`. Replace the radial field by `t W / (q + ε)`. This removes the need to cut out a neighbourhood of the central fibre. The derivative of the kernel gives the factor `q / (q + ε)`. Since `t ≤ 4q`, the error in this term is bounded before integration by `4ε |z|²` times the differentiated weight. For the trace use `|z| ≤ D √t` on the support. The error there is bounded by `(4(m + 2)D² + 4D) ε` times the weight ψ. Both bounds have finite integrals for each fixed radius and all `p ≥ 4`.
- For the two mass integrals in §8 restrict both measures to a fixed compact subset of the centre. For the height integral set the displacement equal to zero outside the inverse image of that set. Properness on the support gives summability. The kernels and their derivatives vanish where these restrictions change the integrands. This gives one pair of differentiable functions on the whole interval of small radii.
- In Proposition 8.3 the scalar argument uses two-sided derivatives at each sufficiently large inward time `s = −log r`. The paper allows locally absolutely continuous functions and almost everywhere derivative inequalities. The proof in Rocq uses the pointwise version for the polynomial weights. It bounds the common error directly by a constant times `exp(−α T / J)`, where `J` is the exponent in the lower bound for the relative height.
- In Proposition 8.4 adjoin the complement of the support of the varifold to the inverse image of the region of influence. Its mass in each inner ball remains unchanged. This gives pointwise vanishing of the restricted displacement off the enlarged set from the geometric assertion on the support.
- For the higher moment in Proposition 8.4 fix one entry of the configuration. The projection of the set of points matched to this entry contains the majority set. On the compact part of the support over the base ball the projection is Lipschitz. Federer 2.10.11 and 2.10.19(3) therefore give a lower bound for the weight of the matched set. The blueprint uses the area formula and bounds the sum of the squares of all entries at once. In Rocq the second moment bounds each entry separately. Where the height exceeds twice this bound, the distance to the list is at least half the height. On the rest of the tube the second moment suffices.
- In the moderate range the error bound gives `dP/ds ≤ P/(4s²)`. Comparing `(1 + 1/s)P` with a constant on each component gives the factor two in the upper bound. The lower bound for `T − log P` ensures that the comparison applies up to any first contact with this constant.
- The radial terms cancel in the derivative bound for `2P − log H`. This yields the height comparison directly. The radial integral estimate follows separately from Federer 2.9.19, pp. 164–165, applied to `2(P − Fs)` as a function of the radius. Here `F` is the constant in the integrated energy estimate. The proof bounds even the upper integral. The selected radii correspond to unit intervals in inward time with gaps of length one. A larger radial energy throughout such an interval would force the decrease of `P` to exceed twice its uniform bound.
- For the final comparison in Proposition 8.4 the proof applies Young's inequality to the square of the height divided by `H` and a constant. This is the scalar comparison in Federer's proof of Hölder's inequality, 2.4.14. A measurable level set suffices to bound the outer measure of the region of influence from below. The proof of vanishing on the support needs openness of the set of positive heights in the tube.
## A second proof of the last step of Proposition 8.4

Put `h = h_S` and let `z` denote the displacement from the centre. Take the exponent in the separation estimate at least `m + 4`, as in the proof of Proposition 7.4 above. On the selected radii the unweighted energy estimate bounds the integral of `|z|²` over the tube of radius `3r/4` by `C H(r) r^m`. The inward ball in the proof of Proposition 7.4 now gives `|h|² ≤ C H(r)` there where the ball fits.

Let `a` belong to the support over the base ball of radius `r/4`. The ambient ball about `a` of radius `r/16` lies over the ball of radius `3r/4`. Apply Lemma 2.1 to
`(1 + L |x − a|²)(|z|² + H(r))`
with `L` fixed and sufficiently large. In the trace of the Hessian the positive tilt term absorbs the mixed derivative. The remaining error is bounded by the term coming from the Laplacian of `L |x − a|²` on each plane. The mean-value inequality yields `|z(a)|² ≤ C H(r)`.

For each support point above the region of influence take a ball on the initial plane about its horizontal coordinate with radius half the value of the tent function there. The balls lie in the region of influence. Select a disjoint subfamily as in Federer 2.8.4. The Lipschitz bound on the graph and the displacement estimate place the points above each fivefold enlargement in an ambient ball of comparable radius. The uniform upper bound for the mass of ambient balls gives density zero for the projected mass of the region of influence. Consequently `H(r/4) / H(r)` tends to zero on the selected radii, contrary to Proposition 8.3.

This proof replaces the appeal to the configuration estimate and the scalar comparison on the inner ball. It still uses the two estimates of Lemma 8.1.

## The two scales in Lemma 2.4

For each signed measure we take two positive finite Borel regular measures
whose difference gives the action on tests. The sum of their masses is an
upper bound for the total variation. The Jordan parts give equality. The
measures on the open ball are understood to be extended by zero.

Write $\eta=\operatorname{div}G$ for the [regularised Newtonian
field](../../CalderonZygmund1952/docs/divergences.md) and
$W_h(x)=h^{1-m}G(x/h)-G(x)$ for $0<h\le1$. Then
$\operatorname{div}W_h=\eta_h-\eta$ with $\eta_h(x)=h^{-m}\eta(x/h)$.
For $|x|<2$ the support of $[y\mapsto W_h(x-y)]$ lies in the closed ball
of radius three. Testing the gradient equation with its components gives
\[
  (\eta_h*v)(x)-(\eta*v)(x)
  =\sum_{i,j}(\partial_i W_{h,j}*F_{ij})(x)
    +\sum_j(W_{h,j}*g_j)(x).
\]
Thus one may retain the regularisation at unit scale in place of
introducing the harmonic part of a potential. The positivity and mass
of the trace, the weak estimate and the integral bound for $W_h$ are
proved in the Calderón–Zygmund subproject.

Set $a=\int\eta$ and $H=\eta*v$. The gradient equation bounds the
oscillation of $H$ on the doubled ball by $C\epsilon$. Thus
$c=H(0)/a$ works at every scale. To identify the almost everywhere
limit, approximate the radial profile uniformly by a finite linear
combination of indicators of closed balls. At each point of finite
closed ball derivate the error after dilation is bounded by the
uniform error times the mass of the ball of radius $2h$ divided by
$h^m$. Applying Federer 2.9.5 and 2.9.7 to the two positive measures
gives $\eta_h*v\to av_0$ almost everywhere. Continuity from below
for the outer measure, Federer 2.1.5(1), gives the weak estimate at
each strict threshold.

For a test $\varphi$ put
\[
  (T_k\varphi)(y)=\int k(x-y)\varphi(x)\,dx .
\]
Then $\partial_i T_k\varphi=T_k\partial_i\varphi=-T_{\partial_i k}\varphi$.
Apply the gradient equation to $T_{W_{h,j}}\varphi$ and sum in $j$.
The bound for the integral of $|W_{h,j}|$ gives a bound for
$|v(T_\eta\varphi)-v(T_{\eta_h}\varphi)|$ using only $\varphi$ and
its first derivatives. The uniform convergence
$T_{\eta_h}\varphi\to a\varphi$ and the oscillation estimate for $H$
give the other conclusion with the same $c$. The second proof of
2.32 in the [blueprint](../blueprint/local_potential.tex) records
the argument.

## The count in Lemma 2.5

The proof of Lemma 2.5 in the preprint first applies Lemma 2.4 to
the projected mass divided by the volume factor $a$. In 2.34 of the
[blueprint](../blueprint/local_potential.tex) apply the area comparison
to $a^{-1}\partial_j\varphi$ before applying Lemma 2.4. The resulting
measure is $N\mathcal L^m$, with the count extended by zero.

The linear function taking $(\varphi,\partial_1\varphi,\ldots,
\partial_m\varphi)$ to $\int N\partial_j\varphi\,dx$ is bounded by
$E$ times the largest uniform norm of the entries. Extend it to the
product of the spaces of compact continuous functions using the sum
of the norms. By Federer (1969), 2.4.12, 2.5.5 and 2.5.13–14, the
restriction to each coordinate has two representing positive
measures, each of mass at most $E$. The cost in Lemma 2.4 is thus
at most $2m(m+1)E$. See [GradientData.v](../theories/GradientData.v).

The product $a\varphi$ need only be Lipschitz. Convolution on a
sufficiently small ball preserves the uniform and Lipschitz bounds.
The estimate of Lemma 2.4 on first derivatives therefore applies to
this product by uniform approximation. The proof uses the same
extension to the cutoff equal to one on the unit ball and decreasing
linearly to zero at radius $3/2$. For the mass estimate, test the
count minus the selected integer against this cutoff and add twice
the bound for its negative part. This gives the estimate for the
absolute difference. Taking the supremum on compact tests gives the
estimate for the Radon variation by (2.5).

In [ScalarMass.v](../theories/ScalarMass.v) the parametrisation
$\psi$ includes the change of length unit. On the ball of radius
four, [ScalarMetric.v](../theories/ScalarMetric.v) bounds the
differential of $\psi$ and its first derivatives in units of $s$.
The volume factor is $a=s^{-m}J\psi$. The hypotheses include bounds
for $a$, $1/a$ and $\mathrm Da$. Properness on the support gives
finite projected mass on each compact patch.

The three radii in working units are $1,2,4$. For the average
criterion a bound for the test and a uniform and Lipschitz bound
for its product with $a$ determine a further threshold. The test
can have either sign. The estimates on exceptional sets refer to
the extended count, including the fibres on which it is infinite.
For two successive charts undo the two volume normalisations
separately. Agreement follows if the sum of the exceptional volumes
is less than the volume of the overlap. See
[ScalarPropagation.v](../theories/ScalarPropagation.v).

## Matching the fibres in Lemma 2.7

The first proof in 2.38 of the [blueprint](../blueprint/local_config.tex)
uses the quantiles and the products of cutoffs of the preprint. The
second gives the proof in [FibreSelection.v](../theories/FibreSelection.v).
It uses a finite family of linear forms depending only on the normal
dimension and $Q$. For any two lists, one of these forms controls the
lengths of all $Q^2$ differences of entries of the two lists. The
permutation matching the projections in this direction also matches
the vectors.

For each projection and each rank take the supremum of the thresholds
at which the lower tail has small outer measure. The one-sided tests
bound the opposite tail above the supremum plus the transition width.
The centre in the weak estimate can depend on the test. Continuity
from below for arbitrary sets gives the bound at the limiting width,
including width zero. No choice of a measurable ordering is required.

## Weighted counts in Lemma 2.7

We first restrict the sheets to the inverse images of Borel sets of
values of the multiplier. Summing the area formula over the binary
digits gives [the weighted formula](../theories/WeightedFormula.v) for
multipliers with values in $[0,1]$. This suffices for the one-sided
tests. The test on the base may change sign.

In [the first variation](../theories/MultiplierVariation.v) let $b$
bound the sum of the tilt and the reference weight over the outer
ball, and let $B$ bound the mass there. Both bounds are in physical
units. For every $t>0$ the term containing the derivative of the
multiplier is bounded by
$$
2\sup |X|\, L\, (b/t+tB),
$$
where $X$ is the field on the surface and $L$ is the constant in
[the differential estimate](../theories/MultiplierLength.v). We
use $\sqrt e\le e/t+t$ in place of the Cauchy–Schwarz inequality
of the preprint. The estimate for $X$ contains one more power of
the radius than that for its tangential derivative. After division
by the volume scale take $t=\sqrt d$ for $d>0$. If $d=0$ let $t$
tend to zero in the estimate of each partial derivative against
a fixed test. [Lemma 2.4](../theories/LocalPotential.v) now applies
directly to the weighted count times Lebesgue measure.

## The majority assertion of Lemma 2.7

[ConfigurationMajority.v](../theories/ConfigurationMajority.v) takes
the scalar selection of Lemma 2.5 on a chart with parameter balls
of radii $1,2,4$. The parametrisation includes the physical radius
$s$. We give the bound for $s^{-m}$ times the projected mass on the
outer ball as a separate hypothesis. The frame in
[HeightCoordinates.v](../theories/HeightCoordinates.v) is written
as a field of linear maps on a neighbourhood of the surface.
Its values along the surface are the transposes of the normal
frames in the blueprint. Only the derivative in tangent directions
enters the estimate.

The proof selects a fibre on the inner ball. We use the sum of
the exceptional volumes for the scalar count and for the matching
on the remaining fibres. The bound is strict relative to the whole
ball even when the prescribed proportion is large. The
[matching on overlaps](../theories/ConfigurationFibre.v) applies
to any two configurations satisfying the majority bound. It
allows different enumerations of the common fibre.

## The vertical boundary in Lemma 2.7

Consider an open set $O$ which may meet the boundary of the tube
$U$. Suppose that the part of $U\cap\operatorname{spt}\mu$ in $O$
is contained in a compact subset $D$ of $U$. In
[VerticalExtension.v](../theories/VerticalExtension.v) we choose
a compact subset $C$ of $U$ whose interior contains $D$. We take
the part of the varifold over $C$, regarded as a varifold in the
ambient space, and restrict it to $O$. Allard's results on
restriction give integrality. The weight agrees with $\mu$ on
every subset of $O$. The first variation vanishes on the interior
of $C$ by locality and on $O\setminus D$ since the weight vanishes
there. These open sets cover $O$.

For a ball of radius $r$ we take for $O$ the concentric open ball
of radius $2r$. If the part of $O$ in $U$ projects into a compact
subset of the reference surface, properness on the relative
support supplies $D$. Lemma 2.1 gives the lower bound for the mass
of the ball of radius $r$. This proves the assertion about
extension by zero used in Lemma 2.7 without choosing a vertical
cut-off for each test field.

## The descent in Lemma 2.7

The manuscript sums the increments on a family of dyadic cubes.
In [DescentPath.v](../theories/DescentPath.v) fix a point of the
support and use balls centred at its projection after the first
selection. The radii decrease by a factor of 64. Thus each preceding
ball contains the closed fivefold enlargement of the ball on which
the next energy is evaluated.

For a positive level $u\ge d$, the total energy bounds the normalised
energy at generation $i$ by $64^{im}d$. If $u$ is smaller than the
stopping threshold, discard the centres in 2.38(11). Each remaining
centre admits the additional bound $u$ as long as the preceding ball
admits a selection. Interpolation gives 2.38(15). Taking $u$ equal
to the threshold gives the estimate at every point of the support.
For the moment take $u=2^i d$ and integrate the resulting bounds on
the volumes of the level sets. If $d=0$ the support estimate suffices.

The geometric hypotheses of
[LocalConfiguration.v](../theories/LocalConfiguration.v) include
a single chart for identifying the subsets of the base and a
uniform family of rescaled charts and interior balls as in
[SelectionStep.v](../theories/SelectionStep.v). On the ball of
radius $8s$ the count may be specified by a preceding application
of Lemma 2.5 or by occurrence on at least half the reference volume.
The hypothesis on the defect concerns the ball of radius $32s$.

In [FixedChartConfiguration.v](../theories/FixedChartConfiguration.v)
the chart and both differential fields are fixed. The closed ball
of radius $32s$ is contained in the parameter domain. For a smaller
radius $\rho$ and centre $a$ the map $[z\mapsto \rho z+a]$ takes the
new parameters to the old ones. Both the second differential and
the volume bound scale as required. If $L$ bounds the Lipschitz
constant of the base coordinates of the projection, take the
room coefficient $h$ with $4Lh\le1$. An ambient displacement less
than $2h\rho$ then changes the base coordinates by at most
$\rho/2$.

## The two measures in Corollary 2.8

Write $r(y)=s/(1+|y-x|/s)$. Use closed disjoint balls of radii
$r(y)/24$. The open balls of radii $r(y)/4$ cover the closed
region of radius $ts$. Pass to a finite subcover. At each point of
an enlarged ball of radius $r(y)$ the radius function differs from
$r(y)$ by a factor at most two. Comparison of volumes bounds the
multiplicity of the enlarged balls by $100^m$. They are contained
in the closed ball of radius $(t+1)s$. Squaring the normalised
distance gives an oscillation of at most one for the logarithm of
the Gaussian on comparing the centre with any point of the ball.
Thus the local coefficient of Lemma 2.5 acquires the factor
$\exp(2)100^m$. The tail is left out of both integrals.

Use a fixed compact parameter set containing the closed ball of
radius $(t+1)s$. The two measures in the signed excess are the
images of the restrictions of the projected weight and the reference
measure to the corresponding surface patch. Compute their restrictions
in the smaller chart before taking the difference. A compact continuous
test supported in the quarter ball pulls back to such a test on the
unit ball. Its pairing with the signed excess acquires the factor
$(r(y)/4)^{-m}$ under normalisation. Taking the supremum recovers
the variation on the original quarter ball. Use the actual normalised
defect in Lemma 2.5. Uniqueness identifies the integer with the one
propagated to that ball.

## The configurations in Corollary 2.8

Suppose the reference volume of each patch of radius $r$ lies
between $h r^m$ and $H r^m$. Choose $\delta>0$ with
$H(1+2^m)\delta<h$. On two concentric patches whose radii
differ by a factor at most two, the union of the two exceptional
sets has smaller volume than the inner patch.

In the hypothesis of Corollary 2.8 the paper bounds
$\tau=\|M\|+D+\Lambda$. As in the proof of Lemma 2.7, the bound
for $D+\Lambda$ suffices for the selection. The former bound implies
the latter by positivity of the variation.

Use Lemma 2.7 with $e(t)=D_0 t^J d$ at radius $ts$, where $J\ge0$.
Divide $t$ by two until the ratio to the original radius is at
most two. Compose the matching permutations along this chain.
The distance between the two lists is bounded by
$4C_1 ts\sqrt{e(t)}$, where $C_1$ is the constant in the majority
assertion. For a moment of order $p$, the displacement contributes
at most its $p$th power times the mass of the patch, apart from the
factor $2^p$ in the power of a sum. Apply Lemma 2.5 on the ball of
radius $8ts$ with the same propagated integer to bound the mass.
For the support estimate use $\sqrt{e(t)}\le e(t)^\beta$.

On the unit interval of normalised distances use the bound at
the original radius. On the annulus between $t$ and $2t$, the
growth of the unnormalised moment costs at most $(2t)^{m+(1+J)p}$.
For $a=m+(1+J)p$ choose an integer $n>a+1$. The inequality
$\exp(-v)\le(n/v)^n$ at $v=t^2/2$ bounds the product of the
Gaussian and the growth factor by $(4n)^n/t$. Sum the geometric
series at dyadic $t$, truncating the last annulus at the final
admissible dilation. The Gaussian integral is the mass of the
projected moment measure with Gaussian density on this open ball.
The pointwise estimate uses $s^m G_s$ on the same ball.

## The Gaussian identity in Lemma 2.9

Write $\psi(y)=F(ly)$ and $M(y)=\mathrm D\psi(y)$. On the compact
part of the chart assume that
\[
 l|w|/2\le |M(y)w|\le 2l|w|,\qquad
 \|M(y)-lE(y)\|,\ \|\mathrm D M(y)\|\le dl .
\]
For each bound $d\le B l$ the conclusion gives an error constant
depending on $B$, the dimensions and the curvature bound. Use $l+t$
in place of $\gamma$, where $t$ bounds the distance from the reference
surface on the part of the support over this patch.

Take a cut-off $\chi$ of class one and write
$Y(y)=\chi(y)G_s(y-x)(y-x)$. Put $u=(y-x)/s$. Compare the tangential
differential of the field with value $M(y)Y(y)$ directly with
$E(y)\circ\chi(y)G_s(y-x)(I-u\otimes u)\circ E(y)^*$. Applied to
$M(y)w$, the difference contains $\mathrm D M(y)(w)Y(y)$, the two
terms from replacing $M(y)$ by $lE(y)$, and the term containing
$\mathrm D\chi(y)$. Projection onto the tangent plane does not
increase the norm. Taking the trace after subtracting the reference
measure gives the error against the variation of the signed mass.
This avoids differentiating the volume density in coordinates.

For the other two measures apply Lemma 2.2 before rescaling.
The tilt and the radial term retain the plane variable. The two
bounds on the resulting scalar error give a decomposition by
truncating the error at the first bound. In particular the geometric
part is zero when the reference is flat and $d=0$. The bound for
the second part uses the Gaussian moment with cut-off replaced by
a continuous majorant of $\|\mathrm D\chi\|$ vanishing on the
working ball. The cut-off stays fixed during differentiation.

## The height tests in Lemma 2.10

Let $Z$ be the normal coordinate map and let $I$ be its adjoint.
The normal projection is $IZ$. For an endomorphism $H$ of the
normal coordinate space, take the scalar product of $IHZ$ with
the varifold projection. This is the contraction of $H$ with
the normal block. A frame on the parameter domain suffices for
this calculation. On the compact part of the chart extend the
frame by composition with the coordinate map. Only tangential
derivatives of this extension enter the formula.

Write $A_s$ for the image under the height map of the weight with
density $\chi G_s$. Its support for all $s>0$ is contained in the
image of the compact part of the bundle above the patch. For
$a_s(z)=a(z,s)$ use
\[
 \frac{A_{s+h}a_{s+h}-A_sa_s}{h}
 =\frac{A_{s+h}a_s-A_sa_s}{h}
  +A_{s+h}\left(\frac{a_{s+h}-a_s}{h}\right).
\]
Assume that $a$ and $\partial_sa$ are jointly continuous for
positive radii. The difference quotients in the second term
converge uniformly on the compact set of heights. The masses
$A_{s+h}1$ are bounded there since they converge to $A_s1$.
This gives the additional term $A_s(s\partial_sa_s)$ for
differentiation with respect to $\log s$. The spatial hypotheses
on the gradient and Hessian are used at the radius $s$ only.

For the flat formula the tail bound uses the same fixed cut-off
as in Lemma 2.9. Its coefficient is the integral of
$(m+e)|a_s|+|\operatorname{grad}a_s|$ against the weight with
density a continuous majorant of $\|\mathrm D\chi\|$. The
coefficient may depend on $s$ through the multiplier. The
identity and the estimate allow multiplication of the measure
by any nonnegative constant, in particular by $l^{-m}$.
- For Lemma 4.1 the potential is the integral of the convolution times the scale up to a finite upper limit. Its Laplacian is the value at the upper limit less the value at the initial scale. Since the residual measure has mass zero, the oscillation of the kernel bounds the upper term. Subtract a small positive multiple of the scale to obtain strict comparison. Weak compactness then removes the error and the upper limit. This argument avoids the inversion of the Laplacian by Fourier series.
- For the fixed point argument of Lemma 4.1 use the nearest point projection onto a finite simplex. At a fixed point of the map which adds the payoff vector and projects, the support consists of maximisers. Pass to the compact set of representatives by weak convergence.
- For the radial field in Lemma 8.1 write the primitive as an integral over dilations of the coordinate vector by factors between one and two. The integrand vanishes beyond the sphere. The outer cut-off only uses the primitive where these dilations reach the sphere. This gives a fixed integration interval when taking derivatives. Multiply the source by the volume density in the chart and divide the radial coefficient by this density. The formula for divergence in the chart then leaves only the derivative of the cut-off as an error.
- The comparison in Lemma 4.1 needs arbitrarily large scales at which the spatial oscillation of the kernel is arbitrarily small. For the one-dimensional sums, interlacing bounds the oscillation by the reciprocal of the scale. On integer multiples of the bottom scale, grouping consecutive terms bounds the values at the origin uniformly. The product estimate gives the assertion in every dimension. The proof of the normalising constant compares the two formulas for the area of the unit disc to identify the square of the Gamma function at one half with π.
- In Lemma 8.1 the partition on the bulk uses Lipschitz functions. For a centre $z_i$ take the positive part of $3\ell-4|x-z_i|$. Divide by the greater of $\ell$ and the sum of these functions. The balls of radius $\ell/2$ cover the bulk, so the quotients sum to one there. This choice requires the local variation estimate of Lemma 2.5 with the locally selected integer when testing the mass to identify that integer. The manuscript uses a smooth partition and the distributional estimate instead.
- In Lemma 4.2 it suffices to bound $\ell/R$ from below by a positive constant. The conclusion holds also for $\eta=1$. For $2s\le\ell$ and $|u|\ge a$ one has
  \[
    G_s(u)\le s^{-m}\exp(-a^2/(4s^2))\,G_1(u/\ell).
  \]
  The sum of the last factors over lattice translates is at most the maximum of the periodised Gaussian of scale and period one on the closed unit cube. In the choice of $c$ use $R/s\ge1/\eta$ and $u\le\exp u$ for $u=R/s$ to absorb the powers of $u$ in the exponential. The proof on a compact set of representatives allows a continuous map from the compact set to the ambient space. The mass bound and the bound on total variation refer to measures on the compact set.
- In Proposition 4.3 choose a threshold for each test in decreasing order of the scales. Write $J=\log T$, $\delta=J^{-15}$, $r=J^{-13}$ and $e=\exp(-J^2/16)$. For the set $U$ left by the preceding tests and the current quotient $q$, choose $z\in[1,2]$ such that
  \[
    \nu(U\cap\{|q-z|\le\delta\})
      +r\nu(U\cap\{q\le z+\delta\})\le(r+e)\nu(U).
  \]
  Indeed take $z_i=2-4i\delta$ for $0\le i\le N=\lfloor J^{15}/4\rfloor$. If the inequality fails for every $i$, the masses $m_i=\nu(U\cap\{q>z_i+\delta\})$ satisfy $m_{i+1}>(1+r)m_i+e\nu(U)$ since the bands are disjoint. Thus $m_{N+1}>(1+r)^N e\nu(U)\ge\nu(U)$ for $J\ge8$, which is impossible. The term with coefficient $r$ permits summation over the successive tests. This gives a direct choice in place of integration over the independent thresholds.
- For the covering in the same proposition, use Federer (1969, 2.8.9 and 2.8.14) on the family of closed balls with the prescribed radii. The number of disjoint subfamilies depends only on the dimension. Each subfamily is countable by separability.
- In the exclusion of a nearby hit in Proposition 4.3 put $A(t)=t^2M(t)$ and let $Z$ be the primitive, vanishing at $s$, of $t(S(t)-H(t))$. Here $S=2M-P-CQ+cF$ and $H$ is the part of the background retained after localisation. Let $g$ denote the envelope and suppose $F\le C_f g$. Put $W(t)=C_f(\log T)^{-58}t^2g(t)$. Then $W'(t)=-tcC_f g(t)$. It follows that
  \[
     Z'+W'\le A',\qquad t(Z'+W')\le 2A.
  \]
  Thus $A-Z-W$ increases. Comparing first with the lower endpoint and then with the upper endpoint gives $Z(t)-W(s)\le A(t)\le Z(t)+W(t)+A(\rho)$. By the second differential inequality the function $t\mapsto (Z(t)+W(t)+A(\rho))/t^2$ decreases. In particular $s^2 A(v)\le v^2(W(s)+A(\rho))$. This comparison uses the sign of the radial tilt in Lemma 2.9 and dispenses with its separate integration.
- For the restrictions in Proposition 4.3 take one nonempty group and the union of the others. Restrict over the open base ball to the inverse images of their open height neighbourhoods. Stationarity follows by open restriction. The two sets are relatively closed in the support over the base ball since they are disjoint, relatively open and cover it. This proves properness over the smaller base without introducing a smooth cut-off in the height variable.
- In the same proposition, truncate the Gaussian of radius $s$ about $x$ at distance $Ts$ and take cells of the common radius $\ell=s/T^2$. For any fixed enlargement $L$ one has $L\ell(1+T)\le s$ for $T\ge 2L$ and $T\ge1$. Hence the Gaussian varies by a bounded factor on each enlarged cell. The Lipschitz partition used in Lemma 8.1 gives admissible weights after multiplication by the Gaussian and division by a fixed multiple of its value at the centre. The sum of the budgets is bounded by the periodic Gaussian average of the background times a fixed constant.
- To compare a node of radius $R$ about $x_*$ with a cell about $y$, put $z(u)=x_*+(R-u)(y-x_*)/(R-\ell)$ for $\ell\le u\le R$. For $2\ell\le R$ and $|y-x_*|\le2R$ this path has speed at most four. The closed ball of radius $4u$ about $z(u)$ lies in the parent and in the ball of radius $8u$ about $y$. For $|x-y|\le Ts$ and $T\ge4$ the latter ball lies in the ball of radius $T^4u$ about $x$. Below the top scale use the Gaussian bound at $T^4u$. Above it use the mass of the parent. One increase of the envelope index pays for the factor $T^{4m}$ in the volume. With inner radius $cu$, take $u_i=\max\{\ell,R\exp(-ic/16)\}$. The displacement between consecutive centres is at most half the smaller inner radius. Thus the overlap contains a ball of half that radius.

- To identify the integer in the proof of Proposition 4.3, use the order inequalities for the mass error twice on the same open ball. Let $A$ be the projected mass of the ball and $H$ its reference volume. The bound for the given integer $Q$ gives $|A/H-Q|\le1/4$. For the selected integer $q$ the bound has the form $|A/H-q|\le c(1+q)$ with $c(1+Q)\le1/4$. Hence $(1-c)|Q-q|\le1/2$ and $Q=q$. This avoids a second choice of a smooth test. The argument applies also to $q=0$.

- In the exclusion of a nearby hit, use a single spatial cut-off $\chi$ equal to one on the ball of radius $r$ about the point of contact. The kernel in the signed average on the chart is $\chi G_t$. In the retained term $H(t)$ use $\eta/4$ times the sum of $d$ and the average of the positive measure on the representatives against $G_t$, without $\chi$. This average lies between zero and the periodised average. On $|u|\le T$ the bound for the geometric error contains the factor $1+T^2$. Outside this region the Gaussian pays also for the factor $1/r$ in the derivative of $\chi$. The difference of the two kernels at the first scale costs at most $\eta d/4$ in the signed average.

- In the change of scale of Proposition 4.3 let $p_0$ denote the original radius, $h$ the height bound and $\ell$ the radius of the new patch. In the coordinates $z\mapsto\psi(y+\ell z)$ the derivative divided by $\ell$ differs from the original isometry by at most $4kp_0$. Apply Gram–Schmidt to its columns. Induction on the number of columns bounds the change in each column by $C(m)kp_0$. Thus the mass normalisation uses $\ell^{-m}$ and the error in Lemma 2.9 uses $p_0+h$ throughout the descent. In the flat case this error vanishes.

- In Proposition 4.3 take the chart on a convex open set on which $k|z|\leq1/6$ and a compact subset of $\overline B(0,4p_0)$ containing $\overline B(y,4\ell)$. These bounds allow comparison of the projections and the volumes in the original coordinates. The estimate is stated for $\ell\leq1$. This last inequality follows from the smallness condition in the curved case. In the flat case it restricts the range of radii. The proof uses the signed estimate at the smaller multiplicities on interior balls, with the original frame and the original height bound.

- In §5 use the reciprocal of $s^{-2}+\sum_i |z-z_i|^{-2}$ away from the wells and put the value equal to zero at each well. The differential estimates extend across the wells. In the comparison divide by the coefficient of the moment. The coefficient of $I-Z$ then has the form $b-1/a$, with $b$ constant between successive mergers.

- In Lemma 5.3 allow a factor $a_0^N$ in the bound for the initial moment and in the bound for the reciprocal of the initial surplus also when $Q=1$. The argument for Theorem 3.1 uses this weaker estimate. For a band with upper level $2B_i$ evaluate the coefficient of $\sqrt I$ in the merger threshold at $2B_i$ throughout the band. The coefficient stays fixed while $I$ varies. The choice of the next band allows for this increase in the threshold.

- In Lemma 6.1 compare the ratio $W=Z/I$ by means of a differentiable function $g$ supporting $I$ from below. At a contact take $g=A$. Elsewhere use the exponential formula for $I$. For several wells apply the comparison first to $Z-I F(a)$ with $F(x)=1/2-1/x$ and then, on the band starting at time $u$, with $F(x)=W(u)+(x+2)/B^2$. The increase of $W$ on any such interval is at most $3/B$. On an interval without a witness use $Z/g+\beta(2t-\log g)$ as an upper support for $W+\beta a$. Here $\beta=128/B$ for several wells and $\beta=1$ for one well. The comparison uses no integration over the set of contacts. Across intervals of level width $\sqrt B/4$, alternate the intervals tested for a witness with gaps of the same width.

- In Lemma 6.2 put $L=B^\varepsilon$ and $M=\sqrt{80\log L}$. Take one list of heights from Lemma 2.7 on a ball containing the whole cube. The radius used for the configuration is $r=2(40m+1)Mls$ in physical coordinates. The Gaussian on the patch of radius $5r/8$ is bounded below by the reciprocal of its area times a fixed negative power of $L$. This permits the use of the second moment to bound the multiplier at each entry of the list. The Lipschitz bound and Lemma 2.7 then give a bound for the higher moment on the cube. Outside the cube use the tilt integral at twice the scale. This avoids comparing the lists on successive annuli.

- With this choice the density bounds in Lemma 6.2 are $L^{-8}\delta$ and $L^2\delta$, and the retained fraction is at least $L^{-10}$. The density threshold for the subcubes is $L^k\delta$ with $k$ independent of $\varepsilon$. To obtain the exponents in the statement take $\varepsilon\leq\varepsilon_0/4$ and use the single-well witness with exponent $\varepsilon/2$.

- In Lemma 6.3 use only the marked cubes. Take the maximal marked cubes as the first generation. Below each such cube $P$ take the maximal marked subcubes whose densities exceed $L d(P)$, and repeat. The part of $P$ on which the density is controlled lies outside the union of those subcubes. On each branch on which no density falls by a factor $s$, the next member of a chain with successive ratios at least $Ls$ lies below a cube of the next generation. For the other branches take the union of the cubes on which the density has fallen by this factor. If the density before the fall lies between $u$ and $eu$, compare mass with volume first below $eu/s$ and then above $u$. This gives the bound $(e/s)\nu(X)$ for each interval, with any ratio $e>1$.

- In Lemma 6.4 estimate the volume of the whole union of the derivative balls. Every such ball lies in a fourfold enlargement of a selected threshold ball. The second selection can therefore be made over all centres at once. For the ratio $b$ of the two testing scales take $L_0=2\sqrt{\max\{1,\log(2b^m\kappa)\}}$. The maximum permits any $\kappa>0$. For the Euclidean Gaussian take $b=\sqrt2$. For the periodic Gaussian take $b=2$ and assume that the closed threshold ball lies inside the fundamental cube. Only the central translate can be closer than the threshold radius.

- In the application of Lemmas 6.1, 6.3 and 6.4 put $w=B^{1/8}$ and $L=B^\varepsilon$ with $0<\varepsilon\leq 1/80$. Choose the number $n$ of steps in a chain between $2w^2$ and $4w^2$. The loss at each step is at least $L^{-10}$, so the first term in Lemma 6.3 is at most $e^{-2w}$. Use at most $4B$ intervals of densities of ratio $e$ and allow a decrease by the factor $\exp(B^{1/3}/4)$. The second term is also at most $e^{-2w}$. The sum over the shifted grids costs at most $e^{-w}$ in all. Take the union over the bands before applying Lemma 6.4. The proof then needs no partition of the contacts according to the grids or the bands.

- In applying Proposition 4.3 to a Gaussian of radius $z$ with $s/t^{24}\le z\le s$, take one ball of radius $b=32ts$. Use the level $t-16\log t$. Subtract the boundary value of the Gaussian and take the positive part. Division by an upper bound for the value and for $b$ times the Lipschitz constant gives an admissible test. The omitted part is bounded by the geometric mean of the Gaussian and its boundary value, and hence by a small multiple of the Gaussian at $2z$. The bound for the far measure by the tilt measure makes the final estimate independent of any increase in the coefficient of the error.

- For the local elliptic estimates of Lemma 7.1 use the torus in the construction of the local right inverse in the blueprint. Estimate the Fourier coefficients of each product by convolution. Localisation on nested balls gives the estimates in the interior. Taking the real part commutes with the Laplacian and preserves the bounds. For the mass coefficient use the reciprocal on the smaller ball, extending the perturbation of one by a cutoff.

- For the physical parameters of Lemma 7.2 take $\sigma=1/J$ and $\kappa=1/(4j)$ with $j>J+4$. If $s$ is the radius of the first disk after dilation and $\ell$ is the radius of a fitting ball in these units, then $M=s^J$ and $\ell^j\le M(\ell/s)^{j-1}$. This gives the bound on the physical radius for all the fitting balls at once. The estimate on pairs is used with the compact carrier inside the open tube. Under dilation by $c$ the charge per ball is unchanged. For the separation in the original coordinates multiply the coefficient in the dilated coordinates by $c^j/c$.

- In the frequency argument of Lemma 7.2 use $P=A/(H+t)$ with a constant $t>0$. First fix the ratio of the radii and an upper bound for $A/H$ at the outer radius. If $A$ at the inner radius is at least $-t$, the two bounds on $P$ give an upper bound for the increase of $\log(H+t)-2P$. Choose $t$ small compared with the given lower bound for $H$ at the outer radius, then take the absolute errors small compared with $t$. Either $H$ or $-A$ has a positive lower bound at the inner radius. This argument uses a finite chain of balls. It dispenses with passage to the limiting frequency and allows $H$ to vanish.

- In the horizontal test of Lemma 7.2 take the distance in the ambient space from a fixed point $c$ on the minimal graph $S$. For $y\in S$ denote by $P(y)$ the orthogonal projection onto $\operatorname{Tan}(S,y)$ and put $Z(y)=P(y)(y-c)$. If $|y-c|\le r$ and $k$ is the common bound in the graph estimates, then [FailureHorizontalTrace.v](../theories/FailureHorizontalTrace.v) gives

  $$
  |\operatorname{div}_S Z(y)-m|\le n k^2r^2,\qquad
  \big||y-c|^2-|Z(y)|^2\big|\le k^2r^4.
  $$

  Here $n$ denotes the ambient dimension. For the cutoff of degree four the resulting error in the horizontal identity before division by $r^m$ is at most $(n+8)k^2r^4$ times the variation of the signed mass on the parameter ball. [FailureChordEstimate.v](../theories/FailureChordEstimate.v) bounds this variation by the sum estimated with Lemma 2.5.
