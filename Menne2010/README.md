# Menne (2010)

This subproject formalises material from Ulrich Menne, “A Sobolev
Poincaré type inequality for integral varifolds”, *Calc. Var. Partial
Differential Equations* 38 (2010), pp. 369–408.

| Source | Rocq development |
| --- | --- |
| 2.1, pp. 373–374 | [MultiplePoints.v](theories/MultiplePoints.v) represents the positive atomic zero-currents of mass \(Q\) by their multiplicity functions. It identifies equality with permutation of the atoms and defines the support and multivalued graph. [MultiplePointMass.v](theories/MultiplePointMass.v) proves that the weight measure is the sum of the Dirac measures, with the printed atom counts and total mass. [MatchingMetric.v](theories/MatchingMetric.v) proves that the minimum of the matching lengths is independent of the enumerations. It verifies the metric laws using permutation inversion, composition and the Euclidean triangle inequality on the list of distances. |
| 2.2, p. 374 | [AffineSheetRepresentation.v](theories/AffineSheetRepresentation.v) identifies any two affine representations up to one permutation by using the closed coincidence loci of the finitely many permutations. [AffineSheetNorm.v](theories/AffineSheetNorm.v) uses this to make the Hilbert seminorm independent of the representation. [NearIdentityMatching.v](theories/NearIdentityMatching.v) computes the matching distance for sufficiently small increments. [AffineMatchingSlope.v](theories/AffineMatchingSlope.v) rebases this formula at any point and uses homogeneity to show that a local bound at that point bounds every pair of values. [AffineMetricSlope.v](theories/AffineMetricSlope.v) identifies the punctured limsup at any base point with the global Lipschitz bound and shows that the Hilbert seminorm bounds it. [AffineOperatorComparison.v](theories/AffineOperatorComparison.v) proves the bounds by the largest sheet operator norm and the comparison of the Hilbert seminorm with the slope, retaining the target dimension in the constant. [ApproximateAffineUniqueness.v](theories/ApproximateAffineUniqueness.v) proves uniqueness of the approximate affine model by testing each direction with points of the common set of density one. Minimum matchings and the finiteness of sheet pairs force equal values and directional derivatives for each matched pair. [ApproximateAffineSlope.v](theories/ApproximateAffineSlope.v) shows that the slope of an approximate affine model is bounded by the Lipschitz constant of the original map. The density-one directions give almost every sample direction, and the affine slope estimate extends the bound to all directions. |
| Theorem 2.5(1), pp. 375–376 | [LipschitzSheets.v](theories/LipschitzSheets.v) gives the countable family of Lipschitz sheets on Lebesgue-measurable domains and the exact atom count at each point. For a Borel source domain it gives Borel graphs and domains. The proof extends the graph to the closure of the domain, covers it by closed pieces using the local slope inequality, and keeps each graph point in its first piece. [SheetEnumeration.v](theories/SheetEnumeration.v) separates the multiplicity strata, repeats each piece according to its multiplicity and uses Federer 2.2.10(2) for the Borel domains. |
| Theorem 2.5(2), pp. 375–376 | [LipschitzSheetApproximation.v](theories/LipschitzSheetApproximation.v) proves the almost-everywhere affine formula in positive source dimension for a countable family of sheets satisfying the counting identity. [ActiveSheetCount.v](theories/ActiveSheetCount.v) enumerates the \(Q\) sheets at the base point. [CoincidentSheetDifferentials.v](theories/CoincidentSheetDifferentials.v) applies Federer 3.1.7 on pairwise coincidence sets and uses uniqueness to identify their approximate differentials. [SheetAffineApproximation.v](theories/SheetAffineApproximation.v) matches each sheet to its own affine component on the common set of density one. The formula gives an affine model whose coinciding components have equal linear parts. It uses increments from the base point and the actual partial domains in the approximate quotients. [LipschitzApproximateAffine.v](theories/LipschitzApproximateAffine.v) uses permutation uniqueness in 2.2 to transfer equality of linear parts to every affine representation. It gives the formula for any family satisfying (1) and obtains existence from the sheets constructed by (1). Both conclusions use positive base dimension, as in 3.15(7). |
| 3.1, p. 379 | [StationaryPlaneTests.v](theories/StationaryPlaneTests.v) proves that a scalar test differentiated along the fixed tangent plane has zero integral against the stationary varifold. The test field is the scalar test times a constant vector in the plane. Its differential is a rank-one map, so Allard’s first variation formula gives the directional derivative. [StationaryPlaneProductTests.v](theories/StationaryPlaneProductTests.v) applies the identity to products of tangential and transverse scalar tests. The transverse factor is constant in the direction being differentiated. [FlatLayerDistributionConstancy.v](theories/FlatLayerDistributionConstancy.v) applies Federer 4.1.4 to tangential Radon measures. Vanishing of the coordinate derivatives identifies their compact smooth test integrals on each connected open set with a constant multiple of Lebesgue integration. [FlatLayerWeightedProjection.v](theories/FlatLayerWeightedProjection.v) constructs the Radon measure obtained by weighting a compact part of a measure and projecting it. Its test integral is the original product-test integral. [FlatLayerProjectedStationarity.v](theories/FlatLayerProjectedStationarity.v) applies the stationary varifold identity to a product test in a compact coordinate rectangle and proves that the weighted tangential derivative vanishes. [FlatLayerSeparatedTests.v](theories/FlatLayerSeparatedTests.v) identifies the factor in each product-test integral by using a fixed tangential test of integral one. [FlatLayerCoordinates.v](theories/FlatLayerCoordinates.v) constructs the orthogonal coordinates and the original tangent directions used in these tests. [FlatLayerBoxes.v](theories/FlatLayerBoxes.v) chooses compactly contained product neighbourhoods and records the distance decomposition in their coordinates. [FlatLayerProductTests.v](theories/FlatLayerProductTests.v) uses a single transverse Radon measure for every smooth separated test in a stationary rectangle. [LayerProductBallBounds.v](theories/LayerProductBallBounds.v) bounds the mass of a closed ambient ball for a product measure between the central slice and the product of the coordinate balls, keeping the exact tangential volume. [LayerProductDensity.v](theories/LayerProductDensity.v) uses those bounds and continuity of the transverse measure on shrinking closed balls to identify the ambient density with the mass of the transverse singleton. [TransverseAtomicSupport.v](theories/TransverseAtomicSupport.v) shows that the transverse atoms with mass at least one are locally finite and, under concentration on these atoms, are exactly the relative support. [FlatLayerTangentialDerivative.v](theories/FlatLayerTangentialDerivative.v) identifies the actual directional derivative as a continuous test on the same compact support. [LayerNaturalMultiplicities.v](theories/LayerNaturalMultiplicities.v) uses Allard 3.5 and the product density formula to prove concentration on transverse atoms of positive integral mass on compact rectangles. [FlatLayerCutoffTests.v](theories/FlatLayerCutoffTests.v) supplies decreasing-neighbourhood cutoffs for each compact coordinate set. [FlatLayerRectangleMass.v](theories/FlatLayerRectangleMass.v) passes the separated test formula to compact rectangle masses by dominated convergence. [FlatLayerRectangleDensity.v](theories/FlatLayerRectangleDensity.v) uses those masses to compute the density at every point of the open rectangle. [FlatLayerCompactConcentration.v](theories/FlatLayerCompactConcentration.v) then shows the transverse measure is concentrated on positive natural atoms, which are locally finite. [FlatLayerFixedBox.v](theories/FlatLayerFixedBox.v) chooses a compact rectangle around any point using a single orthogonal chart. [FlatLayerSliceExtension.v](theories/FlatLayerSliceExtension.v) extends agreement on compact subsets to all subsets of an open set by Radon regularity. [FlatLayerSliceMass.v](theories/FlatLayerSliceMass.v) applies this extension on a horizontal slice whose transverse singleton has positive natural mass. [FlatLayerSliceHausdorff.v](theories/FlatLayerSliceHausdorff.v) identifies tangential Lebesgue measure with the normalised Hausdorff measure of the ambient slice by an affine isometric embedding. [FlatLayerTransverseProjection.v](theories/FlatLayerTransverseProjection.v) proves relative closedness of the transverse projection for a relatively closed set saturated along the horizontal slices of a ball. [FlatLayerLocalProduct.v](theories/FlatLayerLocalProduct.v) derives the product measure from fixed-plane stationarity on the adapted rectangle and computes the density at every point. [FlatLayerRectangleSupport.v](theories/FlatLayerRectangleSupport.v) identifies support in the open rectangle with the positive natural transverse atoms. [FlatLayerStationaryBoxes.v](theories/FlatLayerStationaryBoxes.v) provides these boxes with a single chart for the open domain. [FlatLayerConnectedSlice.v](theories/FlatLayerConnectedSlice.v) and [FlatLayerBallSaturation.v](theories/FlatLayerBallSaturation.v) use connectedness of each affine ball slice to make its density value and support membership constant throughout that slice. [FlatLayerLocalMeasures.v](theories/FlatLayerLocalMeasures.v) transports support and density through restrictions to smaller balls where the weights agree. [FlatLayerBallProjection.v](theories/FlatLayerBallProjection.v) proves that the projection of the support in the open ball is relatively closed and discrete in the fixed normal coordinates, with the density constant along each fibre. [FlatLayerSliceGluing.v](theories/FlatLayerSliceGluing.v) and [FlatLayerWholeSliceMass.v](theories/FlatLayerWholeSliceMass.v) join the local volume formulas on a slice of the open ball. [FlatLayerNormalProjection.v](theories/FlatLayerNormalProjection.v) passes closedness, isolation and fibres from normal coordinates to the orthogonal projection \(T^\perp\). [FlatLayerStationaryBall.v](theories/FlatLayerStationaryBall.v) combines these for a varifold on the whole space that is stationary in the ball. [FlatLayerLocalVarifold.v](theories/FlatLayerLocalVarifold.v) proves 3.1 in Menne's form (`menne_3_1`) for an integral varifold in the open ball \(B_r(a)\) ([AllardCompactnessStatement.v](../Allard1972/theories/AllardCompactnessStatement.v), Allard 3.5 with \(M = U\)): \(T^\perp(\operatorname{spt}\mu)\) is discrete and closed in \(T^\perp(B_r(a))\), and \(\mu \restriction S_x = \theta^n(\mu,x) \mathscr H^n \restriction S_x\) with \(\theta^n(\mu,x) \in \mathbf N\). The hypothesis \(T_x\mu = T\) for \(\mu\) almost all \(x\) is stated as \(V\{(x,S) : S \ne T\} = 0\), which is equivalent by Allard 3.5(1)(b); \(\theta^n(\mu,x) \in \mathbf N\) is stated as existence of the density with a natural value; the unused hypothesis \(0 < r\) is omitted. The registered build, recursive kernel check and assumption queries passed. |
| Lemma 3.2, p. 380 | [MovingOpenMass.v](theories/MovingOpenMass.v) passes an eventual upper bound on the moving open sets to the limiting open set when each compact subset is eventually contained in them. A fixed compact set retains its lower mass bound. [MovingBallContainment.v](theories/MovingBallContainment.v) proves the eventual containment of every compact subset of the limiting ball by taking a maximum distance to its centre and using convergence of the moving centres and radii. [CentralPlaneConeMass.v](theories/CentralPlaneConeMass.v) identifies the intersection of the limiting ball and the central plane in isometric coordinates and computes its Hausdorff measure in the strict cone. [CentralPlaneConeContradiction.v](theories/CentralPlaneConeContradiction.v) derives origin support from the closed-ball lower bounds and contradicts the limiting cone upper bound using the positive natural multiplicity supplied by the plane description in 3.1. [MovingConeWeakLimit.v](theories/MovingConeWeakLimit.v) combines those comparisons for the moving balls in the fixed cone once the normalised weak limit and its plane description are available. [WeakLimitFlatPlanes.v](theories/WeakLimitFlatPlanes.v) shows that the limit is stationary and has the fixed tangent plane almost everywhere when the normalised first variation and integrated plane distance tend to zero. [MovingConeNormalisation.v](theories/MovingConeNormalisation.v) maps the entire moving ball intersected with the strict cone to the normalised coordinates and preserves the parameter bounds. [MovingConeParameterCompactness.v](theories/MovingConeParameterCompactness.v) takes one convergent subsequence of the normalised offsets, radii and centres, preserving the parameter bounds and a positive lower bound for the limiting radius. [ConeLowerBoundStatement.v](theories/ConeLowerBoundStatement.v) states Lemma 3.2 exactly for integral varifolds in the open ball \(B_r(a)\) (`menne_3_2_statement`), with the notions of [MultilayerStatements.v](theories/MultilayerStatements.v) (tilt over the Grassmann bundle, local boundedness of the first variation, the cone part). [ConeLowerBoundLimits.v](theories/ConeLowerBoundLimits.v) passes moving planes and cones to the limit and proves stationarity and the fixed tangent plane of a weak limit tested only on \(\mathscr K(G_n(U))\) for \(U\) open (Allard 4.11 in \(U\)). [ConeLowerBoundProof.v](theories/ConeLowerBoundProof.v) normalises to \(a = 0\), \(r = 1\) with the similarities of [AllardLocalVarifoldSimilarity.v](../Allard1972/theories/AllardLocalVarifoldSimilarity.v) (Allard 3.2(2), 4.2, 4.12(1) for varifolds in open sets) and proves the lemma by Menne's contradiction argument with Allard 6.4 and 3.1 (`menne_3_2_of_compactness`); Allard 6.4 is a hypothesis (`allard_6_4_statement`, in every dimension) until it is proved. Instead of rotating each \(T_i\) onto \(T\), a subsequence of the \(T_i\) converges to \(T\) in the Grassmannian, and the cones and the condition \(\zeta \in T\) pass to the limit; the tilt hypothesis enters the normalised varifold only through the bound \(\int f\,\lvert S - T\rvert \,dV' \le \varepsilon M \omega_n\) for \(0 \le f \le 1\), which is all the limit argument uses. |
| 2.14, pp. 377–378 | [HallMatching.v](theories/HallMatching.v) applies [Lovász and Plummer, Theorem 1.1.3](../LovaszPlummer1986/README.md) to the indexed atoms. The multiplicity sum over a set counts all indices at atoms belonging to that set. The mass assumption gives Hall’s inequality, and the resulting permutation gives the strict matching-distance bound. |
| Proof of 3.15, p. 391 | [Approximation315ConeConstants.v](theories/Approximation315ConeConstants.v) chooses the first cone opening from \(\delta_4\), obtains the radius factor from 3.12 and then narrows the cone to meet the radius and Lipschitz bounds. The choice of radius factor is independent of \(Q\) and the Lipschitz bound. [Approximation315Smallness.v](theories/Approximation315Smallness.v) chooses \(\varepsilon\) below the eight supplied thresholds and proves that all smaller values satisfy the three inequalities for \(1-n\varepsilon^2\). |
| Proof of 3.15(6), pp. 397–398, and 3.15(7)(b), p. 399 | [MatchingAtomDistance.v](theories/MatchingAtomDistance.v) bounds the distance from an atom of a multiple point to its matched atom by the matching distance. [AffineSheetTangent.v](theories/AffineSheetTangent.v) identifies the tangent cone of the strong affine graph at an atom. Finitely many affine sheets allow a neighbourhood that excludes all sheets with a different value at the base point. The remaining sheets have the same linear part by the strong affine property. |
| Proof of 3.15(6), pp. 396–398, and 3.15(7)(c)(d), p. 399 | [Approximation315PlaneSupport.v](theories/Approximation315PlaneSupport.v) puts the horizontal plane over each atom in the support of the weighted plane. [Approximation315PlaneDistance.v](theories/Approximation315PlaneDistance.v) combines this with matching to bound the height by transverse displacement and matching distance. [HeightLayerIntegral.v](theories/HeightLayerIntegral.v) uses Federer 2.6.2 on the region below the height function to relate its integral to its strict superlevel masses. [Approximation315AffineSlope.v](theories/Approximation315AffineSlope.v) combines the operator gap estimates for each sheet with the bounds on the metric slope from 2.2. |
| 3.3 and Lemma 3.4, pp. 380–381; Lemmas 3.11, 3.12, pp. 384–387 | [DensityLowerBoundStatement.v](theories/DensityLowerBoundStatement.v) states the isoperimetric property of 3.3 for a constant \(\gamma\) in a given codimension (`menne_3_3_isoperimetric_property`) and Lemma 3.4 (`menne_3_4_statement`); Menne's \(\gamma_n\), the smallest such constant for all codimensions, is the case \(\gamma = \gamma_n\), so every statement here takes \(\gamma\) as a parameter satisfying the property. It also proves that local integral varifolds are rectifiable. [MultilayerStatements.v](theories/MultilayerStatements.v) states 3.11 and 3.12; [ApproximationPreliminaries.v](theories/ApproximationPreliminaries.v) proves the existence of \(\lambda\) in 3.12 by the intermediate value theorem (for \(s_0 > 0\) or \(\delta_2 < 1\); with \(s_0 = 0\) and \(\delta_2 = 1\) there is no \(\lambda < 1\)) and the behaviour of tilt, first variation and support under restriction to open subsets. [DensityLowerBoundPrerequisite.v](theories/DensityLowerBoundPrerequisite.v) proves Lemma 3.4 by applying Menne (2009), 2.6. [RadialDensityPrerequisite.v](theories/RadialDensityPrerequisite.v) proves the statement of Menne (2009), 2.5, cited in the proof of 3.15. Both use the checked theorems in the [Menne 2009 subproject](../Menne2009/README.md). |
| Menne (2009), 2.2 and 2.4; \(\gamma_n\) of 3.3 | [Menne2009IsoperimetricStatement.v](theories/Menne2009IsoperimetricStatement.v) states Menne (2009), 2.2 and 2.4 and defines \(\gamma_n\) of 3.3 as an infimum over all codimensions (`menne_3_3_gamma`). [Menne2009Isoperimetric.v](theories/Menne2009Isoperimetric.v) proves 2.2 (`menne2009_2_2`) by Simon's argument (Simon 1983, 18.6, 18.7) with the 5r covering theorem of Federer 2.8.5 (`indexed_bounded_radius_disjoint_fivefold_cover`), with the constant \(\gamma = 5^{n+1} \omega_n^{-1/n}/2\) in every codimension (`menne2009_2_2_constant`); [SimonCalculusLemma.v](theories/SimonCalculusLemma.v) proves Simon 18.7 and [SimonMonotonicity.v](theories/SimonMonotonicity.v) the monotonicity inequality, from Allard's radial identity 5.1(1) with the factor \(t^{-k-1}\) instead of Simon's smooth cut-off functions. Simon's 18.7 needs \(n \ge 2\); the choice \(\rho_0 = c F^{1/n}\) with \(13 < 3 c^n\), \(c = 5\), covers \(n \ge 1\) and changes the constant. In hypothesis (1) the integral is that of any summable lower bound, so the measurability of \([t \mapsto \lVert\delta V\rVert \mathbf B(a,t)]\) is not needed; the covering is applied to the points of density at least \(1\). Given 2.4, \(\gamma_n\) is positive, has the property of 3.3 in every codimension and is the least such constant (`menne_3_3_gamma_spec`). [Menne2009Remark24.v](theories/Menne2009Remark24.v) proves 2.4 (`menne2009_2_4`, for every \(\gamma\) with the property in codimension 0) with \(\mu = \mathscr L^n \llcorner \mathbf B(0,1)\), represented as Allard's \(\mathbf v(\mathbf B(0,1))\) with \(k = n\): \(\mu(\mathbf R^n) = \omega_n\), \(\theta^n(\mu, x) = 1\) for \(|x| < 1\), and \(\lVert\delta\mu\rVert(\mathbf R^n) \le n\omega_n\) by the divergence theorem on the ball in the form of the Federer library for 5.2.8(1) (`scalar_ball_boundary_flux`, from 4.1.31; `scalar_line_ball_derivative_integral` for \(n = 1\)) and \(\mathscr H^{n-1}(\partial\mathbf B(0,1)) = n\omega_n\) (`hausdorff_unit_sphere_mass`). Only these bounds are proved; the paper gives no computation. Hence, unconditionally, \(\gamma_n\) is positive, has the property of 3.3 in every codimension, is the least such constant and satisfies \(\gamma_n \ge \omega_n^{-1/n}/n\) (`menne_3_3_gamma_properties`). |
| 3.5, p. 380 | [FirstStrictCrossing.v](theories/FirstStrictCrossing.v) takes the infimum of the radii where the strict reverse comparison holds. Monotonicity and continuity from the left give equality at this first radius and the prescribed inequality at all smaller radii. Continuity is stated relative to the interval in its epsilon and radius form. |
| 3.13, p. 386 | [ProjectionJacobianDeficit.v](theories/ProjectionJacobianDeficit.v) gives the squared-Jacobian deficit for orthogonal projection between two planes specified by orthonormal frames. It writes the squared Jacobian as the determinant of the adjoint composite and bounds its difference from the identity by the square of the operator norm of the projector difference. [DeterminantContraction.v](theories/DeterminantContraction.v) derives the determinant perturbation bound for contractions by applying the multilinear telescoping estimate to the top form. |
| Lemmas 3.7 and 3.9, p. 383, and Remark 3.10, p. 384 | [StationaryLayerRadiusComparison.v](theories/StationaryLayerRadiusComparison.v) proves the strict comparison between the volume ratios of a plane of positive height at two radii, with the larger radius normalised to one as in the proof of 3.7. [StationaryLayerSumStrict.v](theories/StationaryLayerSumStrict.v) sums the comparison over a finite weighted plane family and uses the nonintegral mass bound in the central-plane case. [QuasiMonotonicityRadiusBound.v](theories/QuasiMonotonicityRadiusBound.v) proves the bound \(M\lambda^{-n}\) for the normalised closed-ball mass from the mass bound on the larger open ball. Remark 3.10 supplies the radius reduction in 3.11 and 3.12. [MultilayerConeRadius.v](theories/MultilayerConeRadius.v) proves that the coefficient of an additional layer in 3.12(1) strictly decreases with its normalised height. The defining equation of the radius factor then excludes layers below that height. [QuasiMonotonicityIteration.v](theories/QuasiMonotonicityIteration.v) iterates the interval estimate on the overlapping geometric ranges \(\lambda^{j+2}r \le t \le \lambda^{j+1}r\) to reach every smaller radius. |
| 3.14 and Lemma 3.15, pp. 389–391 | [ApproximationStatement.v](theories/ApproximationStatement.v) states 3.15 exactly (`menne_3_15_statement`), with the projections and cylinders of 3.14, the bad set \(B\), the set \(H\) and the \(Q\) valued plane. Correction: the inclusions \(\sigma(A \cap \operatorname{spt}\mu) \subset \mathbf B(\sigma(a), h - \delta_4 r)\) in (2) and \(A \cap \operatorname{spt}\mu \subset H\) in (4) are stated for \(A \cap \operatorname{spt}\mu \cap \{x : \Theta^{*n}(\mu,x) > 0\}\). As printed they are false: for \(n = 2\), \(m = 1\), \(Q = 1\), \(r = h = 1\), \(T = \mathbf R^2 \times \{0\}\), \(x_0 = (0,0,4/5)\), let \(\mu\) be \(\mathscr H^2 \restriction T\) plus the spheres of radius \(4^{-k}\) centred at \(x_0 + 2^{-k} e_1\); the hypotheses hold, \(x_0 \in A \cap \operatorname{spt}\mu\) has density zero and \(\lvert\sigma(x_0)\rvert = 4/5 > h - \delta_4\) for \(\delta_4 = 2/5\). Menne's proof gives the corrected form. The proof of 3.15 uses the shared coarea and covering modules in `Menne2012/theories`: [Approximation315Balls.v](../Menne2012/theories/Approximation315Balls.v) (the points of \(A\), the inclusion of (4)), [Approximation315Height.v](../Menne2012/theories/Approximation315Height.v) (3.11 in open sets, the height bound of (2), the counting assertion), [Approximation315Function.v](../Menne2012/theories/Approximation315Function.v) (\(Y = X_1\) of Menne (2012), the function \(f\), its Lipschitz bound by Hall's theorem 2.14, part (1)), [Approximation315Graph.v](../Menne2012/theories/Approximation315Graph.v) (3.2 and 3.12 in open sets, (4)); all from the exact statements of 3.2, 3.4, 3.11, 3.12, 2.14 and Menne (2009), 2.5, with \(a\), \(r\) general. [Approximation315Null.v](../Menne2012/theories/Approximation315Null.v) proves \(\mathscr L^n(N) = 0\) (Federer 2.10.19(3), 2.10.11, 2.10.35 with Allard 3.5(1)(c)), the \(\mathscr L^n\) measurability of \(Y\) and \(Z\) (by Menne (2012), 5.2(2) and 5.5, as in its proof of 5.7(1), instead of Federer 3.2.22(3)), and reduces the first assertion of (5) to \(\overline Y \cap Z = \varnothing\). [Approximation315Defect.v](../Menne2012/theories/Approximation315Defect.v) proves the exact defect estimate of (3) from the fibre bounds. [Approximation315ClosureNull.v](../Menne2012/theories/Approximation315ClosureNull.v) proves both null-measure conclusions of (5) from the preceding estimates. [Approximation315TangentAll.v](../Menne2012/theories/Approximation315TangentAll.v) proves all four conclusions of (7) from the preceding graph identity and Lipschitz bound, using Allard 8.9(5) for the slope inequalities. [HeightLayerComparison.v](theories/HeightLayerComparison.v) and [HeightLayerLp.v](theories/HeightLayerLp.v) pass from the strict superlevel comparisons to the finite-exponent norm estimates, with the printed powers of the measure and threshold factors. [HeightLayerNorm.v](theories/HeightLayerNorm.v) identifies the powered integrals with the Lebesgue norms in the statement. [HeightLayerRestrictions.v](theories/HeightLayerRestrictions.v) proves the norm bound under a two-set cover up to a null set, as used in inequality (II). [Approximation315PlaneHeight.v](../Menne2012/theories/Approximation315PlaneHeight.v) proves both height estimates of (6). [Approximation315.v](../Menne2012/theories/Approximation315.v) proves all seven conclusions by instantiating the multilayer estimates with the checked Lemmas 3.2, 3.11 and 3.12. It also retains the canonical full-fibre set and function, the null base exception, the coarea inequality on those fibres and the mass bound around the positive fibre points for Menne (2012), 3.14 and 5.7. |

The multiplicity function specifies the coefficients of the source's
finite positive atomic current. The matching construction works with
any metric target. Menne takes a finite-dimensional Euclidean target
for 2.1 and the subsequent differentiability results.
[MultiplePointOrderRigidity.v](theories/MultiplePointOrderRigidity.v)
shows that pointwise domination of multiplicities at fixed total mass
implies equality. This identifies the fibre functions used in Menne
(2010), 3.15, and Menne (2012), 3.14.

The proof of Theorem 2.5(1) uses the maximum product metric to
choose the small pieces. This metric induces the Euclidean product
topology. It expresses Menne's cone exclusion by the equivalent
inequality between the vertical and horizontal distances. The sheets
use triples of natural numbers as indices, permitting empty sheets
for unused indices. The proof accepts any nonnegative Lipschitz bound,
including the least bound used in the paper.

[ConeLowerBound.v](theories/ConeLowerBound.v) proves 3.2 by
applying the positive-dimensional compactness theorem of Allard 6.4
to the already formalised rescaling and stationary-layer contradiction.

[StationaryLayerBallVolume.v](theories/StationaryLayerBallVolume.v) proves
the single-layer volume used in 3.7. It computes the Hausdorff measure
of a ball intersected with an affine plane and proves that the
corresponding spherical section has zero measure in positive dimension.
[StationaryLayerSupport.v](theories/StationaryLayerSupport.v) applies 3.1
to obtain finitely many layers on the chosen closed ball and their
positive integer multiplicities.
[StationaryLayerSphere.v](theories/StationaryLayerSphere.v) uses the
single-layer calculation to prove that the sphere has zero weight.
[StationaryLayerBallComparison.v](theories/StationaryLayerBallComparison.v)
computes the closed-ball mass from these layers and compares it with the
unit-ball mass, giving the strict density-ratio bound of 3.7.
[MovingBallMass.v](theories/MovingBallMass.v) proves convergence of
closed-ball mass from the weak open- and closed-set bounds and a null
limiting sphere. [MovingBallDensityRatio.v](theories/MovingBallDensityRatio.v)
divides by the positive intrinsic ball volume.
[StationaryLayerLocalCompactness.v](theories/StationaryLayerLocalCompactness.v)
uses Allard 6.4 and proves that stationarity, the common tangent direction
and the unit-ball mass bound persist along the weakly convergent subsequence.
[StationaryLayerRatioContinuity.v](theories/StationaryLayerRatioContinuity.v)
uses the local form of the stationary-layer formula and joint continuity in
the varifold and the radius. [StationaryRatioAttainment.v](theories/StationaryRatioAttainment.v)
approaches the supremum along a sequence and identifies it at a subsequential
limit. [StationaryLayerMaximum.v](theories/StationaryLayerMaximum.v) applies
Allard's theorem in positive dimension and proves the attained supremum is
strictly below \(M\), as well as the uniform bound used in 3.9. The proof
uses sequential compactness, which is sufficient for the supremising sequence.

[QuasiMonotonicity.v](theories/QuasiMonotonicity.v) proves Lemma 3.9
in positive varifold dimension. As in the paper, the proof first treats
the annulus \(\lambda^2r \le \rho \le \lambda r\). It rescales
counterexamples to the unit ball, takes a weak limit by Allard 6.4 and
uses the strict gap in 3.7 on the limiting annulus. It then applies the
annular estimate on concentric restrictions to reach every smaller radius.
The compactness argument makes explicit the exhaustion of the open ball
for the variation bound and the choice of a limiting comparison plane
for the tilt bound. Variation and tilt are expressed using the local
varifold and Grassmann bundle definitions, with the printed convention
\(0^0=1\) in the variation term.

[MultilayerStationaryLimit.v](theories/MultilayerStationaryLimit.v) proves
the final contradiction in the proof of 3.6 once the stationary integral
limit and the two bounds on the masses of its unions of balls are given.
[StationaryCentreBallMass.v](theories/StationaryCentreBallMass.v) applies
3.1 to identify both the exact mass in sufficiently small balls and the
mass of the central affine slice of the unit ball at each centre.
[MultilayerSmallBallSum.v](theories/MultilayerSmallBallSum.v) adds the
small-ball masses over disjoint balls, giving a natural-number density
for the union. The disjoint central slices of the unit balls then
contradict its upper mass bound. [MultilayerStationaryCone.v](theories/MultilayerStationaryCone.v)
also gives the corresponding disjoint central slice calculation for
the offset balls and strict cones in 3.11.

[MultilayerInitialDensity.v](theories/MultilayerInitialDensity.v) obtains
the initial lower mass bound from the finite sum of lower densities in
3.6. It uses closed balls of a slightly smaller common radius so they
are contained in the disjoint open balls of the comparison. The graph
of intersecting unit balls in [MultilayerBallComponents.v](theories/MultilayerBallComponents.v)
identifies the groups to translate and bounds their radii in terms of
the number of centres. [MultilayerCentreCompactness.v](theories/MultilayerCentreCompactness.v)
uses Federer 2.10.21 to pass to a nonempty Hausdorff limit with the
same bound on cardinality. [MultilayerMovingSetInclusion.v](theories/MultilayerMovingSetInclusion.v)
gives the moving-ball inclusions and the compact containment for the
strict cones in 3.11.

[MultilayerRadiusNormalisation.v](theories/MultilayerRadiusNormalisation.v)
rescales the lower density sum in the proof of 3.11.
[MultilayerOffsetGraph.v](theories/MultilayerOffsetGraph.v) bounds the
pairwise differences of the offsets. [MultilayerOffsetLimit.v](theories/MultilayerOffsetLimit.v)
preserves the closed pairwise inequalities under Hausdorff convergence and
proves that the limiting relation is still a graph.
[MultilayerConeLimitContradiction.v](theories/MultilayerConeLimitContradiction.v)
derives the terminal contradiction from the stationary central slices and
the mass comparisons for the ball and cone unions.

[MultilayerWeakCompactness.v](theories/MultilayerWeakCompactness.v)
selects a weakly convergent subsequence of ambient varifolds with
bounded total mass and records the weak bounds for their weights.
[MultilayerLocalLimit.v](theories/MultilayerLocalLimit.v) applies Allard
6.4 on relatively compact open restrictions and assembles integrality
and stationarity on the limiting open union. The compact test form of
the tilt argument in [WeakLimitFlatPlanes.v](theories/WeakLimitFlatPlanes.v)
identifies the limiting comparison plane on that union.
[MultilayerLocalContradiction.v](theories/MultilayerLocalContradiction.v)
applies the terminal argument of 3.6 to this local limit of finite mass.

[MultilayerMonotonicityStatement.v](theories/MultilayerMonotonicityStatement.v)
states 3.6. [MultilayerDensitySelection.v](theories/MultilayerDensitySelection.v)
and [MultilayerCentreSelection.v](theories/MultilayerCentreSelection.v)
select at most \(Q\) centres from the lower density sum using a positive
density bound on the support. [MultilayerFirstCrossing.v](theories/MultilayerFirstCrossing.v)
and [MultilayerCounterexampleRadius.v](theories/MultilayerCounterexampleRadius.v)
use 3.5 to choose a comparison radius that retains the lower bound at
every smaller radius. [MultilayerCounterexampleRestriction.v](theories/MultilayerCounterexampleRestriction.v)
restricts to the finite-mass open union and preserves the smaller closed
ball estimates.

[MultilayerPieceTransport.v](theories/MultilayerPieceTransport.v) and
[MultilayerHomothety.v](theories/MultilayerHomothety.v) transport the
integral varifold and the mass comparisons to unit scale.
[MultilayerRelocation.v](theories/MultilayerRelocation.v) places the
components along a normal line with enough separation to preserve the
transverse estimate. [MultilayerTranslatedSum.v](theories/MultilayerTranslatedSum.v)
adds the translated integral restrictions and uses locality for their
variation. [MultilayerUnionBounds.v](theories/MultilayerUnionBounds.v)
gives the scalar bounds on subsets covered by the finitely many unit balls.
[MultilayerMovingPlanes.v](theories/MultilayerMovingPlanes.v) selects a
limit of the comparison planes and transfers the tilt tests to it.
[MultilayerTiltMeasure.v](theories/MultilayerTiltMeasure.v) proves that the
tilt defines a Radon measure on the base and gives its change of variables
under the normalising homothety.

[MultilayerSupportDensity.v](theories/MultilayerSupportDensity.v) obtains
the support-point density estimate for 3.6 from 3.4 on every smaller
ball. [MultilayerUnitBallSmallness.v](theories/MultilayerUnitBallSmallness.v)
passes from closed balls of smaller radii to the open ball at the
comparison radius. [MultilayerRelocatedComponents.v](theories/MultilayerRelocatedComponents.v)
gives the disjoint translated components and the preimages of their
ball unions. [MultilayerTranslatedTilt.v](theories/MultilayerTranslatedTilt.v)
bounds the tilt tests of the finite sum by the sum of the component
bounds.

[MultilayerMovingBallMass.v](theories/MultilayerMovingBallMass.v) passes
the ball-union mass bounds through the Hausdorff and weak limits.
[MultilayerNormalisedContradiction.v](theories/MultilayerNormalisedContradiction.v)
uses this passage, the local integrality and stationarity, and the
flatness at the fixed comparison plane to rule out the normalised
sequence from the last part of the proof of 3.6.

[MultilayerMonotonicity.v](theories/MultilayerMonotonicity.v) proves
Lemma 3.6 in positive dimension and codimension. The proof selects
finitely many centres, takes the first crossing of the mass ratio,
rescales to the unit radius and translates the separate components.
[MultilayerFiniteNormalisation.v](theories/MultilayerFiniteNormalisation.v)
and [MultilayerRescaledSmallness.v](theories/MultilayerRescaledSmallness.v)
give the restricted and rescaled bounds.
[MultilayerUnitRelocation.v](theories/MultilayerUnitRelocation.v) uses
[MultilayerRelocatedMass.v](theories/MultilayerRelocatedMass.v) to preserve
the mass bounds and sum the small variation and tilt bounds.
[MultilayerVaryingSequence.v](theories/MultilayerVaryingSequence.v) takes
a convergent subsequence of comparison planes and transfers the tilt
estimates to the limiting plane. This replaces the printed choice of one
comparison plane before normalisation.

[MultilayerOffsetSimilarity.v](theories/MultilayerOffsetSimilarity.v)
transports the offsets and cone-union mass in 3.11 under the normalising
similarity. [MultilayerMovingConeMass.v](theories/MultilayerMovingConeMass.v)
uses compact containment and the weak lower inequality on open sets to
pass the upper mass bound to the limiting cone union. This applies when
the vertices, offsets and target radii move together.
[MultilayerLocalConeContradiction.v](theories/MultilayerLocalConeContradiction.v)
applies the cone contradiction to a varifold that is integral and
stationary on the open union. The finite extension by zero has the same
weights and first variation on that union.

[MultilayerOffsetCompactness.v](theories/MultilayerOffsetCompactness.v)
extracts a Hausdorff limit of the offset graphs. The bounds between
vertex and offset distances make the limit a function, and
[MultilayerOffsetLimitBounds.v](theories/MultilayerOffsetLimitBounds.v)
passes the offset length and tangency conditions to it.
[MultilayerNormalisedOffsetSequence.v](theories/MultilayerNormalisedOffsetSequence.v)
rules out the resulting sequence with bounded centres and a fixed
comparison plane by applying the ball and cone mass passages.
[MultilayerOffsetRadiusReduction.v](theories/MultilayerOffsetRadiusReduction.v)
uses 3.9 and 3.10 to shorten an outer ball to the sum of the offset and
target radii. [MultilayerPlaneAlignment.v](theories/MultilayerPlaneAlignment.v)
aligns two comparison planes by an orthogonal map, and
[MultilayerRelocatedConeMass.v](theories/MultilayerRelocatedConeMass.v)
preserves the cone-union mass when the unit-ball components are translated.

[MultilayerOffsetFiniteCentres.v](theories/MultilayerOffsetFiniteCentres.v)
uses 3.4 to find density thresholds at supported centres and extracts at
most \(Q\) centres attaining the required truncated density sum.
[MultilayerOffsetRestriction.v](theories/MultilayerOffsetRestriction.v)
restricts to the selected outer balls and obtains the inner-ball lower
bound from 3.6. [MultilayerNormaliseOffsetCounterexample.v](theories/MultilayerNormaliseOffsetCounterexample.v)
scales these data to unit outer radius.
[MultilayerOffsetRelocation.v](theories/MultilayerOffsetRelocation.v)
chooses the same translation for the centres and offsets in each
unit-ball component, preserving both slope bounds.
[MultilayerOffsetRadii.v](theories/MultilayerOffsetRadii.v) selects a
subsequence of radii with a positive limiting target radius.
[MultilayerUniformOffsetSmallness.v](theories/MultilayerUniformOffsetSmallness.v)
turns the sequence contradiction into a uniform smallness threshold.

[MultilayerOrthogonalPlanes.v](theories/MultilayerOrthogonalPlanes.v)
proves that an orthogonal change of coordinates has tangential Jacobian
one and preserves the Grassmannian distance.
[MultilayerOrthogonalVarifold.v](theories/MultilayerOrthogonalVarifold.v)
identifies its action as a pushforward on the Grassmann bundle.
[MultilayerOrthogonalVariation.v](theories/MultilayerOrthogonalVariation.v)
pulls back admissible vector fields and transfers the first-variation
bound to the rotated varifold.

[MultilayerRelocateOffsetCounterexample.v](theories/MultilayerRelocateOffsetCounterexample.v)
assembles the translated unit-ball components and preserves their ball
and cone masses. [MultilayerOrthogonalTangents.v](theories/MultilayerOrthogonalTangents.v)
and [MultilayerOrthogonalIntegral.v](theories/MultilayerOrthogonalIntegral.v)
transport the approximate tangent planes and integral multiplicities.
[MultilayerAlignOffsetCounterexample.v](theories/MultilayerAlignOffsetCounterexample.v)
rotates the normalised data to the fixed comparison plane.
[MultilayerVariableOffset.v](theories/MultilayerVariableOffset.v) proves
the full statement of Lemma 3.11 for positive dimension and codimension.
It reduces the parameters by monotonicity and combines the centre
selection, radius reduction, restriction, relocation and rotation with
the stationary limit contradiction.

[MultilayerHeightCentres.v](theories/MultilayerHeightCentres.v) uses the
positive integer densities in 3.12 to prove that there are at most
\(Q\) centres and that their lower densities sum to \(Q\).
[MultilayerHeightRadiusIteration.v](theories/MultilayerHeightRadiusIteration.v)
gives the zero-offset cone bound after a radius reduction and finds the
geometric range for the distance in 3.12(2).
[MultilayerParallelDisks.v](theories/MultilayerParallelDisks.v) computes
the sections of open and closed balls by parallel planes, and
[MultilayerConeHoles.v](theories/MultilayerConeHoles.v) identifies the
closed disk excluded by the strict cone in 3.12(1).
[MultilayerStationaryShiftedSphere.v](theories/MultilayerStationaryShiftedSphere.v)
translates the sphere-null result of 3.7 to each of the centre balls.
[MultilayerLocalStationaryExtension.v](theories/MultilayerLocalStationaryExtension.v)
extends the finite stationary integral limit by zero and preserves the
weight, stationarity and tangent information on the unit-ball union.
[MultilayerMovingClosedBalls.v](theories/MultilayerMovingClosedBalls.v)
passes a lower mass bound to the limiting union of moving closed balls.
[MultilayerNormalisedOffsetLimit.v](theories/MultilayerNormalisedOffsetLimit.v)
gives the stationary integral limit for normalised data with a fixed
comparison plane, using the compactness argument of 3.11.
[MultilayerAdditionalDisk.v](theories/MultilayerAdditionalDisk.v)
uses the residual cone mass to obtain the minimum height of an
additional parallel layer.
[MultilayerStationaryUnionBalls.v](theories/MultilayerStationaryUnionBalls.v)
computes the closed-ball union mass once the supported points of the
open union are on the central layers.
[MultilayerMovingPointSupport.v](theories/MultilayerMovingPointSupport.v)
uses the positive lower mass about a moving point to place its limit
in the measure support.
[MultilayerHeightClosedMass.v](theories/MultilayerHeightClosedMass.v),
[MultilayerHeightOrthogonalMass.v](theories/MultilayerHeightOrthogonalMass.v)
and [MultilayerHeightSimilarity.v](theories/MultilayerHeightSimilarity.v)
transport the cone and closed-ball masses through the normalisation.
[MultilayerHeightMassIteration.v](theories/MultilayerHeightMassIteration.v)
carries the estimate at bounded radius ratios to all the smaller
positive radii in 3.12(1).

[MultilayerHeightEstimate.v](theories/MultilayerHeightEstimate.v) proves
both conclusions of Lemma 3.12. The proof restricts to the finite union
of centre balls, translates each component, and aligns the comparison
plane before taking the stationary integral limit. The limit separates
the central layers from any additional support. It gives the mass and
point estimates when the radius or distance is a fixed positive fraction
of the target radius. For smaller fractions the proof uses the geometric
sequence of radii, with zero offset after the first step. It increases
the mass bound to (M+1) and uses smaller internal density margins and a
narrower cone for the iteration, including the endpoint (delta_1=1).

From the repository root, run `make Menne2010` to build this library and its dependencies.