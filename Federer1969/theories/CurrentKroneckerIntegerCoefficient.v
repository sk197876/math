(** Federer (1969), 4.3.20, p. 463. The local coefficient
    of a rectifiable top current is integral, and a compact
    top-degree cycle in positive ambient dimension gives zero. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates NormOpenDomainLaws
  ExteriorGrading FiniteExteriorPowers
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue EuclideanBallVolume
  EuclideanClosedBallVolume MetricClosedBalls MetricOpenShrinking
  VitaliNonmeasurableSet CurrentSpaces CurrentBoundary CurrentSupportGeometry CurrentEvaluation
  CurrentSupportExtensionality CurrentSupportAgreement CurrentMassRepresentation
  CurrentMassBasic CurrentFiniteMassRepresentation CurrentIntegrationCriterion CurrentCoefficientNorms
  CurrentSimpleVectorEuclideanNorm
  CurrentDensityUP CurrentSummableDensityLocal CurrentLipschitzHausdorffDensity RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  AdmissibleDeformationRectifiableRestriction
  IntegerTangentDensityMassData RectifiableIntegerTangentEquivalence
  EuclideanTopScalarCoordinate EuclideanFundamentalCurrent EuclideanFundamentalCurrentPoint ZeroDimensionalCoefficients
  NormalTopCoefficient TopDensityOpenAlmostConstancy LocallyRectifiableZeroPoint
  BoundaryRectifiabilityTopDegree CurrentKroneckerConstancy
  HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP MeasureIntegralUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentKroneckerIntegerCoefficient.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X n := (R_n R n).
Local Notation N n := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN n := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation T n := (real_norm_metric_space (hN n)).
Local Notation Full n := (@setT (X n)).
Local Notation hFull n := (fun (x : X n) (_ : True) => @norm_full_domain_interior R (X n) (N n) x).
Local Notation C n k := (@current_space R h2 n (Full n) (hFull n) k).
Local Notation Spt n k := (@current_support R h2 n (Full n) (hFull n) k).
Local Notation F n := (@euclidean_fundamental_current R h2 n).
Local Notation L n := (@euclidean_lebesgue_measure R n).
Local Notation hL n := (@euclidean_lebesgue_is_measure R n).

(** Source for [current_kronecker_rectifiable_coefficient_zero]:
    the integer coefficient of a rectifiable point current,
    Federer 4.1.24, p. 381. The empty Euclidean product has
    unit Lebesgue mass at its sole point. *)
Theorem current_kronecker_rectifiable_coefficient_zero (Q : C 0%N 0%N)
    (a : X 0%N) (c : R) :
  @is_rectifiable_current R h2 0%N (Full 0%N) (hFull 0%N) 0%N Q ->
  ~ Spt 0%N 0%N (Q-c*:F 0%N) a -> @real_integers R c.
Proof.
move=> hQ hOff.
have hLoc : @is_locally_rectifiable_current R h2 0%N (Full 0%N) (hFull 0%N) 0%N Q.
  move=> x _; exists Q; split; first exact hQ.
  rewrite subrr.
  exact: ((@current_empty_support_iff_zero R h2 0%N 0%N (Full 0%N) (hFull 0%N) 0).2 erefl x).
have ea : a = 0 := zero_coordinate_vector a.
subst a.
have [O [k [_ [hO [_ hSupp]]]]] := @locally_rectifiable_zero_near_dirac R h2 0%N
  (Full 0%N) (hFull 0%N) Q 0 (Full 0%N) hLoc (@openT (T 0%N)) Logic.I
  (@subset_refl _ (Full 0%N)).
have hOff' : ~ Spt 0%N 0%N (Q-k%:~R*:F 0%N) 0.
  rewrite euclidean_fundamental_current_point=> hx.
  exact: ((hSupp 0 hx).2 hO).
exists k.
exact: (@current_kronecker_local_coefficient_unique R h2 0%N Q 0 _ _ hOff hOff').
Qed.

(** Source for [current_kronecker_rectifiable_coefficient_positive]:
    the integer assertion on p. 463 of Federer 4.3.20 in positive
    ambient dimension. Rectifiable current multiplicity is integral
    by 4.1.28, pp. 385–386, and the original local constant has that
    same multiplicity by 4.1.26, p. 384. *)
Theorem current_kronecker_rectifiable_coefficient_positive j (Q : C j.+1 j.+1)
    (a : X j.+1) (c : R) :
  @is_rectifiable_current R h2 j.+1 (Full j.+1) (hFull j.+1) j.+1 Q ->
  ~ Spt j.+1 j.+1 (Q-c*:F j.+1) a -> @real_integers R c.
Proof.
move=> hQ hOff.
pose n := j.+1.
pose hMass := (rectifiable_current_is_flat_finite_mass hQ).2.
have hCompact := rectifiable_current_compact_support hQ.
have hRect := (@rectifiable_integer_tangent_equivalence R h2 n n (Full n) (hFull n) Q
  (ltn0Sn j) hCompact).1 hQ.
have [B [g [_ [_ [_ [hOffB [hLp [hNorm [_ [hAction hInteger]]]]]]]]]] :=
  @integer_tangent_density_mass_data R h2 n n (Full n) (hFull n) Q hRect.
have [mass [_ eM]] := current_finite_mass_value hMass.
rewrite eM in hNorm.
have hField := @current_summable_density_locally_integrable R h2 n n
  (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) n)
  (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) n)
  (@current_area_hausdorff_measure_open_measurable R n n) g mass hLp.2.1.1 hNorm.
have eH : @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) n = L n.
  apply: funext=> A; exact: (@euclidean_hausdorff_spherical_lebesgue R n A).1.
rewrite eH in hField hAction hInteger.
pose r x := @euclidean_top_scalar_coordinate R h2 n (g x).
have hInteger' : measure_almost_everywhere (L n) [set x | @real_integers R (r x)].
  have hConull := (@measure_almost_everywhere_on_implication R (X n) (L n) B _).1 hInteger.
  apply: (measure_almost_everywhere_mono (hL n) _ hConull)=> x hx.
  case: (pselect (B x))=> hxB.
  - have [q [_ [_ [hq _]]]] := hx hxB.
    apply: (@euclidean_top_scalar_integer R h2 n (g x) q).
    by rewrite (@current_top_vector_euclidean_norm R h2 n (g x)).
  change (@real_integers R (r x)).
  rewrite /r (hOffB x hxB) (lin0 (hom_linear (@euclidean_top_scalar_coordinate R h2 n))).
  by exists 0%Z; rewrite mulr0z.
have eg : g = (fun x => r x *: @normal_top_unit_vector R n).
  apply: funext=> x; exact: (@euclidean_top_scalar_reconstruction R h2 n (g x)).
rewrite eg in hField hAction.
have [O [hO [ha [hOU hAgree]]]] :=
  @current_agreement_near_point R h2 n n (Full n) (hFull n) Q (c*:F n) a Logic.I hOff.
have hSupp := @current_support_difference_agreement R h2 n n (Full n) (hFull n)
  Q (c*:F n) O hO hAgree.
have hEqual := @top_density_open_almost_constant R h2 n r hField Q hAction O hO c
  (fun x hx => (hSupp x hx).2).
have hAll : measure_almost_everywhere_on (L n) O
    [set x | r x = c /\ @real_integers R (r x)].
  apply: (@measure_almost_everywhere_on_implication R (T n) (L n) O _).2.
  have hConull := (@measure_almost_everywhere_on_implication R (T n) (L n) O _).1 hEqual.
  apply: (measure_almost_everywhere_mono (hL n) _
    (measure_almost_everywhere_and (hL n) hConull hInteger'))=> x [he hi] hx.
  exact: (conj (he hx) hi).
apply: contrapT=> hc.
have hNull : L n O = 0%E.
  apply: (measure_null_subset (hL n) _ hAll)=> x hx.
  split; first exact: hx.
  move=> [he hi]; apply: hc.
  have hi' : @real_integers R (r x) := hi.
  by rewrite he in hi'.
have [eps [he hB]] := @metric_open_contains_closed_ball R (T n) O a hO ha.
have hNullB := measure_null_subset (hL n) hB hNull.
have hVol := @euclidean_closed_ball_normalized_volume R n a eps (ltW he).
change (L n (@metric_closed_ball R (T n) a eps) =
  (@euclidean_unit_ball_volume R n * eps^+n)%:E) in hVol.
rewrite hVol in hNullB.
have ha0 := (@euclidean_unit_ball_volumeE R n).2.
have hPos := mulr_gt0 ha0 (exprn_gt0 n he).
by move: hPos; rewrite -lte_fin hNullB ltxx.
Qed.

(** Source for [current_kronecker_positive_cycle_coefficient]:
    the final observation in Federer 4.3.20, p. 463, for positive
    dimension. The compact top-degree cycle vanishes by 4.1.10,
    p. 364. *)
Theorem current_kronecker_positive_cycle_coefficient j (Q : C j.+1 j.+1) c :
  @compact (T j.+1) (Spt j.+1 j.+1 Q) ->
  @current_boundary R h2 j.+1 j (Full j.+1) (hFull j.+1) Q = 0 ->
  ~ Spt j.+1 j.+1 (Q-c*:F j.+1) 0 -> c = 0.
Proof.
move=> hQ hBd hOff.
have e := @top_degree_cycle_zero R h2 j Q hQ hBd.
apply: (@current_kronecker_local_coefficient_unique R h2 j.+1 Q 0 c 0 hOff).
rewrite e scale0r subr0.
exact: (@current_empty_support_iff_zero R h2 j.+1 j.+1 (Full j.+1) (hFull j.+1) 0).2 erefl 0.
Qed.
End CurrentKroneckerIntegerCoefficient.
