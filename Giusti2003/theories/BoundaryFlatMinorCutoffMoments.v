(** Giusti (2003), section 10.2, equations (10.29) and (10.31).
    Choose a single nonnegative cutoff at the flat face. Its normal
    derivative has a nonzero signed integral and each mixed test
    has a bounded quadratic moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanRankOneOperatorPairing FiniteCoordinates CoordinateProjection EuclideanScalarCoordinateMaps
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext InnerNorm InnerNormInequalities InnerMetric InnerProductUP
  HilbertFormCompactness RealMetricBackground RealNormUP NormMetric Hom
  NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormOpenDomainLaws NormDirectionalClassLoss CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator EllipticTestExtension EllipticCompactMinor EllipticMixedDirectionals
  SmoothCompactSet MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness Bilinear
  HomCompositionDeterminant PartialFunctionBasic MeasurableFunctionUP RadialHolderExtensionPolar
  ExtendedRealOrderLimit RealErrorOrderLimit
  EllipticRadiusCutoff CompactSupportFunctionUP NormClassOneDirectionalField NormClassZeroTopology
  EuclideanCoordinateMetric CoveringFamilyUP MetricClosedBalls NormMetricScaleContinuity EuclideanCoordinateSplit EuclideanBallVolume
  InnerNormedTopology BorelFunctionBasic BorelFunctionUP BorelRegularMeasureUP TopologicalBorel
  MeasurableIdentityCriterion MeasurableTotalBasic MeasureRestriction BorelFunctionUP
  EllipticL2SquaredIntegral EllipticGradientTestBound VectorDaniellPairingMeasurability
  FiniteMeasureBoundedNorm FiniteNormMetricPolish TotalScalarCutoff RestrictedTotalLone
  SobolevTaylorMeasurability MeasureStepIntegralIdentification TotalScalarMeasurability.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundarySquareRestriction DirichletVolumeLoadPassage BoundaryMeasurableScalarProduct
  DirichletFieldMeasurability.
From Giusti2003 Require Import BoundaryFlatMinorTestIdentity BoundaryMatchingTraceSubtraction BoundaryNormalCutoffIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFlatMinorCutoffMoments.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m).
Local Notation d := (@coordinate_basis R k).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation cube := (@giusti_10_20_full_cube R n).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation I W g b := (is_measure_integral (measure_restrict Leb W) (real_total_integrand g) b%:E).
Local Notation C1 f D := (is_norm_class_one_field NX NS setT f D).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation coord := (@euclidean_scalar_coordinate_map R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation rank := (@euclidean_rank_one_hom R m k).

Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation mh W f := (is_measure_measurable_function (measure_restrict Leb W)
  (partial_function_total (f : E -> HT))).
Local Notation sq f := (fun x => (NH (f x))^+2).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation trace := (@giusti_10_32_flat_trace R n k).
Local Notation Lim z := (extended_order_limit (fun a => (z a)%:E) 0).
Local Notation field := (@giusti_10_29_flat_minor_field R n k).

Local Notation ST := (real_norm_metric_space GS).
Local Notation B := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (inner_norm_real_norm hH).
Local Notation mass := ((2:R)^+n).
Local Notation Q1 := (Q 1).
Local Notation mu := (measure_restrict Leb Q1).
Local Notation hmu := (hm Q1).
Local Notation join y := (@euclidean_join R n (y,0)).
Local Notation Meas T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).

Theorem giusti_10_29_flat_minor_cutoff_moments :
  exists (psi : X -> R^o) (P : X -> Hom X R^o) (s L : R),
    C1 psi P /\ norm_class GX GS setT psi 2%N /\
    (forall x, ~ (cube 1) x -> P x = 0) /\ s < 0 /\
    I Q1 (fun x => P x (e ord0)) s /\ 0 <= L /\
    forall i j, mh Q1 (field P i j) /\ exists v, I Q1 (sq (field P i j)) v /\ 0 <= v <= L.
Proof.
have hr : (0:R) < 1/4 by lra.
have ht : (0:R) < 1/8 by lra.
have hab : (1/8:R) < 1/2-1/4 by lra.
have [psi [C [hPsi [hRange [hOne [hK [hSub [hC [_ hB]]]]]]]]] :=
  @elliptic_radius_cutoff_exists R m 0 (1/4) (1/2) (1/8) hr ht hab.
have [P hPsi1] := (@norm_class_firstP R X R^o NX NS GX GS setT psi).1 (hPsi 1%N).
pose K := @real_function_support R NT psi.
pose CK := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hK.
have hOff x : ~ (cube 1) x -> psi x = 0 /\ P x = 0.
  move=> hx.
  have hxK : ~ K x.
    move=> h; apply: hx=> i.
    have hi := @euclidean_coordinate_norm_bound R m i x.
    have hX := hSub x h.
    change (is_true (NX (x-0) < 1/2)) in hX; rewrite subr0 in hX.
    have hAbs : Num.norm (x i) < 1 by apply: le_lt_trans hi _; lra.
    by move: hAbs; rewrite ltr_norml.
  split; first exact: real_function_zero_off_support hxK.
  apply: (@norm_differential_zero_off_compact R X R^o NX NS GX GS CK psi P).
  - by move=> y hy; exact: (@real_function_zero_off_support R NT psi y hy).
  - by move=> y; exact: (@norm_class_one_differential R X R^o NX NS setT psi P hPsi1 y Logic.I).
  exact hxK.
have eN i : NX (e i) = 1 := @euclidean_coordinate_unit_norm R m i.
have hDP i x : Num.norm (P x (e i)) <= C.
  have h := hB x (P x) (@norm_class_one_differential R X R^o NX NS setT psi P hPsi1 x Logic.I) (e i).
  by rewrite eN mulr1 in h.
have hBorel U : borel_set U -> measure_measurable mu U.
  by move=> hU; apply: measure_restrict_measurable; exact: (borel_regular_borel_measurable hLeb (@euclidean_lebesgue_borel_regular R m) hU).
have hDir i : Meas ST (fun x => P x (e i)).
  have h0 := @norm_class_one_directional_continuous R X R^o NX NS GX GS setT psi P (e i) hPsi1.
  have hCont : continuous (fun x : NT => (P x (e i) : ST)).
    by move=> x; exact: (@norm_class_zero_continuous_at R X R^o NX NS GX GS setT _ x h0 Logic.I).
  have hB0 := borel_function_composition
    (continuous_borel_function (@euclidean_distribution_inner_to_norm R m)) (continuous_borel_function hCont).
  exact: (@sobolev_borel_total_measurable R E ST mu hmu hBorel _ hB0).
have [_ hVol] := @giusti_10_7_half_cube_volume R n 1 ltr01.
have hmT : mu setT = mass%:E by rewrite /measure_restrict setIT hVol mul1r mulr1.
have hM0 : is_measure_measurable_function mu (real_total_integrand (fun x => P x (e ord0))).
  exact: (@measurable_partial_real_embedding R E mu hmu _
    (@total_scalar_real_measurable R E mu hmu _ (hDir ord0))).
have hC0 := @finite_measure_constant_integral R E mu hmu mass C hmT.
have hI0 : I Q1 (fun _ => C) (C*mass).
  by apply: (measure_integral_graph_equivalent _ hC0)=> x z; rewrite real_total_integrand_graph.
have [s [hs _]] := @real_total_dominated_integral R E mu hmu _ _ _ hM0 hI0 (hDP ord0).
have hFace := @giusti_10_29_half_cube_normal_cutoff_integral R n psi P hPsi1 hOff s hs.
pose LebB := @euclidean_lebesgue_measure R n.
pose hmB := @euclidean_lebesgue_is_measure R n.
pose b := [set y : B | (inner_norm (@euclidean_inner_productP R n) y < 1/4)%R].
have eNorm (y : B) : Num.norm (y-(0:B)) = inner_norm (@euclidean_inner_productP R n) y.
  by rewrite inner_norm_topologyE subr0.
have eBall : b = [set y : B | Num.norm (y-(0:B)) < (1/4:R)].
  apply: funext=> y; apply: propext.
  change (is_true (inner_norm (@euclidean_inner_productP R n) y < (1/4:R)) <->
    is_true (Num.norm (y-(0:B)) < (1/4:R))).
  by rewrite eNorm.
have hB0 := @euclidean_ball_measure R n 0 (1/4) hr.
rewrite -eBall in hB0.
pose c := euclidean_unit_ball_volume R n*(1/4)^+n.
have hc : 0 < c := mulr_gt0 (@euclidean_unit_ball_volumeE R n).2 (exprn_gt0 n hr).
have hBM : measure_measurable LebB b.
  apply: (@borel_regular_borel_measurable R B LebB hmB (@euclidean_lebesgue_borel_regular R n)).
  apply: open_borel_set.
  have hEq : b = metric_open_ball (0:B) (1/4).
    apply: funext=> x; apply: propext.
    change (is_true (inner_norm (@euclidean_inner_productP R n) x < (1/4:R)) <->
      is_true (mdist (0:B) x < (1/4:R))).
    by rewrite inner_metric_distanceE sub0r inner_normN.
  by rewrite hEq; exact: metric_open_ball_open.
have hBt : measure_restrict LebB b setT = c%:E by rewrite /measure_restrict setIT /LebB /c; exact: hB0.
have hConst := @finite_measure_constant_integral R B (measure_restrict LebB b)
  (measure_restrict_is_measure hmB b) c (-1) hBt.
have hConst0 : is_measure_integral (measure_restrict LebB b)
    (real_total_integrand (fun _ => -1)) (-c)%:E.
  have eMass : (-1:R)*c = -c by rewrite mulN1r.
  rewrite eMass in hConst.
  apply: (@measure_integral_graph_equivalent R B (measure_restrict LebB b) _ _ _ _ hConst).
  by move=> y z; rewrite real_total_integrand_graph.
have hOpp := (@restricted_real_integral_cutoff_iff R B LebB hmB b _ _ hBM).1 hConst0.
have hsC : s <= -c.
  apply: (@elliptic_total_integral_le R B LebB hmB _ _ _ _ hFace hOpp)=> y.
  case: (pselect (b y))=> hy.
  - have hSq := @euclidean_join_norm R n y 0.
    rewrite !inner_norm_topologyE expr0n // addr0 in hSq.
    have hJ : NX (join y) = inner_norm (@euclidean_inner_productP R n) y.
      rewrite -!inner_norm_topologyE in hSq.
      move: (congr1 (@Num.sqrt R) hSq).
      by rewrite !sqrtr_sqr !ger0_norm ?inner_norm_nonnegative.
    have hP0 : NX (join y-0) <= 1/4 by rewrite subr0 hJ; exact: ltW hy.
    by rewrite (hOne _ hP0) total_scalar_cutoff_on // lexx.
  by rewrite total_scalar_cutoff_off // oppr_le0; exact: (andP (hRange _)).1.
have hc0 : -c < 0 by rewrite oppr_lt0.
have hs0 := le_lt_trans hsC hc0.
have hv j (i : 'I_n) : mh Q1 (field P i j).
  have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m) d (@coordinate_basisP R k).
  have hSep := @finite_norm_metric_separable R H NH G _ _ hBasis.
  have hSum := @giusti_10_1_measurable_field_sum R E H dot hH mu hmu hSep.
  have hScale := @giusti_10_1_measurable_scalar_product R E H dot hH mu hmu hSep.
  rewrite /giusti_10_29_flat_minor_field.
  have e0 : (fun x => P x (e ord0) *: rank (e (lift ord0 i)) (d j) -
    P x (e (lift ord0 i)) *: rank (e ord0) (d j)) =
      fun x => P x (e ord0) *: rank (e (lift ord0 i)) (d j) +
        P x (e (lift ord0 i)) *: (-rank (e ord0) (d j)).
    by apply: funext=> x; rewrite scalerN.
  rewrite e0; apply: hSum.
  - apply: hScale; first exact: hDir (ord0 : 'I_m).
    exact: (@measurable_total_constant R E HT mu hmu (rank (e (lift ord0 i)) (d j))).
  apply: hScale; first exact: hDir (lift ord0 i).
  exact: (@measurable_total_constant R E HT mu hmu (-rank (e ord0) (d j))).
pose L := (C+C)^+2*mass.
exists psi,P,s,L; split; first exact hPsi1.
split; first exact: hPsi.
split; first by move=> x hx; exact: (hOff x hx).2.
split; first exact hs0.
split; first exact hs.
split; first exact: mulr_ge0 (sqr_ge0 _) (exprn_ge0 _ (ler0n R 2)).
move=> i j; split; first exact: hv j i.
have hSq := (@elliptic_total_l2_squared_integral R E mu H dot hH (field P i j) hmu (hv j i)).1.
have hD2 := @finite_measure_constant_integral R E mu hmu mass ((C+C)^+2) hmT.
have hD20 : I Q1 (fun _ => (C+C)^+2) L.
  by apply: (measure_integral_graph_equivalent _ hD2)=> x z; rewrite real_total_integrand_graph.
have hPt x : Num.norm (sq (field P i j) x) <= (C+C)^+2.
  have rN l : NH (rank (e l) (d j)) = 1.
    rewrite euclidean_unit_rank_one_norm; last by rewrite euclidean_inner_basis /coordinate_basis ffunE eqxx.
    exact: euclidean_coordinate_unit_norm.
  rewrite (ger0_norm (sqr_ge0 _)) (ler_sqr (inner_norm_nonnegative hH _) (addr_ge0 hC hC)).
  apply: le_trans (inner_norm_triangle hH _ _) _.
  rewrite inner_normN !inner_normZ !rN !mulr1.
  exact: lerD (hDP ord0 x) (hDP (lift ord0 i) x).
have [v [hV hCap]] := @real_total_dominated_integral R E mu hmu _ _ _ hSq hD20 hPt.
exists v; split; first exact hV.
have hv0 := @total_integral_nonnegative R E mu _ _ hmu (fun x => sqr_ge0 (NH (field P i j x))) hV.
rewrite lee_fin in hv0.
by rewrite hv0 (le_trans (ler_norm _) hCap).
Qed.
End BoundaryFlatMinorCutoffMoments.
