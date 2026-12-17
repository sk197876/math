(** Federer (1969), 4.3.11, p. 449: the pulled back tests of
    the coordinate quotient have an error controlled by a
    uniform mass bound. Use the product box estimate
    from 2.6.5, p. 120, and the original contraction mass
    and support laws of 4.3.1, pp. 435–437. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanBlockNormTopology
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanHausdorffLebesgue EuclideanDistributionMeasureContext
  TopologicalProductMaps TopologicalBorel BorelRegularMeasureUP MeasureUP MeasureBasic MeasureAlmostBasic
  HausdorffMeasure InnerOwnNormTopology SmoothCompactSet
  CurrentSpaces CurrentDomain CurrentMassSealed FlatCurrentsUP FlatCurrentFinite
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws MeasureNullModification CurrentRadonSupport MeasurePushforward
  LipschitzUP MetricClosedBalls MapSliceBallForm MapSliceDefinition MapSliceSliceLaws
  MapSliceContinuity EuclideanBallVolume SlicePropertiesImageSlice
  SliceTransverseChartGrowth SliceTransverseQuotientMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallCaps.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k : nat.
Local Notation m := (n+k)%N.
Local Notation d := (k+n)%N.
Local Notation X a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation U := (fun _ : X m=>True).
Local Notation hU := (fun (x:X m) (_:True)=>@norm_full_domain_interior R (X m) (NX m) x).
Local Notation UT := (current_domain R m U).
Local Notation C a := (@current_space R h2 m U hU a).
Local Notation M a := (@CurrentMass.value R h2 m a U hU).
Local Notation spt a := (@current_support R h2 m U hU a).
Local Notation Leb a := (@euclidean_lebesgue_measure R a).
Local Notation hLeb a := (euclidean_lebesgue_is_measure R a).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation q := (@euclidean_last_block R n k).
Variable K : smooth_compact_set (hNX m) U.
Local Notation S := (smooth_compact_carrier K).
Variable T : C d.
Hypotheses (hTK : @is_flat_current_supported_in R h2 m d U hU K T)
  (hFinite : (M d T< +oo)%E)
  (hRep : @is_integration_representable_current R h2 m d U hU T)
  (hp : @is_locally_metric_lipschitz R (XT m) (XT n) U p).
Local Notation mu := (@NormalisedCurrent.measure R h2 m d U hU T hRep).
Local Notation gamma := (@CurrentOpenAmbientVariation.value R h2 m d U hU T hRep).
Let hTF : @is_flat_current R h2 m d U hU T := ex_intro _ K hTK.
Variables (L a : R) (z : X n).
Hypotheses (hLeast : @is_least_metric_lipschitz_constant R (XT m) (XT n) S p L)
  (ha : 0<=a) (hDom : forall A, A `<=` S -> (gamma A<=a%:E*Leb m A)%E).
Local Notation Kq := (q @` S).
Local Notation c := (a*fine (Leb k Kq)).
Local Notation B r := (@metric_closed_ball R (IT n) z r).
Local Notation E r := [set x : UT | @metric_closed_ball R (XT n) z r (p (set_val x))].
Local Notation Q r := (@map_slice_ball_quotient R h2 m n k U hU p hp T hTF z r).
Local Notation cap := (L^+n*c).

(** Source for [slice_transverse_coordinate_ball_growth]:
    the normalized volume of the first-block ball is bounded
    uniformly in Federer 4.3.11, p. 449. *)
Lemma slice_transverse_coordinate_ball_growth r : 0<r ->
  (mu (E r)<=(c*(euclidean_unit_ball_volume R n*r^+n))%:E)%E.
Proof.
move=> hr.
have hS := smooth_compact_is_compact K.
have hSI : @compact (IT m) S.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hS.
  have ee : ((fun x : XT m=>(x:IT m)) @` S)=S.
    by apply/seteqP; split=> x; [move=> [u hu <-]|move=> hx; exists x].
  by rewrite ee in h.
have hQc : continuous (fun x : IT m=>(q x:IT k)).
  move=> x; exact: (continuous_comp (@euclidean_block_split_continuous R n k x)
    (@second_projection_continuous (IT n) (IT k) (@euclidean_block_split R n k x))).
have hKq : @compact (IT k) Kq := continuous_compact (continuous_subspaceT hQc) hSI.
have hKqm := borel_regular_borel_measurable (hLeb k) (euclidean_lebesgue_borel_regular R k)
  (closed_borel_set (compact_closed (@metric_hausdorff R (IT k)) hKq)).
have hKqf := @euclidean_compact_finite R k Kq hKq.
have hGamma := @current_open_ambient_variation_measure R h2 m d U hU T hRep.
have hId : @is_metric_lipschitz_bound R (IT m) (IT m) S id 1.
  split; first exact: ler01.
  by move=> x y _ _; rewrite mul1r.
have hSId : S `<=` id @` S by move=> x hx; by exists x.
have hSOn x : S x -> Kq (q x) by move=> h; exists x.
have hCompare (A : set (IT m)) : A `<=` S -> (gamma A<=a%:E*@hausdorff_measure R (IT m) m A)%E.
  by move=> hA; rewrite (euclidean_hausdorff_spherical_lebesgue A).1; exact: hDom hA.
have hB := @slice_transverse_chart_ball_growth R m n k p id S Kq S gamma a 1
  ha hId hKqf hKqm hSId (fun _ _=>erefl _) hSOn hCompare z r hr.
have hCarried := @current_open_ambient_variation_carried R h2 m d U hU T hRep.
have hSK := @flat_current_supported_support R h2 m d U hU K T hTK.
have hNull : gamma (~` S)=0%E.
  exact: (@measure_null_subset R (XT m) gamma hGamma _ _ (fun x hx hsp=>hx (hSK x hsp)) hCarried).
have hSame : gamma (p @^-1` B r)=gamma ((p @^-1` B r) `&` S).
  apply: (@measure_null_modification_value R (XT m) gamma hGamma _ _ (~` S) hNull).
  move=> x hx; have hxS : S x by apply: contrapT=> h; exact: hx h.
  by split=> [hxB|[hxB _]]; first split.
have hImage : gamma (p @^-1` B r)=mu (E r).
  rewrite (@current_open_ambient_variation_actual R h2 m d U hU T hRep) /measure_pushforward.
  congr mu; apply/seteqP; split=> x;
    by rewrite /metric_closed_ball /= real_norm_metric_distanceE inner_metric_distanceE.
move: hB; by rewrite expr1n mulr1 -hSame hImage -mulrA.
Qed.

(** Source for [slice_transverse_coordinate_ball_caps]: the
    uniform mass and support needed to carry the specified-level
    limit through the chart in Federer 4.3.11, p. 449. *)
Theorem slice_transverse_coordinate_ball_caps (P : C k) :
  @is_map_slice_at R h2 m n k U hU p hp T hTF z P ->
  0<=cap /\ (M k P<=cap%:E)%E /\
  forall r, 0<r -> (M k (Q r)<=cap%:E)%E /\ spt k (Q r) `<=` S.
Proof.
move=> hAt.
have hc : 0<=c := mulr_ge0 ha (fine_ge0 (measure_nonnegative (hLeb k) _)).
have hL := (least_metric_lipschitz_bound hLeast).1.
split; first exact: mulr_ge0 (exprn_ge0 n hL) hc.
split.
- exact: (@slice_transverse_mass_at_level R h2 m n k U hU p hp K T hTK hFinite hRep L hLeast z
    c 1 P hc ltr01 (fun r hr _=>@slice_transverse_coordinate_ball_growth r hr) hAt).
move=> r hr; split.
- exact: (@slice_transverse_quotient_mass_bound R h2 m n k U hU p hp K T hTK hFinite hRep L hLeast z
    c r hc hr (@slice_transverse_coordinate_ball_growth r hr)).
have hB := @map_slice_ball_form_baire R h2 n z r.
have hZ := @federer_4_3_1_flat R h2 m n U hU p hp k K T hTF (@map_slice_ball_form R h2 n z r) hB hTK.
apply: (@flat_current_supported_support R h2 m k U hU K (Q r)).
exact: (@slice_flat_member_scale R h2 m k U hU K (euclidean_unit_ball_volume R n*r^+n)^-1 _ hZ).
Qed.
End BallCaps.
