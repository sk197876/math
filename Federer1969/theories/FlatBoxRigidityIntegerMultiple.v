(** Federer (1969), 4.2.3, p. 400, postscript of the third
    proposition, the step in R^m: if W is an open coordinate box in
    R^m, m>0, r is real and r (E^m restricted W) is rectifiable, then r
    is an integer.  By 4.1.7, p. 356, and 4.1.8, p. 362, the variation
    of r (E^m restricted W) is |r| L^m restricted W; hence its
    m dimensional density is |r| at every point of W (2.10.19, p. 181,
    and 2.10.35, p. 197).  Condition (5) of 4.1.28, p. 385, gives an
    integral density at ||r (E^m restricted W)|| almost all points, and
    such points lie in W when r<>0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentSlicesUP CurrentOpenAmbientVariationUP
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  EuclideanFundamentalCurrent EuclideanFundamentalCurrentVariation
  EuclideanCharacteristicRestriction EuclideanLebesgueDimensions
  EuclideanClosedBallVolume EuclideanBallVolume EuclideanOpenCoordinateBoxUP
  EuclideanOpenCoordinateBoxMeasure MeasureUP MeasureBasic MeasureRestriction
  MeasurePushforward MeasureAlmostUP TopologicalBorel IsotropyGroupTopology
  MetricClosedBalls
  MetricDensities PositiveRadiusLimitCongruence PartialFunctionUP
  SmoothCompactSet IntegralCurrentClassesUP RectifiableCurrentBasic
  RectifiableCurrentCharacterisationUP RectifiableCurrentCharacterisation
  AdmissibleDeformationRectifiableLocal FlatBoxRigidityBox
  FlatBoxRigidityScaledVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxIntegerMultiple.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable k : nat.
Local Notation m := k.+1.
Local Notation Y := (R_n R m).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation UT := (current_domain R m FullY).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation E := (@euclidean_fundamental_current R h2 m).
Local Notation hE := (@euclidean_fundamental_current_representable R h2 m).
Local Notation muE := (@NormalisedCurrent.measure R h2 m m FullY hFullY E hE).
Variables a b : Y.
Variable W : set Y.
Hypothesis hW : @is_euclidean_open_coordinate_box R m a b W.
Hypothesis hWm : measure_measurable Leb W.
Local Notation Q := (@euclidean_fundamental_restricted_current R h2 m W hWm).
Local Notation pre D := [set z : UT | D (set_val z)].

Let hQ : @is_integration_representable_current R h2 m m FullY hFullY Q :=
  @current_measurable_restriction_representable R h2 m m FullY hFullY E hE
    (pre W) (@euclidean_restriction_set_measurable R h2 m W hWm).

Local Notation muQ := (@NormalisedCurrent.measure R h2 m m FullY hFullY Q hQ).

(** Source for [flat_box_restricted_closed_ball_measure]:
    ||E^m restricted W||(B)=L^m(B) for every closed ball B contained
    in W, Federer 4.1.7, p. 356, and 4.1.8, p. 362. *)
Lemma flat_box_restricted_closed_ball_measure (x : Y) (s : R) :
  0 <= s -> @metric_closed_ball R YT x s `<=` W ->
  muQ (pre (@metric_closed_ball R YT x s)) =
    (euclidean_unit_ball_volume R m * s ^+ m)%:E.
Proof.
move=> hs hBall.
rewrite (current_measurable_restriction_variation hQ) /measure_restrict.
have hAmbient := @euclidean_fundamental_current_variation_ambient R h2 m hE.
have -> : pre W `&` pre (@metric_closed_ball R YT x s) =
    set_val @^-1` (@metric_closed_ball R YT x s).
  by apply/seteqP; split=> z /=; [case|move=> hz; split=> //; exact: hBall].
have := congr1 (fun nu => nu (@metric_closed_ball R YT x s)) hAmbient.
rewrite /measure_pushforward /= => ->.
exact: (euclidean_closed_ball_normalized_volume x hs).
Qed.

Let hPreBorel (D : set Y) : @closed YT D -> borel_set (pre D).
Proof.
move=> hD; apply: closed_borel_set.
exact: (@continuous_closedP UT YT set_val).1
  (@set_type_val_continuous YT FullY) _ hD.
Qed.

Variable r : R.
Hypothesis hr : r != 0.
Hypothesis hrQ : @is_integration_representable_current R h2 m m FullY hFullY
  (r *: Q).
Local Notation murQ :=
  (@NormalisedCurrent.measure R h2 m m FullY hFullY (r *: Q) hrQ).
Local Notation gammarQ :=
  (@CurrentOpenAmbientVariation.value R h2 m m FullY hFullY (r *: Q) hrQ).

(** Source for [flat_box_multiple_closed_ball_measure]:
    ||r (E^m restricted W)||(B)=|r| L^m(B) for every closed ball B
    contained in W, Federer 4.1.7, pp. 356-358. *)
Lemma flat_box_multiple_closed_ball_measure (x : Y) (s : R) :
  0 <= s -> @metric_closed_ball R YT x s `<=` W ->
  gammarQ (@metric_closed_ball R YT x s) =
    (`|r| * (euclidean_unit_ball_volume R m * s ^+ m))%:E.
Proof.
move=> hs hBall.
rewrite (@CurrentOpenAmbientVariation.laws R h2 m m FullY hFullY _ hrQ).
apply: (@flat_box_scaled_variation R h2 m m FullY hFullY Q hQ r hr hrQ).
  apply: current_slice_borel_set_measurable; apply: hPreBorel.
  exact: metric_closed_ball_closed.
exact: flat_box_restricted_closed_ball_measure.
Qed.

(** Source for [flat_box_multiple_density]: the m dimensional density
    of ||r (E^m restricted W)|| equals |r| at every point of W,
    Federer 2.10.19, p. 181, and 2.10.35, p. 197. *)
Lemma flat_box_multiple_density (x : Y) : W x ->
  partial_function_graph (@metric_density R YT m gammarQ) x (`|r|)%:E.
Proof.
move=> hx.
have [d [hd hBall]] := open_set_small_closed_balls (flat_box_open hW) hx.
have hEq s : 0 < s < d ->
    metric_ball_density m gammarQ x s = (fun _ : R => (`|r|)%:E) s.
  move=> /andP [hs hsd].
  rewrite /metric_ball_density (flat_box_multiple_closed_ball_measure (ltW hs)
    (hBall s hsd)).
  have hv : euclidean_unit_ball_volume R m * s ^+ m != 0.
    by rewrite gt_eqF //; exact: metric_ball_density_denominator_positive hs.
  by rewrite inver (negbTE hv) -EFinM mulfK.
have [hu hl] := positive_radius_limits_local_congr hd hEq.
have [cu cl] := positive_radius_limits_constant (`|r|)%:E.
by split; rewrite /upper_metric_density /lower_metric_density ?hu ?hl.
Qed.
End FlatBoxIntegerMultiple.

(** Source for [flat_box_almost_meets]: a property holding mu almost
    everywhere holds at some point of every set of positive mu
    measure, Federer 2.1.2, p. 54. *)
Lemma flat_box_almost_meets (R : realType) (I : choiceType)
    (mu : set I -> \bar R) (hm : is_measure mu) (P D : set I) :
  measure_almost_everywhere mu P -> (0 < mu D)%E -> exists x, D x /\ P x.
Proof.
move=> hP hD; apply: contrapT=> hNone.
have hSub : D `<=` ~` P by move=> x hx hPx; apply: hNone; exists x.
have := measure_mono hm hSub; rewrite hP=> hle.
by move: (lt_le_trans hD hle); rewrite ltxx.
Qed.

(** Source for [flat_box_restricted_multiple_integer]: if W is an
    open coordinate box in R^m, m>0, and r (E^m restricted W) is
    rectifiable, then r is an integer; this is the step in R^m of the
    postscript "if also T in R_m(R^n), then r_1,...,r_mu are integers"
    of Federer 4.2.3, p. 400, by 4.1.28(5), p. 385. *)
Theorem flat_box_restricted_multiple_integer (R : realType)
    (h2 : (1+1:R)!=0) k (a b : R_n R k.+1) (W : set (R_n R k.+1))
    (hW : @is_euclidean_open_coordinate_box R k.+1 a b W)
    (hWm : measure_measurable (@euclidean_lebesgue_measure R k.+1) W)
    (r : R) :
  @is_rectifiable_current R h2 k.+1 (fun _ => True)
    (fun (y : R_n R k.+1) (_ : True) => @norm_full_domain_interior R
      (R_n R k.+1) (inner_norm (@euclidean_inner_productP R k.+1)) y) k.+1
    (r *: @euclidean_fundamental_restricted_current R h2 k.+1 W hWm) ->
  exists z : int, r = z%:~R.
Proof.
move=> hRect.
case: (eqVneq r 0)=> [->|hr]; first by exists 0; rewrite mulr0z.
have hCompact : @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R k.+1)))
    (@current_support R h2 k.+1 _ _ k.+1
    (r *: @euclidean_fundamental_restricted_current R h2 k.+1 W hWm)).
  have [K hK] := hRect.
  exact: current_support_compact_bound (rectifiable_current_support hK).
have h5 := ((@federer_4_1_28 R h2 k.+1 k.+1 _ _ _ hCompact
  (ltn0Sn k)).2.2.2).1 hRect.
case: h5=> _ [hrQ [_ hAE]].
pose gamma := @CurrentOpenAmbientVariation.value R h2 k.+1 k.+1 _ _ _ hrQ.
pose mu := @NormalisedCurrent.measure R h2 k.+1 k.+1 _ _ _ hrQ.
have hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 k.+1 k.+1 _ _ _ hrQ)).
have [w hw] := open_coordinate_box_nonempty hW.
have [d [hd hBall]] := open_set_small_closed_balls (flat_box_open hW) hw.
have hd2 : 0 < d / 2 by rewrite divr_gt0.
have hd2d : d / 2 < d by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
pose B := @metric_closed_ball R (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R k.+1))) w (d / 2).
have hBW : B `<=` W := hBall _ hd2d.
have hPos : (0 < mu [set z | B (set_val z)])%E.
  have h := flat_box_multiple_closed_ball_measure hr hrQ (ltW hd2) hBW.
  rewrite (@CurrentOpenAmbientVariation.laws R h2 k.+1 k.+1 _ _ _ hrQ) in h.
  have -> : mu [set z | B (set_val z)] = (`|r| *
      (euclidean_unit_ball_volume R k.+1 * (d / 2) ^+ k.+1))%:E by exact: h.
  rewrite lte_fin mulr_gt0 ?normr_gt0 //.
  exact: (@metric_ball_density_denominator_positive R k.+1 (d / 2) hd2).
have [x [hxB hxG]] := flat_box_almost_meets hm hAE hPos.
have [v [q [_ [_ [hq [hDens _]]]]]] := hxG.
have hDensR := flat_box_multiple_density hW hr hrQ (hBW _ hxB).
have hqr : (q%:R : R) = `|r|.
  by apply: EFin_inj; exact: (partial_function_single_valued hDens hDensR).
case: (ltrgt0P r)=> [hpos|hneg|hz]; last by move: hr; rewrite hz eqxx.
- by exists q; rewrite -pmulrn hqr gtr0_norm.
- by exists (- q%:Z); rewrite mulrNz -pmulrn hqr ltr0_norm // opprK.
Qed.
