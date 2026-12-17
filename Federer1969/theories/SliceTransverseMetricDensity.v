(** Federer (1969), 4.3.11, p. 449: the transverse chart
    uses the actual pointwise multiplicity, the density of
    2.10.19, p. 181. At a chart point apply the two density
    bounds of 3.2.17, pp. 254–255, to charts whose distance
    distortion is arbitrarily close to one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype realfun lra.
From Federer Require Import HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground MetricClosedBalls MetricBiLipschitzUP
  EuclideanLebesgueDimensions EuclideanBiLipschitzUpperDensity EuclideanBiLipschitzLowerDensity
  EuclideanMetricDensityConverse CenteredBallRelations HausdorffMeasure MeasureUP MeasureBasic
  MeasureRestriction MeasureSetDensity MetricDensities PositiveRadiusLimitCongruence RealDilationSlack
  AdmissibleDeformationRectifiableLocal PartialFunctionUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MetricDensity.
Variable R : realType.
Variables m N : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation H := (@hausdorff_measure R Y m).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation hL := (@euclidean_lebesgue_is_measure R m).
Variables (A : set Y) (y : Y).
Local Notation mu := (measure_restrict H A).
Local Notation up := (@upper_metric_density R Y m mu y).
Local Notation low := (@lower_metric_density R Y m mu y).

(** Source for [slice_transverse_metric_density_bounds]: apply
    3.2.17, pp. 254–255, to a chart that contains a neighbourhood
    of the point in the manifold in Federer 4.3.11, p. 449. *)
Local Lemma slice_transverse_metric_density_bounds (l : R) (F : X->Y) (K : set X) (x : X) (O : set Y) :
  1<l -> nbhs x K -> open O -> O y ->
  @is_metric_bilipschitz_bound R X Y K F l -> F x=y ->
  (F @` K) `&` O = A `&` O ->
  (((l^+(m+m))^-1)%:E<=low /\ (up<=(l^+(m+m))%:E))%E.
Proof.
move=> hl hx hO hy hF eX eImg.
have [d hd hD] := (metricType_numDomainType.nbhs_mdistP x K).1 hx.
have hxK : K x.
  apply: (@hD x); by change (is_true (mdist x x<d)); rewrite mdistxx.
have hZero : partial_function_graph (@metric_density R X m (measure_restrict L (~` K))) x 0%E.
  have he r : 0<r<d -> @metric_ball_density R X m (measure_restrict L (~` K)) x r=0%E.
    move=> /andP [_ hr].
    have eB : (~` K) `&` (@metric_closed_ball R X x r)=set0.
      apply/seteqP; split=> z; last by move=> [].
      move=> [hn hz]; exact: (hn (hD z (le_lt_trans hz hr))).
    by rewrite /metric_ball_density /measure_restrict eB (measure_empty hL) mul0e.
  have [hU hLw] := @positive_radius_limits_local_congr R _ (fun _=>0%E) d hd he.
  have [e1 e2] := @positive_radius_limits_constant R 0%E.
  apply/metric_density_graph; by split; [exact: eq_trans hU e1|exact: eq_trans hLw e2].
have hRel := @euclidean_metric_zero_relative_zero_density R m (~` K) x hZero.
have hl0 : 0<l := lt_trans ltr01 hl.
have hLow := @euclidean_bilipschitz_lower_density R m N K F l x hF hl0 hxK hRel.
have hUp := @euclidean_bilipschitz_upper_density R m N K F l x hF hl0 hxK.
rewrite eX in hLow hUp.
have hEqi : measure_restrict (measure_restrict H (F @` K)) O = measure_restrict mu O.
  by apply: funext=> S; rewrite /measure_restrict !setIA eImg.
have [h1 h2] := @metric_density_open_restrict R Y m (measure_restrict H (F @` K)) O y hO hy.
have [h3 h4] := @metric_density_open_restrict R Y m mu O y hO hy.
rewrite hEqi in h1 h2.
by rewrite -h3 h1 -h4 h2.
Qed.

(** Source for [slice_transverse_metric_density_one]: a chart of
    arbitrarily small distortion gives unit Hausdorff density for
    the multiplicity formula of Federer 4.3.11, p. 449. *)
Theorem slice_transverse_metric_density_one :
  (forall l : R, 1<l -> exists (F : X->Y) (K : set X) (x : X) (O : set Y),
    nbhs x K /\ open O /\ O y /\ @is_metric_bilipschitz_bound R X Y K F l /\
    F x=y /\ (F @` K) `&` O=A `&` O) ->
  partial_function_graph (@metric_density R Y m mu) y 1%E.
Proof.
move=> hChart.
have hB l : 1<l -> (((l^+(m+m))^-1)%:E<=low /\ up<=(l^+(m+m))%:E)%E.
  move=> hl; have [F [K [x [O [hx [hO [hy [hF [eF eO]]]]]]]]] := @hChart l hl.
  exact: (@slice_transverse_metric_density_bounds l F K x O hl hx hO hy hF eF eO).
have hOrd := @metric_densities_ordered R Y m mu y.
have h2 : (1<(2:R)) by rewrite ltr1n.
have [hLow hUp] := @hB 2 h2.
have hPos : (0<low)%E by apply: lt_le_trans _ hLow; rewrite lte_fin invr_gt0 exprn_gt0 // ltr0n.
have hFinU : up \is a fin_num.
  rewrite (ge0_fin_numE (ltW (lt_le_trans hPos hOrd))).
  exact: le_lt_trans hUp (ltry _).
have hFinL : low \is a fin_num.
  rewrite (ge0_fin_numE (ltW hPos)).
  exact: le_lt_trans (le_trans hOrd hUp) (ltry _).
have hChoose t : 1<t -> exists l : R, 1<l /\ l^+(m+m)<t.
  move=> ht.
  have [l [hl hP]] := @real_positive_dilation_cost_slack R (m+m)%N 1 t ht.
  exists l; split=> //.
  by rewrite mul1r in hP.
have hU : (up<=1)%E.
  rewrite -{1}(fineK hFinU) lee_fin leNgt; apply/negP=> h.
  have [l [hl hP]] := @hChoose (fine up) h.
  have hLup := (@hB l hl).2.
  rewrite -{1}(fineK hFinU) lee_fin in hLup.
  by move: (lt_le_trans hP hLup); rewrite ltxx.
have hLo : (1<=low)%E.
  rewrite -{1}(fineK hFinL) lee_fin leNgt; apply/negP=> h.
  have hP0 : 0<fine low by move: hPos; rewrite -{1}(fineK hFinL) lte_fin.
  have ht : 1<(fine low)^-1 by rewrite invf_gt1.
  have [l [hl hP]] := @hChoose _ ht.
  have hLlo := (@hB l hl).1.
  rewrite -{1}(fineK hFinL) lee_fin in hLlo.
  have hp : 0<l^+(m+m) by rewrite exprn_gt0 //; exact: lt_trans ltr01 hl.
  have hN : fine low < (l^+(m+m))^-1.
    rewrite -div1r (ltr_pdivlMr _ _ hp) mulrC.
    by move: hP; rewrite -div1r (ltr_pdivlMr _ _ hP0).
  by move: (lt_le_trans hN hLlo); rewrite ltxx.
apply/(@metric_density_graph R Y m mu y 1%E); split; apply/eqP; rewrite eq_le.
- by rewrite hU (le_trans hLo hOrd).
by rewrite hLo (le_trans hOrd hU).
Qed.
End MetricDensity.
