(** Kolasiński, Lemma 10.13(2). On one Lipschitz graph chart,
    pass from the set's finite-order approximations to its height
    map and cover almost all of the chart by smooth graphs. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness EuclideanRectangularAdjoint LipschitzUP LipschitzBasic
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP MeasurableFunctionUP PartialFunctionBasic
  HausdorffMeasure EuclideanLebesgueDimensions EuclideanHausdorffLebesgue EuclideanFullDensityCore
  EuclideanRectifiableNullImage LipschitzApproximatePartials NullLipschitzArea NormRegularity.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From Santilli2019d Require Import ApproximateSetDifferentiability ApproximateFunctionDifferentiability
  ApproximateValueMeasurability.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame DecaySheetRectifiability
  SetToFunctionTangent SmoothAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSmoothChart.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (X n) m).
Variables (S : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation G f := (fun x : X m => (j x+i (f x):X n)).
Local Notation P := (fun z : X n => (p z : X m)).
Variables (A : set (X n)) (D : set (X m)) (g : X m -> X l).
Local Notation T z := (measure_approximate_tangent_cone (hN n) (measure_restrict H A) m z).
Local Notation transverse := ([set z : X n | forall w, T z w -> p w = 0 -> w = 0]).
Local Notation approximate k := ([set z : X n | @santilli_3_8_at_dimension R n m k (1/2) A z]).

Theorem mk2_10_13_smooth_cover_in_chart (Lip : R) :
  (0 < m)%N -> (0 < l)%N -> mk2_8_2_projections S p q ->
  measure_measurable H A -> measure_measurable L D ->
  is_metric_lipschitz_bound setT g Lip -> G g @` D `<=` A ->
  measure_almost_everywhere_on H (G g @` D) transverse ->
  (forall k, (0 < k)%N -> measure_almost_everywhere_on H (G g @` D) (approximate k)) ->
  exists u : nat -> E m -> E l,
    (forall b, norm_class_all_orders (hN m) (hN l) setT (u b)) /\
    H ((G g @` D) `\` (\bigcup_b (G (u b) @` setT))) = 0%E.
Proof.
move=> m0 l0 frame measured_A measured_D lip_g contained ae_transverse ae_approximate.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have inverse x : P (G g x) = x.
  by rewrite (linD (hom_linear p)) pj pi0 addr0.
have lip_P : is_metric_lipschitz_bound setT P 1.
  split; first exact: (ler0n R 1).
  move=> x y _ _; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R m l S p q (mk2_8_2_projections_menne frame) (x-y)).1.
have pull_null (B : set (X n)) : H ((G g @` D) `\` B) = 0%E ->
    L (D `\` (G g @^-1` B)) = 0%E.
  move=> null_B.
  have zero := @null_hausdorff_lipschitz_image R (X n) (X m) P 1 m _ lip_P null_B.
  rewrite (euclidean_hausdorff_spherical_lebesgue _).1 in zero.
  apply: (measure_null_subset LM _ zero)=> x [Dx no_B].
  exists (G g x); last exact: inverse.
  by split; first exists x.
pose bad := (D `\` (G g @^-1` transverse)) `|`
  (\bigcup_k (D `\` (G g @^-1` (approximate k.+1)))).
have null_bad : L bad = 0%E.
  apply: measure_null_union; first exact: LM.
  - exact: pull_null ae_transverse.
  apply: (measure_null_countable_union LM (countableP [set: nat]))=> k _.
  exact: pull_null (ae_approximate k.+1 (ltn0Sn k)).
pose D' := D `\` bad.
have measured_D' := measure_measurable_difference LM measured_D (measure_null_measurable LM null_bad).
have [F [sub_F [null_F density_F]]] := euclidean_full_density_core_exists measured_D'.
have null_DF : L (D `\` F) = 0%E.
  have both := measure_null_union LM null_bad null_F.
  apply: (measure_null_subset LM _ both)=> x [Dx no_F].
  case: (pselect (bad x))=> bx; first by left.
  by right; split; first split.
have measured_F : measure_measurable L F.
  have same : F = D `\` (D `\` F).
    apply/seteqP; split=> x.
    - move=> Fx; have [Dx _] := sub_F x Fx.
      by split=> //; move=> [_ no_F].
    move=> [Dx no_out]; apply: contrapT=> not_F.
    by apply: no_out; split.
  have measured_bad := @measure_null_measurable R (X m) L LM (D `\` F) null_DF.
  rewrite {1}same.
  exact: (@measure_measurable_difference R (X m) L LM D (D `\` F) measured_D measured_bad).
have f_measured := euclidean_lipschitz_measurable (metric_lipschitz_of_bound lip_g).
have lip_F : is_metric_lipschitz_bound F g Lip.
  exact: metric_lipschitz_bound_restrict (fun _ _ => Logic.I) lip_g.
have graph_F : G g @` F `<=` A.
  by move=> z [x Fx <-]; apply: contained; exists x; have [Dx _] := sub_F x Fx.
have per_order k x : (0 < k)%N -> F x ->
    @santilli_2_3_approximately_differentiable R m l F g x k 0.
  move=> k0 Fx.
  have [Dx no_bad] := sub_F x Fx.
  have tr : transverse (G g x).
    by apply: contrapT=> no_tr; apply: no_bad; left; split.
  have ap : approximate k (G g x).
    case: k k0=> // k _.
    by apply: contrapT=> no_ap; apply: no_bad; right; exists k; last split.
  have alpha : 0 < (1/2:R) <= 1.
    apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
    by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
  exact: (@mk2_10_11_approximate_differentiability_from_set R m l k S p q F A g x Lip (1/2)
    l0 alpha frame measured_F measured_A f_measured lip_F Fx graph_F ap tr
    (santilli_2_11_metric_zero_density (density_F x Fx))).
have [u [smooth covers]] := @mk2_10_10_countable_smooth_agreement R m l F g
  m0 l0 measured_F f_measured per_order.
exists u; split; first exact smooth.
pose J := \bigcup_b [set x : X m | u b x = g x].
have null_X : L (D `\` J) = 0%E.
  apply: (measure_null_subset LM _ (measure_null_union LM null_DF covers))=> x [Dx no_J].
  case: (pselect (F x))=> Fx; first by right; split.
  by left; split.
have lip_G := mk2_9_15_sheet_chart_bound frame lip_g.
have null_Z := euclidean_lipschitz_null_image (metric_lipschitz_of_bound lip_G) null_X.
apply: (measure_null_subset measure_H _ null_Z)=> z [[x Dx <-] no_graph].
exists x=> //; split; first exact Dx.
move=> [b _ same]; apply: no_graph; exists b=> //.
by exists x=> //; rewrite same.
Qed.

End ComparisonSmoothChart.
