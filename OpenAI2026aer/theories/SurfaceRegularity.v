(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    A stationary integral varifold supported locally in a surface
    of class two is regular there. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear InnerProductUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates
  EuclideanSubmanifoldUP EuclideanRectangularAdjoint NormCoordinateSystemUP
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  InnerNormTopologyAdapters NormBoundedLinearTopology EuclideanHomInnerCharts
  MetricSubsetBackground MetricClosedBalls RealMetricBackground HomInner
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureSupport
  BorelRegularMeasureUP TopologicalBorel HausdorffMeasure HausdorffClosedCoverAgreement
  EuclideanLebesgueDimensions EuclideanLinearJacobian CurrentMapDifferential
  EllipticSystemForms HolderConstant SummableRealFunctionUP MeasureSubsetIntegral.
From Allard Require Import AllardHomInnerProduct AllardFiniteTangentProjector
  AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity
  AllardCompactnessStatement AllardLocalFirstVariation AllardBesicovitchMeasures.
From MK2 Require Import Section8LemmaSetting AreaIntegrand.
From OpenAI2026aer Require Import ContainedWeight ChartCoordinates CoordinateGradient
  GraphIntegral GraphVariation VerticalTest AreaSmoothness.
From Federer Require Import CriticalManifoldClassLaws FiniteInnerSmoothSubmanifoldUP
  NormClassZeroTopology NormOpenDomainLaws NormLinearDomainLaws.
From OpenAI2026aer Require Import RegularityStatement ChartPatch PatchMultiplicity
  ChartRestriction SurfaceConstancy SmallSlope OrthogonalChart GraphStraightening.
From OpenAI2026aer Require Import GraphEquation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SurfaceRegularity.
Variables (R : realType) (n m : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Variable U : set (X n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation Ha := (@hausdorff_measure R (X n) m).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : @allard_local_total_first_variation R n m U V U = 0%E).
Variables (S O : set (X n)) (b : X n).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (oo : open O) (ou' : O `<=` U)
  (carried : O `&` measure_support mu `<=` S)
  (ob : O b) (sb : measure_support mu b).

(** Source for [aer_constant_patch]: blueprint ce:constancy,
    first paragraph. Retain the mass equality on subsets of a
    neighbourhood for the vertical variations. *)
Lemma aer_constant_patch :
  (m <= n)%N ->
  exists (W : set (X n)) (c : R),
    [ /\ open W, W b, W `<=` O, 0 < c &
      forall Z, Z `<=` S `&` W -> mu Z = (c%:E * Ha Z)%E ].
Proof.
move=> mn.
have ps := @carried b (conj ob sb).
have [W [A [phi [psi [ow wb wo chart]]]]] := aer_chart_in_open surface ps oo ob.
have [C [M [_ cm dc dm]]] := aer_chart_derivatives chart.
have ap := norm_coordinate_forward_range chart wb.
have [P [B [cp [pa [op connectedB bz bp]]]]] :=
  aer_chart_ball (norm_class_continuous (norm_coordinate_class_backward chart) ap).1.
have wu := subset_trans wo ou'.
have sub : W `&` measure_support mu `<=` S.
  by move=> y [wy sy]; apply: carried; split=> //; exact: wo.
pose W0 := W `&` (phi @^-1` B).
have [ow0 w0w w0b patch _] := aer_chart_patch chart pa op bz bp.
rewrite (norm_coordinate_base_inverse chart ps wb) in w0b.
have [c [c0 law]] := aer_chart_patch_mass chart cm dc dm surface mn ou integral ow wu sub
  stationary cp pa op connectedB bz bp.
have rect := aer_chart_patch_rectifiable chart dm cp pa op bz bp.
have [q [q0 eqn]] := aer_patch_multiplicity ou integral ow0 w0b sb rect c0 law.
exists W0,c; split=> //.
- exact: subset_trans w0w wo.
- by rewrite eqn ltr0n.
move=> Z subZ; rewrite (law Z (subset_trans subZ (@subIsetr _ _ _))) patch.
have same : (S `&` W0) `&` Z = Z.
  by apply/seteqP; split=> [y [_ zy]|y zy] //; split=> //; exact: subZ.
by rewrite same.
Qed.
End SurfaceRegularity.
Section GraphRegularity.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Variable U : set (X n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation Ha := (@hausdorff_measure R (X n) m).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : @allard_local_total_first_variation R n m U V U = 0%E).
Variables (S O : set (X n)) (b : X n).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (oo : open O) (ou' : O `<=` U)
  (carried : O `&` measure_support mu `<=` S)
  (ob : O b) (sb : measure_support mu b).

(** Source for [aer_graph_regularity]: blueprint ce:constancy,
    last paragraph. Take a small graph in the open set on which
    the multiplicity is constant. *)
Theorem aer_graph_regularity : @aer_regular_points R n m U V b.
Proof.
have mn := leq_addr l m.
have ps := @carried b (conj ob sb).
have [Y [c [oy yb yo cp mass]]] :=
  aer_constant_patch ou integral stationary surface oo ou' carried ob sb mn.
have [W [A [T [p [q [psi [[ow [wb wy]] frame chart cf zero]]]]]]] :=
  @aer_orthogonal_chart R m l S Y b (ltn0Sn k) surface ps oy yb.
have [eta [he regular]] := aer_area_smoothness R k l.
have [B [op bp ba holder small]] :=
  aer_small_slope cf (norm_coordinate_forward_range chart wb) zero he.
pose W0 := W `&` (p @^-1` B).
have [ow0 local_chart] := aer_chart_shrink chart op ba.
have w0b : W0 b := conj wb bp.
have w0y : W0 `<=` Y := subset_trans (@subIsetl _ _ _) wy.
have w0o := subset_trans w0y yo.
have w0u := subset_trans w0o ou'.
have local_sub : W0 `&` measure_support mu `<=` S.
  by move=> y [hy sy]; apply: carried; split=> //; exact: w0o.
have eqn := aer_graph_equation frame local_chart ou integral stationary surface ow0
  w0u local_sub cp (fun Z subZ => mass Z (subset_trans subZ (setIS w0y))).
have interior x (bx : B x) := (norm_domain_interior_neighbourhood (GN m) B x).2
  ((inner_norm_openP (IP m) B).1 op x bx).
have local_cf := norm_class_open_restriction ba interior (norm_class_lower (leqnSn 1) cf).
have smooth := regular B _ op local_cf holder small eqn.
have full := aer_smooth_graph frame local_chart smooth.
have incl : W0 `&` measure_support mu `<=` S `&` W0.
  by move=> y hy; split; [exact: local_sub|exact hy.1].
exact: (aer_smooth_support_regular mn ou integral stationary ow0 w0u incl w0b sb full).
Qed.
End GraphRegularity.
Section Corollary75.
Variable R : realType.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).

(** Source for [aer_corollary_7_5]: OpenAI (2026), Corollary 7.5,
    blueprint ce:constancy. The centre need only be of class two.
    It suffices that it contain the support near the given point. *)
Theorem aer_corollary_7_5 n m :
  (0 < m <= n)%N ->
  forall (U : set (X n)) (V : set (@metric_subset R (grassmann_bundle R n m)
    ((@grassmann_bundle_point R n m) @^-1` U)) -> \bar R)
    (S O : set (X n)) (b : X n),
  open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  @is_euclidean_submanifold R n m 2 S -> open O -> O `<=` U ->
  O `&` measure_support (local_varifold_weight V) `<=` S ->
  O b -> measure_support (local_varifold_weight V) b -> @aer_regular_points R n m U V b.
Proof.
case: m=> // k /andP[_ mn].
have [l hn] : exists l, n = (k.+1+l)%N.
  by exists (n-k.+1)%N; rewrite addnC subnK.
rewrite hn=> U V S O b ou integral stationary surface oo sub carried ob sb.
exact: (aer_graph_regularity ou integral stationary surface oo sub carried ob sb).
Qed.
End Corollary75.
