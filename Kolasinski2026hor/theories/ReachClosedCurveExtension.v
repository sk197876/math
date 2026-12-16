(** MK2, Corollary 3.17. Extend the base curve and both
    of its derivative fields across the two endpoints.
    Use matching quadratic polynomials on the two
    exterior intervals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  RealMetricBackground SegmentAverage NormRegularity NormRegularityOperations
  NormClassZeroWhole NormClassZeroTopology NormDifferentialUP NormHigherCurveDerivativeUP
  LocalUniquenessExample NormMetricScaleContinuity EuclideanCoordinateMetric
  EuclideanCoordinateTopology EuclideanDistributionMeasureContext
  NormedCurveDerivativeUP RealCurveDerivativeUP LebesgueScalarMeasure
  MeasureUP MeasureAlmostUP MeasureAlmostBasic.
From MK2 Require Import ReachScalarPatch ReachVectorVelocity ReachCurveClassFromVelocity
  ReachGraphVelocityVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachClosedCurveExtension.
Variables (R : realType) (m : nat).
Local Notation U := (real_line_metric R).
Local Notation V := (R_n R m).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hV).
Local Notation GN := (inner_norm_real_norm hV).
Local Notation VM := (real_norm_metric_space GN).
Local Notation S := (fun z:R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation SM := (real_norm_metric_space GS).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1] : set U).
Local Notation AE F := (measure_almost_everywhere_on mu I F).
Local Notation Lip f L := (forall s t : U, N (f s-f t)<=L*`|s-t|).

Lemma mk2_closed_interval_conull_interior (P : set U) :
  (forall t : U, 0<t<1 -> P t) -> AE P.
Proof.
move=> hP.
have hN := measure_null_union hm (lebesgue_scalar_singleton (0:R))
  (lebesgue_scalar_singleton (1:R)).
apply: (@measure_null_subset R U mu hm _ _ _ hN)=> t [hIn hNot].
case: (pselect (t=0))=> he; first by left.
case: (pselect (t = 1))=> he'; first by right.
exfalso; apply: hNot; apply: hP.
have /andP [ht0 ht1] : 0<=t<=1 := hIn.
rewrite !lt_neqAle ht0 ht1 !andbT.
by apply/andP; split; apply/eqP=> h; [apply: he; symmetry|apply: he'].
Qed.

Local Lemma scalar_coordinate_velocity_near (f : U->V) :
  norm_class GS GN setT f 0%N ->
  forall (x : U) i eps, 0<eps ->
    exists d : R, 0<d /\ forall y : U, 0<=y<=1 -> `|y-x|<d -> `|f y i-f x i|<eps.
Proof.
move=> hf x i eps he.
have hC : continuous (fun s:U=>(f s i:U)).
  move=> s.
  have h := @norm_class_zero_continuous_at R R^o V S N GS GN setT f s
    (norm_class_continuous hf) Logic.I.
  exact: continuous_comp (continuous_comp (continuous_comp
    (@scalar_line_to_norm_continuous R s) h)
    (@euclidean_distribution_norm_to_inner R m (f s)))
    (@euclidean_coordinate_continuous R m i (f s)).
have hN := hC x _ (@nbhsx_ballx R U (f x i) eps he).
have [d hd hB] := (proj1 (metricType_numDomainType.nbhs_mdistP x _)) hN.
exists d; split=> // y _ hy.
have hdist : mdist x y<d by rewrite real_line_metric_distanceE distrC.
have hb := hB y hdist.
change (is_true (`|f x i-f y i|<eps)) in hb.
by rewrite distrC.
Qed.

Theorem mk2_closed_curve_class_two_extension (f v w : U->V) (L C : R) :
  0<=L -> 0<=C -> Lip f L -> Lip v C ->
  norm_class GS GN setT v 0%N -> norm_class GS GN setT w 0%N ->
  (forall t:U, 0<t<1 ->
    has_normed_curve_derivative N f t (v t) /\ has_normed_curve_derivative N v t (w t)) ->
  exists (F D A : U->V),
    norm_class GS GN setT F 2%N /\
    (forall t, has_norm_differential S N setT F t (scalar_coefficient_linear_map (D t))) /\
    (forall t, has_norm_differential S N setT D t (scalar_coefficient_linear_map (A t))) /\
    (forall t : U, 0<=t<=1 -> F t=f t /\ D t=v t /\ A t=w t).
Proof.
move=> hL hC hFL hVL hv hw hDer.
pose F (t:U) : V := [ffun i => mk2_scalar_endpoint_patch
  (fun t=>f t i) (fun t=>v t i) (w 0 i) (w 1 i) t].
pose D (t:U) : V := [ffun i => mk2_scalar_endpoint_patch
  (fun t=>v t i) (fun t=>w t i) 0 0 t].
pose A (t:U) : V := w (segment_clamp t).
have hCoordLip (g:U->V) B i : Lip g B -> forall s t, `|g s i-g t i|<=B*`|s-t|.
  move=> h s t.
  have hb := euclidean_coordinate_norm_bound i (g s-g t).
  by move: hb; rewrite !ffunE; move=> hb; exact: le_trans hb (h s t).
have hD1 i : AE [set t | has_real_curve_derivative (fun z=>f z i) t (v t i)].
  apply: mk2_closed_interval_conull_interior=> t ht.
  exact: mk2_coordinate_of_vector_derivative (hDer t ht).1.
have hD2 i : AE [set t | has_real_curve_derivative (fun z=>v z i) t (w t i)].
  apply: mk2_closed_interval_conull_interior=> t ht.
  exact: mk2_coordinate_of_vector_derivative (hDer t ht).2.
have hVel (t : U) i : D t i = mk2_scalar_endpoint_patch_velocity (fun z=>v z i) (w 0 i) (w 1 i) t.
  rewrite /D ffunE /mk2_scalar_endpoint_patch /mk2_scalar_endpoint_patch_velocity
    /mk2_quadratic_endpoint subr0 !mul0r !addr0.
  case: (t<0)=> //; by case: (1<t).
have hAcc (t : U) i : A t i = mk2_scalar_endpoint_patch_velocity (fun z=>w z i) 0 0 t.
  rewrite /A /mk2_scalar_endpoint_patch_velocity !mul0r !addr0.
  case: (ltP t 0)=> ht.
  - by rewrite /segment_clamp (max_l (ltW ht)) (min_r (@ler01 R)).
  - case: (ltP 1 t)=> ht1.
    + by rewrite /segment_clamp (max_r ht) (min_l (ltW ht1)).
    + have hIn : 0<=t<=1 by rewrite ht ht1.
      by rewrite (segment_clamp_id hIn).
have hFD t : has_normed_curve_derivative N F t (D t).
  apply: mk2_coordinate_derivatives_to_vector=> i.
  have hEq : (fun x=>F x i) = (fun x=>mk2_scalar_endpoint_patch
    (fun z=>f z i) (fun z=>v z i) (w 0 i) (w 1 i) x) by apply: funext=> x; rewrite /F ffunE.
  rewrite hEq hVel.
  exact: (@mk2_scalar_endpoint_patch_derivative R (fun z=>f z i) (fun z=>v z i)
    L (w 0 i) (w 1 i) hL (hCoordLip f L i hFL) (hD1 i)
    (fun x _=>@scalar_coordinate_velocity_near v hv x i) t).
have hDA t : has_normed_curve_derivative N D t (A t).
  apply: mk2_coordinate_derivatives_to_vector=> i.
  have hEq : (fun x=>D x i) = (fun x=>mk2_scalar_endpoint_patch
    (fun z=>v z i) (fun z=>w z i) 0 0 x) by apply: funext=> x; rewrite /D ffunE.
  rewrite hEq hAcc.
  exact: (@mk2_scalar_endpoint_patch_derivative R (fun z=>v z i) (fun z=>w z i)
    C 0 0 hC (hCoordLip v C i hVL) (hD2 i)
    (fun x _=>@scalar_coordinate_velocity_near w hw x i) t).
have hS : norm_class GS GS setT (@segment_clamp R : R^o->R^o) 0%N.
  apply/(@norm_class_zeroP R R^o R^o S S GS GS).
  refine (@norm_continuous_whole_class_zero R R^o R^o S S GS GS (@segment_clamp R) _)=> x.
  exact: continuous_comp (continuous_comp (@scalar_norm_to_line_continuous R x)
    (@segment_clamp_continuous R x)) (@scalar_line_to_norm_continuous R (segment_clamp x)).
have hAC := @norm_class_compose_on R R^o R^o V S S N GS GS GN setT setT
  (@segment_clamp R) w 0%N (fun _ _=>Logic.I) hS hw.
have hDC := @mk2_curve_class_from_velocity R V N GN D A 0%N hAC hDA.
have hFC := @mk2_curve_class_from_velocity R V N GN F D 1%N hDC hFD.
exists F,D,A; split=> //; split; first by move=> t; exact: mk2_curve_velocity_differential (hFD t).
split; first by move=> t; exact: mk2_curve_velocity_differential (hDA t).
move=> t ht.
have /andP [ht0 ht1] := ht.
have h0 : (t<0)=false by rewrite le_gtF.
have h1 : (1<t)=false by rewrite le_gtF.
split.
- apply/ffunP=> i; by rewrite /F ffunE /mk2_scalar_endpoint_patch h0 h1.
- split.
  + apply/ffunP=> i; by rewrite /D ffunE /mk2_scalar_endpoint_patch h0 h1.
  + by rewrite /A (segment_clamp_id ht).
Qed.
End ReachClosedCurveExtension.
