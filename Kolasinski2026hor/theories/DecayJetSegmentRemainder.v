(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    The first Taylor remainder for the Hessian along the
    segment of the two comparison gradients is uniform in
    the integration parameter on [0,1]. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality set_interval ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormRegularity NormDifferentialUP
  NormDifferentialLocal NormFirstTaylorCompactRemainder CompleteMetricUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic MeasureVectorIntegralUP MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic LebesgueScalarMeasure
  AdmissibleDeformationRectifiableRestriction.
From MK2 Require Import DecayJetOperatorAverage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetSegmentRemainder.
Variables (R : realType) (X Y Z : lmodType R).
Variables (NX : X -> R) (NY : Y -> R) (NZ : Z -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY) (hNZ : is_real_norm NZ).
Variables (U : set X) (A : set Y) (x : X).
Variable K : set (real_norm_metric_space hNY).
Variables (F G : X -> Y) (DF DG : Hom X Y) (Hess : Y -> Z) (DH : R -> Hom Y Z).
Local Notation segment t := (fun z => (1-t)*:G z+t*:F z).
Local Notation Dsegment t := ((1-t)*:DG+t*:DF).
Local Notation interval t := (0 <= t <= 1).

Theorem mk2_10_5_hessian_segment_uniform_remainder (C : R) :
  has_norm_differential NX NY U F x DF -> has_norm_differential NX NY U G x DG ->
  norm_class hNY hNZ A Hess 1%N -> compact K -> (K : set Y) `<=` A -> 0 <= C ->
  (forall t, interval t -> K (segment t x) /\
    has_norm_differential NY NZ A Hess (segment t x) (DH t) /\
    forall v, NZ (DH t v) <= C*NY v) ->
  forall e, 0 < e -> exists d, 0 < d /\ forall h, U (x+h) -> NX h < d ->
    forall t, interval t ->
      NZ (Hess (segment t (x+h))-Hess (segment t x)-(DH t) (Dsegment t h)) <= e*NX h.
Proof.
move=> diff_F diff_G smooth compact_K included C0 hessian e e0.
have blend (t : R) (a b : Y) (bound : R) : interval t -> NY a <= bound -> NY b <= bound ->
    NY ((1-t)*:a+t*:b) <= bound.
  move=> /andP[t0 t1] first second.
  have ct0 : 0 <= 1-t by rewrite subr_ge0.
  apply: le_trans (real_seminorm_triangle hNY.1 _ _) _.
  rewrite !(real_seminorm_scale hNY.1) (ger0_norm ct0) (ger0_norm t0).
  have h := lerD (@ler_wpM2l R (1-t) ct0 _ _ first) (@ler_wpM2l R t t0 _ _ second).
  by rewrite -mulrDl subrK mul1r in h.
have [Cf [Cf0 [rf [rf0 bound_F]]]] := @norm_differential_increment_bound R X Y NX NY hNY U F x DF diff_F.
have [Cg [Cg0 [rg [rg0 bound_G]]]] := @norm_differential_increment_bound R X Y NX NY hNY U G x DG diff_G.
pose L := Num.max Cf Cg.
have L0 : 0 < L by rewrite /L lt_max Cf0.
have half0 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have C1 : 0 < C+1 by rewrite ltr_wpDl.
pose inner_eps := (e/2)/(C+1).
pose outer_eps := (e/2)/L.
have ie0 : 0 < inner_eps by rewrite /inner_eps divr_gt0.
have oe0 : 0 < outer_eps by rewrite /outer_eps divr_gt0.
have [df [df0 rem_F]] := norm_differential_remainder diff_F ie0.
have [dg [dg0 rem_G]] := norm_differential_remainder diff_G ie0.
have [dh [dh0 rem_Hess]] := @norm_first_taylor_compact_remainder R Y Z NY NZ hNY hNZ A (K : set Y) Hess
  smooth compact_K included outer_eps oe0.
pose d := Num.min (Num.min rf rg) (Num.min (Num.min df dg) (dh/L)).
have d0 : 0 < d by rewrite /d !lt_min rf0 rg0 df0 dg0 divr_gt0 ?dh0 ?L0.
exists d; split=> // h Uh small t in_I.
move: small; rewrite /d !lt_min=> /andP[/andP[rf_h rg_h] /andP[/andP[df_h dg_h] dh_h]].
have hx0 : 0 <= NX h := real_seminorm_nonnegative hNX.1 h.
have Cf_le : Cf <= L by rewrite /L le_max lexx.
have Cg_le : Cg <= L by rewrite /L le_max lexx ?orbT.
pose delta := segment t (x+h)-segment t x.
have delta_eq : delta=(1-t)*:(G (x+h)-G x)+t*:(F (x+h)-F x).
  by rewrite /delta opprD addrACA !scalerBr.
have delta_le : NY delta <= L*NX h.
  rewrite delta_eq; apply: (blend t _ _ _ in_I).
  - exact: (le_trans (bound_G h Uh rg_h) (@ler_wpM2r R (NX h) hx0 _ _ Cg_le)).
  exact: (le_trans (bound_F h Uh rf_h) (@ler_wpM2r R (NX h) hx0 _ _ Cf_le)).
have delta_small : NY delta < dh.
  apply: le_lt_trans delta_le _.
  by move: dh_h; rewrite ltr_pdivlMr // mulrC.
have inner_residual : NY (delta-Dsegment t h) <= inner_eps*NX h.
  rewrite delta_eq hom_addE !hom_scaleE opprD addrACA -!scalerBr.
  exact: blend _ _ _ _ in_I (rem_G h Uh dg_h) (rem_F h Uh df_h).
have [at_base [diff_out bounded]] := hessian t in_I.
have outer_residual := rem_Hess (segment t x) delta at_base delta_small (DH t) diff_out.
have shift : segment t x+delta=segment t (x+h) by rewrite /delta addrC subrK.
rewrite shift in outer_residual.
have split_residual :
    Hess (segment t (x+h))-Hess (segment t x)-(DH t) (Dsegment t h) =
    (Hess (segment t (x+h))-Hess (segment t x)-(DH t) delta) +
      (DH t) (delta-Dsegment t h).
  have linear_difference : (DH t) (delta-Dsegment t h) = (DH t) delta-(DH t) (Dsegment t h).
    exact: (linB (hom_linear (DH t)) delta (Dsegment t h)).
  by rewrite linear_difference [RHS]addrA subrK.
rewrite split_residual; apply: le_trans (real_seminorm_triangle hNZ.1 _ _) _.
have first := le_trans outer_residual (@ler_wpM2l R outer_eps (ltW oe0) _ _ delta_le).
have outer_scale : outer_eps*(L*NX h)=(e/2)*NX h.
  by rewrite /outer_eps -mulrA (mulrA L^-1 L) mulVf ?gt_eqF // mul1r.
rewrite outer_scale in first.
have second := le_trans (bounded (delta-Dsegment t h)) (@ler_wpM2l R C C0 _ _ inner_residual).
have c_inner : C*inner_eps <= e/2.
  have equal : C*inner_eps = (C*(e/2))/(C+1) by rewrite /inner_eps mulrA.
  by rewrite equal ler_pdivrMr // (mulrC C (e/2)) mulrDr mulr1 lerDl ltW.
have balance := @ler_wpM2r R (NX h) hx0 _ _ c_inner.
rewrite mulrA in second.
have joined := lerD first (le_trans second balance).
by rewrite -mulrDl -(splitr e) in joined.
Qed.

End DecayJetSegmentRemainder.

Section DecayJetAveragedHessianDifferential.
Variables (R : realType) (X Y Z : lmodType R).
Variables (NX : X -> R) (NY : Y -> R) (NZ : Z -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY) (hNZ : is_real_norm NZ).
Variables (NH : Hom X Z -> R) (hNH : is_real_norm NH).
Local Notation W := (real_norm_metric_space hNZ).
Local Notation T := (real_norm_metric_space hNH).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1]%classic : set R).
Local Notation mu := (measure_restrict Leb I).
Local Notation measure_mu := (measure_restrict_is_measure LM I).
Variables (U : set X) (A : set Y) (x : X) (K : set (real_norm_metric_space hNY)).
Variables (F G : X -> Y) (DF DG : Hom X Y) (Hess : Y -> Z) (DH : R -> Hom Y Z).
Variable B : X -> Z.
Local Notation segment t := (fun z => (1-t)*:G z+t*:F z).
Local Notation coeff z t := (Hess (segment t z)).
Local Notation DP t := (hom_comp (DH t) ((1-t)*:DG+t*:DF)).
Local Notation operator_field := (partial_function_total (fun t : R => (DP t : T))).

Theorem mk2_10_5_hessian_segment_average_differential (C C' : R) (J : set T) (D : set W) :
  is_complete_metric_space [the metricType R of T] -> countable J -> dense J ->
  is_complete_metric_space [the metricType R of W] -> countable D -> dense D ->
  (forall (L : Hom X Z) h, NZ (L h) <= NH L*NX h) -> U x -> 0 <= C' ->
  has_norm_differential NX NY U F x DF -> has_norm_differential NX NY U G x DG ->
  norm_class hNY hNZ A Hess 1%N -> compact K -> (K : set Y) `<=` A -> 0 <= C ->
  (forall t, I t -> K (segment t x) /\ has_norm_differential NY NZ A Hess (segment t x) (DH t) /\
    (forall v, NZ (DH t v) <= C*NY v) /\ NH (DP t) <= C') ->
  is_measure_measurable_function Leb operator_field ->
  (forall z, U z -> is_measure_vector_integral mu (partial_function_total (fun t : R => (coeff z t : W))) (B z)) ->
  exists DB : Hom X Z, is_measure_vector_integral mu operator_field DB /\ NH DB <= C' /\
    has_norm_differential NX NZ U B x DB.
Proof.
move=> complete_H count_J dense_J complete_Z count_D dense_D evaluate Ux C'0 diff_F diff_G smooth compact_K included C0
  hessian measurable_DP averages.
have at_segment t : (0 <= t <= 1) -> K (segment t x) /\
    has_norm_differential NY NZ A Hess (segment t x) (DH t) /\ forall v, NZ (DH t v) <= C*NY v.
  move=> t01; have tI : I t by rewrite set_itvcc.
  have [in_K [derivative [cap _]]] := hessian t tI.
  by split=> //; split.
have smooth_average := @mk2_10_5_hessian_segment_uniform_remainder R X Y Z NX NY NZ hNX hNY hNZ U A x K
  F G DF DG Hess DH C diff_F diff_G smooth compact_K included C0 at_segment.
apply: (@mk2_10_5_average_of_bounded_operators R X Z NX NZ hNZ NH hNH U x
  (fun z t => coeff z t) (fun t => DP t) B C' J D complete_H count_J dense_J complete_Z count_D dense_D
  evaluate (real_seminorm_nonnegative hNX.1) Ux (norm_differential_interior diff_F) C'0 measurable_DP
  (fun t tI => (hessian t tI).2.2.2) averages).
move=> e e0; have [d [d0 bound]] := smooth_average e e0.
exists d; split=> // h Uh small.
apply: (measure_almost_everywhere_mono measure_mu _ (@measure_restrict_almost_everywhere_set R R Leb LM I))=> t tI.
have t01 : 0 <= t <= 1 by move: tI; rewrite set_itvcc.
by rewrite /mkset hom_compE; exact: bound h Uh small t t01.
Qed.

End DecayJetAveragedHessianDifferential.
