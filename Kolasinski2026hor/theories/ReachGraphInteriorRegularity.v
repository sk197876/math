(** MK2, Corollary 3.17, equation (reach:energy).
    Upgrade the weak graph equations to the classical
    first and second derivatives of the shortest path. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric EuclideanHomOperator
  NormMetricScaleContinuity LocalUniquenessExample RealMetricBackground SegmentAverage NormDifferentialUP
  NormRegularity NormRegularityOperations NormClassZeroWhole NormClassZeroTopology NormDifferentialUP
  NormedCurveDerivativeUP LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction.
From MK2 Require Import ReachDerivativeFields ReachGraphMetric ReachGraphMetricInverse
  ReachGraphInverseLipschitz ReachGraphMomentum ReachGraphRhsClass ReachOperatorActions
  ReachDirectionalActionClass ReachVectorVelocity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphInteriorRegularity.
Variables (R : realType) (m q : nat).
Local Notation U := (real_line_metric R).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation H := (Hom V W).
Local Notation B := (Hom V V).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hV).
Local Notation GN := (inner_norm_real_norm hV).
Local Notation VM := (real_norm_metric_space GN).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation GO := (@euclidean_operator_norm_is_norm R m m).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).
Local Notation S := (fun z:R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation SM := (real_norm_metric_space GS).
Local Notation G := (@mk2_graph_metric R m q).
Local Notation e := (@coordinate_basis R m).
Local Notation RHS := (@mk2_graph_momentum_rhs R m).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hmu := (@lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1] : set U).
Local Notation nu := (measure_restrict mu I).
Local Notation hn := (measure_restrict_is_measure hmu I).
Local Notation AE F := (measure_almost_everywhere_on mu I F).
Local Notation Lip f L := (forall s t : U, N (f s-f t)<=L*`|s-t|).

Local Lemma lipschitz_base_curve_class_zero (f : U->V) L :
  0<=L -> Lip f L -> norm_class GS GN setT f 0.
Proof.
move=> hL hLip.
apply/(@norm_class_zeroP R R^o V S N GS GN).
refine (@norm_continuous_whole_class_zero R R^o V S N GS GN f _)=> t.
have hF : continuous (f : U->VM).
  apply: (@metric_fixed_lipschitz_continuous R U VM f L hL)=> x y.
  exact: hLip x y.
exact: continuous_comp (@scalar_norm_to_line_continuous R t) (hF t).
Qed.

Theorem mk2_graph_momentum_classical_velocity (A : set V)
    (D : V->H) (DG : V->Hom V B) (u v P : U->V) (L C B0:R) :
  let g x := G (D x) in
  0<=L -> 0<=C -> 0<=B0 -> Lip u L -> Lip P C ->
  (forall t, A (u t)) -> (forall t, P (segment_clamp t)= P t) ->
  norm_class GN GH A D 1%N ->
  (forall x, A x -> has_norm_differential N ON A g x (DG x)) ->
  (forall i, norm_class GN GO A (fun x=>DG x (e i)) 0%N) ->
  (forall s t, ON (g (u s)-g (u t))<=B0*`|s-t|) ->
  AE [set t | has_normed_curve_derivative N u t (v t)] ->
  AE [set t | g (u t) (v t)= P t] ->
  AE [set t | has_normed_curve_derivative N P t (RHS (DG (u t)) (v t))] ->
  exists (v0 a : U->V) (L0:R), 0<=L0 /\ Lip v0 L0 /\
    norm_class GS GN setT v0 0%N /\ norm_class GS GN setT a 0%N /\
    (forall t:U, 0<t<1 ->
      has_normed_curve_derivative N u t (v0 t) /\
      has_normed_curve_derivative N v0 t (a t) /\
      DG (u t) (v0 t) (v0 t)+g (u t) (a t)=RHS (DG (u t)) (v0 t)).
Proof.
move=> g hL hC hB0 hULip hPLip hUA hClamp hD hG hDG hGLip hVAE hEq hPD.
have [inv [hInvC hInv]] := @mk2_graph_metric_inverse_class R m q A D 1%N hD.
pose F t := inv (u t) (P t).
pose M := N (P 0)+C.
have hM : 0<=M by rewrite /M addr_ge0 ?inner_norm_nonnegative.
have hPBound t : N (P t)<=M.
  have h := hPLip (segment_clamp t) 0.
  have /andP [hs0 hs1] := segment_clamp_range t.
  rewrite hClamp subr0 (ger0_norm hs0) in h.
  have hT := inner_norm_triangle hV (P 0) (P t-P 0).
  rewrite addrC subrK in hT.
  apply: le_trans hT _.
  rewrite /M lerD2l.
  by apply: le_trans h _; rewrite -{2}(mulr1 C) (ler_wpM2l hC).
have hCL : 0<=C+B0*M by rewrite addr_ge0 ?mulr_ge0.
have hFL : Lip F (C+B0*M) :=
  @mk2_graph_velocity_from_lipschitz_momentum R m
    (fun s=>g (u s)) (fun s=>inv (u s)) P B0 M C hB0 hM hC hGLip
    (fun s=>hInv (u s)) hPBound hPLip.
have hFC := lipschitz_base_curve_class_zero hCL hFL.
have hUC := lipschitz_base_curve_class_zero hL hULip.
have hPC := lipschitz_base_curve_class_zero hC hPLip.
have hOldF : AE [set t | v t=F t].
  apply: (measure_almost_everywhere_mono hn _ hEq)=> t ht.
  change (v t=inv (u t) (P t)).
  by rewrite -ht (hInv (u t)).1.
have hUF : AE [set t | has_normed_curve_derivative N u t (F t)].
  have hBoth := measure_almost_everywhere_and hn hVAE hOldF.
  apply: (measure_almost_everywhere_mono hn _ hBoth)=> t [hvel hSame].
  change (v t=F t) in hSame.
  change (has_normed_curve_derivative N u t (F t)).
  by rewrite -hSame.
have hU' t (ht : 0<t<1) : has_normed_curve_derivative N u t (F t).
  apply: (@mk2_lipschitz_path_continuous_velocity R m u F L hL hULip hUF _ t ht).
  move=> x.
  have h0 := @norm_class_zero_continuous_at R R^o V S N GS GN setT F x (norm_class_continuous hFC) Logic.I.
  exact: continuous_comp (@scalar_line_to_norm_continuous R x) h0.
pose hp t := RHS (DG (u t)) (F t).
have hHp : norm_class GS GN setT hp 0%N.
  apply: mk2_graph_momentum_rhs_class hFC=> i.
  exact: (@norm_class_compose_on R R^o V B S N ON GS GN GO setT A
    u (fun x=>DG x (e i)) 0%N (fun t _=>hUA t) hUC (hDG i)).
have hPDer : AE [set t | has_normed_curve_derivative N P t (hp t)].
  have hBoth := measure_almost_everywhere_and hn hPD hOldF.
  apply: (measure_almost_everywhere_mono hn _ hBoth)=> t [ht he].
  change (v t=F t) in he.
  change (has_normed_curve_derivative N P t (hp t)).
  by rewrite /hp -he.
have hP' t (ht : 0<t<1) : has_normed_curve_derivative N P t (hp t).
  apply: (@mk2_lipschitz_path_continuous_velocity R m P hp C hC hPLip hPDer _ t ht).
  move=> x.
  have h0 := @norm_class_zero_continuous_at R R^o V S N GS GN setT hp x (norm_class_continuous hHp) Logic.I.
  exact: continuous_comp (@scalar_line_to_norm_continuous R x) h0.
have [DI [hDI hDIC]] := @mk2_class_directional_fields R V B N ON GN GO A inv 0%N hInvC.
pose acc t := DI (u t) (F t) (P t)+inv (u t) (hp t).
have hAcc : norm_class GS GN setT acc 0%N.
  apply: norm_class_add.
  - apply: mk2_operator_action_class hPC.
    apply: mk2_directional_action_class hFC=> i.
    exact: (@norm_class_compose_on R R^o V B S N ON GS GN GO setT A
      u (fun x=>DI x (e i)) 0%N (fun t _=>hUA t) hUC (hDIC (e i))).
  - apply: mk2_operator_action_class hHp.
    exact: (@norm_class_compose_on R R^o V B S N ON GS GN GO setT A u inv
      0%N (fun t _=>hUA t) hUC (norm_class_lower (leq0n _) hInvC)).
exists F,acc,(C+B0*M); split=> //; split=> //; split=> //; split=> // t ht.
have hInv' := @mk2_metric_field_along_curve_derivative R m A inv u t (F t) (DI (u t))
  (hU' t ht) (hDI (u t) (hUA t)).
have hF' := @mk2_operator_action_curve_derivative R m (fun x=>inv (u x)) P t
  (DI (u t) (F t)) (hp t) hInv' (hP' t ht).
split; first exact: hU'.
split; first exact hF'.
have hG' := @mk2_metric_field_along_curve_derivative R m A g u t (F t) (DG (u t))
  (hU' t ht) (hG (u t) (hUA t)).
have hZ := @mk2_operator_action_curve_derivative R m (fun x=>g (u x)) F t
  (DG (u t) (F t)) (acc t) hG' hF'.
have he : (fun x=>g (u x) (F x)) = P.
  by apply: funext=> x; rewrite /F (hInv (u x)).2.1.
rewrite he in hZ.
exact (@punctured_norm_limit_unique R V N GN (fun h=>h^-1 *: (P (t+h)-P t))
  (DG (u t) (F t) (F t)+g (u t) (acc t)) (hp t) hZ (hP' t ht)).
Qed.
End ReachGraphInteriorRegularity.
