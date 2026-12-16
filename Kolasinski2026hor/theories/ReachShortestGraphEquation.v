(** MK2, Corollary 3.17, equation (reach:energy).
    The minimum-length graph curve has continuous velocity
    and acceleration fields and satisfies the classical
    graph equation at every interior parameter. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  EuclideanHomOperator EuclideanBlockLinearMaps EuclideanCoordinateMetric FiniteCoordinates RealMetricBackground NormMetricScaleContinuity LocalUniquenessExample
  NormRegularity NormRegularityOperations NormClassZeroWhole NormClassZeroTopology
  NormDifferentialUP NormOpenDomainLaws NormDifferentialDirectional NormedCurveDerivativeUP CurveVariationUP LipschitzUP
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasurableNormedFunctionUP
  InnerConvex NormLinearDomainLaws.
From MK2 Require Import ReachCompactPaths ReachGraphCharts ReachPathVelocity
  ReachDerivativeFields ReachGraphMetric ReachGraphMetricClass ReachGraphMetricBounds ReachGraphMomentum
  ReachGraphInteriorRegularity ReachOperatorActions ReachDirectionalActionClass ReachGraphEnergyIdentity
  ReachGraphHessianSymmetry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachShortestGraphEquation.
Variables (R : realType) (m q : nat).
Local Notation U := (real_line_metric R).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation H := (Hom V W).
Local Notation B := (Hom V V).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation PX := (@euclidean_inner_product R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).
Local Notation GB := (@euclidean_operator_norm_is_norm R m m).
Local Notation NH := (@euclidean_operator_norm R m q).
Local Notation NB := (@euclidean_operator_norm R m m).
Local Notation VM := (real_norm_metric_space GV).
Local Notation E := (inner_metric_space hX).
Local Notation S := (fun z:R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation j := (@euclidean_last_injection_map R m q).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation G := (@mk2_graph_metric R m q).
Local Notation DG := (@mk2_graph_metric_derivative R m q).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation I := (`[0,1] : set U).

Local Lemma scalar_operator_coefficient_continuous (F : U->B) i k :
  norm_class GS GB setT F 0%N -> continuous (fun t:U=>(F t (e i) k:U)).
Proof.
move=> hF.
have hConst : norm_class GS GV setT (fun _=>e i) 0%N.
  apply: norm_class_constant=> t _; exact: norm_full_domain_interior.
have he := mk2_operator_action_class hF hConst.
have h := @mk2_coordinate_of_class_map R m R^o S GS setT _ 0%N k he.
move=> t.
have hC := @norm_class_zero_continuous_at R R^o R^o S S GS GS setT _ t
  (norm_class_continuous h) Logic.I.
exact: continuous_comp (@scalar_line_to_norm_continuous R t)
  (continuous_comp hC (@scalar_norm_to_line_continuous R (F t (e i) k))).
Qed.

Theorem mk2_shortest_graph_classical_equation (A : set V) (f : V->W)
    (D : V->H) (K : V->Hom V H) (a : V) (r d gamma Delta : R) (u : U->V) :
  let J := [set x : V | NV (x-a)<r] in
  let Q : set E := Iota f @` [set x:V | NV (x-a)<=r] in
  let b t : E := Iota f (u t) in
  0<=d -> d<r -> 0<=gamma -> 0<=Delta -> J `<=` A ->
  norm_class GV GH A D 1%N ->
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  (forall z, A z -> has_norm_differential NV NH A D z (K z)) ->
  (forall z, J z -> forall v, NW (D z v)<=gamma*NV v) ->
  (forall z, J z -> forall v w, NW (K z v w)<=Delta*(NV v*NV w)) ->
  (forall t, NV (u t-a)<=d) ->
  (forall s t, NV (u s-u t)<=d*`|s-t|) ->
  mk2_compact_path_family Q d b -> fine (curve_variation b 0 1)=d ->
  (forall L (z:U->E), 0<=L -> mk2_compact_path_family Q L z ->
    z 0=b 0 -> z 1=b 1 -> d<=fine (curve_variation z 0 1)) ->
  exists (v acc:U->V) (L:R), 0<=L /\
    (forall s t, NV (v s-v t)<=L*`|s-t|) /\
    norm_class GS GV setT v 0%N /\ norm_class GS GV setT acc 0%N /\
    forall t, 0<t<1 ->
      has_normed_curve_derivative NV u t (v t) /\
      has_normed_curve_derivative NV v t (acc t) /\
      forall w, PX (Diota (D (u t)) (acc t)+j (K (u t) (v t) (v t))) (Diota (D (u t)) w)=0.
Proof.
move=> J Q b hd hdr hg hDelta hJA hDC hD hK hDsize hKsize hU hULip hb hLen hMin.
pose g x := G (D x).
pose L := 2*gamma*Delta.
pose H0 := 1+gamma^+2.
have hL : 0<=L by rewrite /L !mulr_ge0 ?ler0n.
have hH0 : 0<=H0 by rewrite /H0 addr_ge0 ?ler01 ?exprn_ge0.
have hUin t : J (u t) := le_lt_trans (hU t) hdr.
have hUA t : A (u t) := hJA _ (hUin t).
have hGC : norm_class GV GB A g 1%N := mk2_graph_metric_class hDC.
have [H1 [hH1 hH1C]] := @mk2_class_directional_fields R V B NV NB GV GB A g 0%N hGC.
have hFormula z (hz : A z) w : H1 z w=DG (D z) (K z w).
  have [T [hT hTe]] := mk2_graph_metric_has_differential (hK z hz).
  have he := @norm_differential_unique R V B NV NB GV GB A g z (H1 z) T (hH1 z hz) hT.
  by rewrite he hTe.
have hMetric z (hz:J z) : NB (g z)<=H0 := mk2_graph_metric_uniform_bound hg (hDsize z hz).
have hDeriv z (hz:J z) i : NB (H1 z (e i))<=L.
  rewrite hFormula //; last exact: hJA.
  have h := @mk2_graph_metric_derivative_uniform_bound R m q (D z) (K z) gamma Delta
    hg hDelta (hDsize z hz) (hKsize z hz) (e i).
  by rewrite euclidean_coordinate_unit_norm mulr1 in h.
have hConvex : is_inner_convex J := @norm_open_ball_convex R V NV GV a r.
have hGL : forall x y, J x -> J y -> NB (g x-g y)<=L*NV (x-y).
  exact: (@mk2_graph_metric_lipschitz_bound R m q A J D K H1 gamma Delta
    hConvex hg hDelta (fun x hx=>hH1 x (hJA x hx)) (fun x hx=>hFormula x (hJA x hx)) hDsize hKsize).
have hUL : @is_metric_lipschitz_bound R [the metricType R of U]
    [the metricType R of VM] setT u d by split=> // x y _ _; exact: hULip.
have hUC : norm_class GS GV setT u 0%N.
  apply/(@norm_class_zeroP R R^o V S NV GS GV).
  refine (@norm_continuous_whole_class_zero R R^o V S NV GS GV u _)=> t.
  have hUC : continuous (u : U->VM) := @metric_fixed_lipschitz_continuous R U VM u d hd hULip.
  exact: continuous_comp (@scalar_norm_to_line_continuous R t) (hUC t).
have hCompose (F:V->B) (hF : norm_class GV GB A F 0%N) :
    norm_class GS GB setT (fun t=>F (u t)) 0%N.
  exact: (@norm_class_compose_on R R^o V B S NV NB GS GV GB setT A u F
    0%N (fun t _=>hUA t) hUC hF).
have hGcont i k : continuous (fun t:U=>(g (u t) (e k) i:U)).
  exact: scalar_operator_coefficient_continuous (hCompose g (norm_class_lower (leq0n _) hGC)).
have hHcont i k l : continuous (fun t:U=>(H1 (u t) (e i) (e k) l:U)).
  exact: scalar_operator_coefficient_continuous (hCompose (fun x=>H1 x (e i)) (hH1C (e i))).
have [v [hvM hv]] := @mk2_lipschitz_path_velocity R m u d hUL.
have hvI : measure_almost_everywhere_on mu I
    [set t | has_normed_curve_derivative NV u t (v t) /\ NV (v t)<=d].
  apply/(measure_almost_everywhere_on_implication _ _ _).
  apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hv)=> t ht _.
  exact ht.
have [P [C [hC [hPL [hPC [hPE hPD]]]]]] := @mk2_shortest_graph_momentum R m q
  A f D H1 a r d gamma H0 L u v hd hdr hg hH0 hL hJA hD hH1 hDsize hMetric hDeriv hGL
  hGcont hHcont hU hULip hb hLen hMin hvM.1 hvI.
have hGshift s t : NB (g (u s)-g (u t))<=(L*d)*`|s-t|.
  rewrite -mulrA; apply: le_trans (hGL _ _ (hUin s) (hUin t)) _.
  have h := ler_wpM2l hL (hULip s t).
  exact h.
have hV' : measure_almost_everywhere_on mu I [set t | has_normed_curve_derivative NV u t (v t)].
  apply: (measure_almost_everywhere_mono (measure_restrict_is_measure
    (lebesgue_scalar_is_measure R) I) _ hvI)=> t [ht _].
  exact ht.
have [w [acc [C0 [hC0 [hVL [hVC [hAcc hEq]]]]]]] := @mk2_graph_momentum_classical_velocity R m q
  A D H1 u v P d C (L*d) hd hC (mulr_ge0 hL hd) hULip hPL hUA hPC hDC hH1
  (fun i=>hH1C (e i)) hGshift hV' hPE hPD.
exists w,acc,C0; split=> //; split=> //; split=> //; split=> // t ht.
have [hUt [hWt hStationary]] := hEq t ht.
split=> //; split=> //.
apply: (@mk2_graph_energy_equation_normal R m q (D (u t)) (K (u t)) (w t) (acc t)).
- move=> s z.
  exact (@mk2_graph_operator_hessian_symmetric R m q A f D (u t) (K (u t)) hD (hK _ (hUA t)) z s).
- move=> y.
  have he := congr1 (fun z:V=>@euclidean_inner_product R m y z) hStationary.
  rewrite mk2_graph_momentum_rhs_pairing (hFormula (u t) (hUA t) (w t))
    (hFormula (u t) (hUA t) y) addrC in he.
  exact he.
Qed.
End ReachShortestGraphEquation.
