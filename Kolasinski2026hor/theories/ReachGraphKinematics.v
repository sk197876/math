(** MK2, Corollary 3.17. The energy equation makes the
    shortest graph path geodesic. Continuity gives the
    pointwise speed and acceleration bounds on [0,1]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology num_normedtype.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  NormMetricContinuity NormMetricScaleContinuity LocalUniquenessExample EuclideanBlockNorms EuclideanBlockLinearMaps
  EuclideanHomOperator FiniteCoordinates RealMetricBackground CurveVariationUP NormDifferentialUP NormDifferentialChain NormDifferentialScalar NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormClassZeroTopology NormLinearIsometryInverse NormedCurveDerivativeUP
  EuclideanSubmanifoldUP TangentConeUP NormalConeUP LebesgueScalarMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic LipschitzUP RelativeClassUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import BendingCurves ShapeOperatorContraction.
From MK2 Require Import ReachCompactPaths ReachGraphCharts ReachGraphCurvature
  ReachGraphAcceleration ReachGraphVelocityVariation ReachPathSpeed ReachClosedIntervalDensity ReachGraphRhsClass
  ReachRectangularCurveAction ReachDirectionalActionClass ReachGraphCurveExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphKinematics.
Variables (R : realType) (m q : nat).
Local Notation U := (real_line_metric R).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation H := (Hom V W).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation PX := (@euclidean_inner_product R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).
Local Notation NH := (@euclidean_operator_norm R m q).
Local Notation XM := (real_norm_metric_space GX).
Local Notation E := (inner_metric_space hX).
Local Notation S := (fun z:R^o=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation j := (@euclidean_first_injection_map R m q).
Local Notation j' := (@euclidean_last_injection_map R m q).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation I := (`[0,1] : set U).
Local Notation J := (`]0,1[ : set U).
Local Notation Dc := (@mk2_interval_curve_derivative R (m+q) 0 1).
Local Notation rel := (@norm_class_relative R R^o X S NX GS GX).
Local Notation Tan M z := (norm_tangent_cone NX M z).

Lemma mk2_closed_shortest_graph_kinematics (A : set V) (Q : set E) (f : V->W)
    (D : V->H) (K : V->Hom V H) (u v acc : U->V) d C Delta :
  let b t : E := Iota f (u t) in
  norm_class GV GW A f 2%N -> norm_class GV GH A D 1%N ->
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  (forall z, A z -> has_norm_differential NV NH A D z (K z)) ->
  (forall i, norm_class GV GH A (fun x=>K x (e i)) 0%N) ->
  (forall z, A z -> forall v w, NW (K z v w)<=Delta*(NV v*NV w)) ->
  0<=d -> 0<=C -> 0<=Delta -> (forall t, A (u t)) -> norm_class GS GV setT u 0%N ->
  (forall s t, NV (u s-u t)<=d*`|s-t|) -> (forall s t, NV (v s-v t)<=C*`|s-t|) ->
  norm_class GS GV setT v 0%N -> norm_class GS GV setT acc 0%N ->
  (forall t, 0<t<1 ->
    has_normed_curve_derivative NV u t (v t) /\ has_normed_curve_derivative NV v t (acc t) /\
    forall w, PX (Diota (D (u t)) (acc t)+j' (K (u t) (v t) (v t))) (Diota (D (u t)) w)=0) ->
  mk2_compact_path_family Q d b -> fine (curve_variation b 0 1)=d ->
  rel I I b 2%N /\
  (forall t, I t -> NX (Dc b t)=d /\ NX (Dc (Dc b) t)<=Delta*d^+2) /\
  forall t, I t -> Tan (Iota f @` A) (b t) (Dc b t).
Proof.
move=> b hF hDC hD hK hKC hKBound hd hC hDelta huA huC huL hvL hv ha hEq hb hLen.
have [hRel hDer] := @mk2_graph_closed_interval_curve_fields R m q A f D K u v acc d C
  hF hD hK (fun t _=>huA t) hd hC huL hvL hv ha
  (fun t ht=>conj (hEq t ht).1 (hEq t ht).2.1).
pose g t := Diota (D (u t)) (v t).
pose a t := Diota (D (u t)) (acc t)+j' (K (u t) (v t) (v t)).
have hG : norm_class GS GH setT (fun t=>D (u t)) 0%N.
  exact: (@norm_class_compose_on R R^o V H S NV NH GS GV GH setT A u D 0%N
    (fun t _=>huA t) huC (norm_class_lower (leq0n _) hDC)).
have hJ := @norm_linear_isometry_bounded R V X NV NX j (@euclidean_first_injection_norm R m q).
have hJ' := @norm_linear_isometry_bounded R W X NW NX j' (@euclidean_last_injection_norm R m q).
have hGraphField (w:U->V) (hw : norm_class GS GV setT w 0%N) :
    norm_class GS GX setT (fun t=>Diota (D (u t)) (w t)) 0%N.
  have he : (fun t=>Diota (D (u t)) (w t))=(fun t=>j (w t)+j' (D (u t) (w t))).
    by apply: funext=> t; rewrite /mk2_graph_differential hom_addE hom_compE.
  rewrite he; apply: norm_class_add.
  - exact: (@norm_class_postcompose_linear R R^o V X S NV NX GS GV GX setT w j 0%N hJ hw).
  - exact: (@norm_class_postcompose_linear R R^o W X S NW NX GS GW GX setT _ j' 0%N hJ'
      (mk2_rectangular_action_class hG hw)).
have hgC : norm_class GS GX setT g 0%N := hGraphField v hv.
have hSpeed : continuous (fun t : U => (NX (g t):U)).
  move=> t.
  have h0 := @norm_class_zero_continuous_at R R^o X S NX GS GX setT g t
    (norm_class_continuous hgC) Logic.I.
  exact: continuous_comp (@scalar_line_to_norm_continuous R t)
    (continuous_comp h0 (@real_norm_metric_norm_continuous R X NX GX (g t:XM))).
have hbL : @is_metric_lipschitz_bound R [the metricType R of U] [the metricType R of E] setT b d.
  by split=> // s t _ _; exact: hb.2.
have hAE := @mk2_minimising_path_constant_speed R (m+q) b d hbL hLen.
have hSpeedAE : measure_almost_everywhere_on (@lebesgue_scalar_measure R) J [set t | NX (g t)=d].
  apply/(measure_almost_everywhere_on_implication _ _ _).
  move/(measure_almost_everywhere_on_implication _ _ _): hAE=> hAE.
  apply: (measure_almost_everywhere_mono (lebesgue_scalar_is_measure R) _ hAE)=> t hV ht.
  have htI : I t.
    have /andP [h0 h1] : 0<t<1 := ht.
    by apply/andP; split; [exact: ltW h0|exact: ltW h1].
  have [w [hwE hw]] := hV ht.
  have hgE : has_normed_curve_derivative NX b t (g t).
    have hu := @mk2_curve_velocity_differential R m u t (v t) (hEq t ht).1.
    have he := norm_differential_chain GS GV GX hu (mk2_graph_has_differential (hD _ (huA t))).
    have h := (proj1 (@norm_differential_real_source R X NX GX _ _ t _) he).2.
    rewrite hom_compE in h.
    change (has_normed_curve_derivative NX b t (Diota (D (u t)) (1*:v t))) in h.
    by rewrite scale1r in h.
  have he := @punctured_norm_limit_unique R X NX GX (fun h=>h^-1 *: (b (t+h)-b t))
    (g t) w hgE hwE.
  by rewrite /= he.
have hSpeedClosed : closed [set t:U | NX (g t)=d].
  apply: (@preimage_closed U U (fun t=>NX (g t)) [set (d:U)]); last exact: closed_eq.
  by move=> t _; exact: hSpeed t.
have hSpeedAll := mk2_closed_interval_of_almost_everywhere hSpeedClosed hSpeedAE.
have hKC' : norm_class GS GH setT (fun t=>K (u t) (v t)) 0%N.
  apply: mk2_directional_action_class hv=> i.
  exact: (@norm_class_compose_on R R^o V H S NV NH GS GV GH setT A u (fun x=>K x (e i)) 0%N
    (fun t _=>huA t) huC (hKC i)).
have haC : norm_class GS GX setT a 0%N.
  apply: norm_class_add; first exact: hGraphField acc ha.
  exact: (@norm_class_postcompose_linear R R^o W X S NW NX GS GW GX setT _ j' 0%N hJ'
    (mk2_rectangular_action_class hKC' hv)).
have haCont : continuous (fun t:U=>(NX (a t):U)).
  move=> t.
  have h0 := @norm_class_zero_continuous_at R R^o X S NX GS GX setT a t
    (norm_class_continuous haC) Logic.I.
  exact: continuous_comp (@scalar_line_to_norm_continuous R t)
    (continuous_comp h0 (@real_norm_metric_norm_continuous R X NX GX (a t:XM))).
have hT t : Tan (Iota f @` A) (b t) (g t).
  rewrite (@mk2_graph_tangent R m q A f (u t) (D (u t)) (hD _ (huA t))).
  by exists (v t).
have hBoundOpen : J `<=` [set t:U | NX (a t)<=Delta*d^+2].
  move=> t ht.
  have htI : I t.
    have /andP [h0 h1] : 0<t<1 := ht.
    by apply/andP; split; [exact: ltW h0|exact: ltW h1].
  have hM := @mk2_graph_submanifold R m q A f 2%N hF.
  have hMb : (Iota f @` A) (b t) by exists (u t); first exact: huA.
  have [B hB] := @allard_2_5_1_local_second_fundamental_form R (m+q) m _ (b t) hM hMb.
  have hBnd := @mk2_graph_second_fundamental_norm R m q A f D (u t) (K (u t)) B Delta
    hM (huA t) hD (hK _ (huA t)) hB hDelta
    (fun x y=>ltac:(rewrite [NV x*NV y]mulrC; exact (hKBound (u t) (huA t) y x))).
  have he := @mk2_graph_normal_acceleration_form R m q A f D (u t) (K (u t)) B (v t) (acc t)
    hM (huA t) hD (hK _ (huA t)) hB (hEq t ht).2.2.
  change (is_true (NX (a t)<=Delta*d^+2)).
  rewrite /a he -[d](hSpeedAll t htI).
  apply: (@mk2_graph_form_diagonal_norm R m q (Tan (Iota f @` A) (b t)) B (g t) Delta _ _ _ _ (hT t) hBnd).
  - move=> s; rewrite (@mk2_graph_tangent R m q A f (u t) (D (u t)) (hD _ (huA t)))=> [[z _ <-] r w [y _ <-]].
    exists (r*:z+y); first exact Logic.I.
    by rewrite (linD (hom_linear (Diota (D (u t))))) (linZ (hom_linear (Diota (D (u t))))).
  - rewrite (@mk2_graph_tangent R m q A f (u t) (D (u t)) (hD _ (huA t))).
    exists 0; first exact Logic.I.
    by rewrite (lin0 (hom_linear (Diota (D (u t))))).
  - by case: hB.
  - by case: hB.
have hBoundClosed : closed [set t:U | NX (a t)<=Delta*d^+2].
  apply: (@preimage_closed U U (fun t=>NX (a t)) [set x:U | x<=Delta*d^+2]).
  - by move=> t _; exact: haCont t.
  - exact: closed_le.
have hBound := mk2_closed_interval_of_open_interval hBoundClosed hBoundOpen.
split=> //; split.
- by move=> t ht; rewrite (hDer t ht).1 (hDer t ht).2; split; [exact: hSpeedAll | exact: hBound].
- by move=> t ht; rewrite (hDer t ht).1; exact: hT.
Qed.
End ReachGraphKinematics.
