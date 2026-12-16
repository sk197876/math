(** MK2, Corollary 3.17. The closed-interval graph path
    inherits its class-two extension from the base path.
    Identify both actual interval derivatives explicitly. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric EuclideanHomOperator
  EuclideanBlockNorms EuclideanBlockLinearMaps NormLinearIsometryInverse NormedCurveLinearMap
  NormDifferentialUP NormDifferentialLocal NormDifferentialChain NormDifferentialScalar NormDifferentialArithmetic
  NormHigherCurveDerivativeUP ScalarCoefficientLinearAlgebra NormRegularity NormRegularityOperations
  NormClassZeroTopology RelativeClassUP NormBoundedLinearTopology NormedCurveDerivativeUP.
From MK2 Require Import BendingCurves BendingParameterChange.
From MK2 Require Import ReachGraphCharts ReachClosedCurveExtension
  ReachGraphVelocityVariation ReachRectangularCurveAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphCurveExtension.
Variables (R : realType) (m q : nat).
Local Notation U := R^o.
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation X := (R_n R (m+q)).
Local Notation H := (Hom V W).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation hX := (@euclidean_inner_productP R (m+q)).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation NX := (inner_norm hX).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NH := (@euclidean_operator_norm R m q).
Local Notation S := (fun z:U=>`|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation I := (`[0,1] : set U).
Local Notation Iota := (@mk2_graph_inclusion R m q).
Local Notation Diota := (@mk2_graph_differential R m q).
Local Notation j := (@euclidean_first_injection_map R m q).
Local Notation e := (@euclidean_last_injection_map R m q).
Local Notation Dc := (@mk2_interval_curve_derivative R (m+q) 0 1).
Local Notation rel := (@norm_class_relative R U X S NX GS GX).

Theorem mk2_graph_closed_interval_curve_fields (A : set V)
    (f : V->W) (D : V->H) (K : V->Hom V H) (u v a : U->V) L C :
  norm_class GV GW A f 2%N ->
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  (forall z, A z -> has_norm_differential NV NH A D z (K z)) ->
  (forall t, I t -> A (u t)) ->
  0<=L -> 0<=C ->
  (forall s t, NV (u s-u t)<=L*`|s-t|) ->
  (forall s t, NV (v s-v t)<=C*`|s-t|) ->
  norm_class GS GV setT v 0%N -> norm_class GS GV setT a 0%N ->
  (forall t:U, 0<t<1 ->
    has_normed_curve_derivative NV u t (v t) /\ has_normed_curve_derivative NV v t (a t)) ->
  let c t := Iota f (u t) in
  rel I I c 2%N /\ forall t, I t ->
    Dc c t=Diota (D (u t)) (v t) /\
    Dc (Dc c) t=Diota (D (u t)) (a t)+e (K (u t) (v t) (v t)).
Proof.
move=> hf hD hK huA hL hC huL hvL hv ha hDer c.
have [F [Q [W0 [hF [hF' [hQ' hEq]]]]]] :=
  @mk2_closed_curve_class_two_extension R m u v a L C hL hC huL hvL hv ha hDer.
pose O : set U := fun t=>True /\ A (F t).
pose cF t := Iota f (F t).
pose vF t := Diota (D (F t)) (Q t).
pose aF t := Diota (D (F t)) (W0 t)+e (K (F t) (Q t) (Q t)).
have hFc : norm_class GS GX O cF 2%N.
  exact: norm_class_composition hF (mk2_graph_inclusion_class hf).
have hO := @norm_class_zero_domain_open R U X S NX GS O cF (norm_class_continuous hFc).
have hIO t (ht : I t) : O t.
  by split=> //; rewrite (hEq t ht).1; exact: huA.
have hCF t (ht : I t) : cF t=c t by rewrite /cF /c (hEq t ht).1.
have hDF t (ht : O t) : has_norm_differential S NX O cF t (scalar_coefficient_linear_map (vF t)).
  have hd := norm_differential_chain GS GV GX (hF' t) (mk2_graph_has_differential (hD _ ht.2)).
  have he : hom_comp (Diota (D (F t))) (scalar_coefficient_linear_map (Q t)) =
      scalar_coefficient_linear_map (vF t).
    apply: hom_ext=> s; rewrite hom_compE /vF.
    exact: linZ (hom_linear (Diota (D (F t)))) s (Q t).
  by rewrite he in hd.
have hQF t (ht : O t) : has_norm_differential S NX O vF t (scalar_coefficient_linear_map (aF t)).
  have hP := (proj1 (@norm_differential_real_source R V NV GV setT F t _) (hF' t)).2.
  have hQ := (proj1 (@norm_differential_real_source R V NV GV setT Q t _) (hQ' t)).2.
  change (has_normed_curve_derivative NV F t (1*:Q t)) in hP.
  change (has_normed_curve_derivative NV Q t (1*:W0 t)) in hQ.
  rewrite (scale1r (Q t)) in hP.
  rewrite (scale1r (W0 t)) in hQ.
  have hOp := @mk2_rectangular_field_along_curve_derivative R m q A D F t (Q t)
    (K (F t)) hP (hK _ ht.2).
  have hLast := @mk2_rectangular_action_curve_derivative R m q (fun x=>D (F x)) Q t
    (K (F t) (Q t)) (W0 t) hOp hQ.
  have hJ := @norm_linear_isometry_bounded R V X NV NX j (@euclidean_first_injection_norm R m q).
  have hE := @norm_linear_isometry_bounded R W X NW NX e (@euclidean_last_injection_norm R m q).
  have hFirst := normed_curve_derivative_linear_image GV hJ hQ.
  have hSecond := normed_curve_derivative_linear_image GW hE hLast.
  have hSum := norm_differential_add GX
    (@mk2_curve_velocity_differential R (m+q) _ _ _ hFirst)
    (@mk2_curve_velocity_differential R (m+q) _ _ _ hSecond).
  have hVE : (fun x=>j (Q x)+e (D (F x) (Q x)))=vF.
    by apply: funext=> x; rewrite /vF mk2_graph_differentialE mk2_split_graph_join.
  have hV : j (W0 t)+e (K (F t) (Q t) (Q t)+D (F t) (W0 t))=aF t.
    rewrite /aF /mk2_graph_differential hom_addE hom_compE (linD (hom_linear e)).
    by rewrite [e (K (F t) (Q t) (Q t))+e (D (F t) (W0 t))]addrC addrA.
  rewrite hVE -scalar_coefficient_linear_add hV in hSum.
  exact: (@norm_differential_restrict R U X S NX setT O vF t _ (fun _ _=>Logic.I)
    (norm_differential_interior (hDF t ht)) hSum).
have hD1 t (ht : I t) : Dc c t=vF t.
  exact: (@mk2_interval_derivative_from_ambient R (m+q) 0 1 t c cF O (vF t)
    (@ltr01 R) ht hO (fun s hs _=>hCF s hs) (hDF t (hIO t ht))).
have hD2 t (ht : I t) : Dc (Dc c) t=aF t.
  exact: (@mk2_interval_derivative_from_ambient R (m+q) 0 1 t (Dc c) vF O (aF t)
    (@ltr01 R) ht hO (fun s hs _=>esym (hD1 s hs)) (hQF t (hIO t ht))).
split.
- apply: (@norm_relative_extension_class R U X S NX GS GX I I c 2%N O cF).
  split=> //; split; first exact hIO.
  by move=> t ht; split=> //; exact: esym (hCF t ht).
- move=> t ht.
  have [h1 [h2 h3]] := hEq t ht.
  by rewrite hD1 // hD2 // /vF /aF h1 h2 h3.
Qed.
End ReachGraphCurveExtension.
