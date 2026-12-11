(** Federer (1969), 4.1.31(2), p. 390:
    the local scalar multiple of the
    unit orientation density remains an actual
    total L1 field, by the original
    scalar closure of 2.4.12, pp. 86–87. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric PartialFunctionUP PartialFunctionBasic
  PartialNormedArithmetic MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureLpMembershipUP MeasureLpScaleMembership MeasureLpAlmostEquality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_total_lone_scalar]:
    scalar multiplication of the actual
    total representative preserves L1 membership,
    supporting the integer postscript of
    4.1.31(2), p. 390. Zero and
    negative scalars are retained. *)
Theorem current_total_lone_scalar (R:realType) (X:choiceType)
    (V:lmodType R) (N:V->R) (hN:is_real_norm N)
    (mu:set X->\bar R) (hMu:is_measure mu)
    (g:X->real_norm_metric_space hN) (c:R) :
  is_measure_lp_function mu 1%R (partial_function_total g) ->
  is_measure_lp_function mu 1%R
    (partial_function_total (fun x=>(c*:g x:real_norm_metric_space hN))).
Proof.
move=>hLp.
have hScaled:=@measure_lp_function_scale R X V N hN mu hMu 1 c
  (partial_function_total g) hLp.
apply:(@measure_lp_function_almost_equal R X V N hN mu hMu 1 _ _ hScaled).
apply:(measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=>x _.
exists (c*:g x);split;last reflexivity.
apply/partial_vector_scale_graph;exists (g x);by split.
Qed.
