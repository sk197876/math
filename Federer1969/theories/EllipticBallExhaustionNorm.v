(** Federer (1969), 5.2.6, p. 541. The uniform local
    gradient bound survives exhaustion of the original
    ball. Apply the square-norm limit result of 5.2.2
    to the zero-extended restrictions. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology.
From Federer Require Import InnerProductUP InnerMetric MeasureUP MeasureRestriction
  MeasurableFunctionUP MeasurableTotalCutoff PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialFunctionExtensionality EllipticL2 EllipticRestrictedL2
  EllipticL2LimitBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_increasing_domain_l2_bound]:
    the final use of the uniform gradient bound in
    Federer 5.2.6, p. 541. Every point of the original
    domain lies eventually in the increasing inner sets. *)
Theorem elliptic_increasing_domain_l2_bound (R : realType) (X : choiceType)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (mu : set X -> \bar R) (hm : is_measure mu) (U : set X) (S : nat -> set X)
    (f : X -> inner_metric_space hB) (M : R) :
  (forall n, measure_measurable mu (S n)) ->
  (forall n, S n `<=` U) ->
  (forall x, U x -> exists n, forall i, (n<=i)%N -> S i x) ->
  is_measure_measurable_function (measure_restrict mu U) (partial_function_total f) ->
  (forall n, (elliptic_l2_norm (measure_restrict mu (S n)) (partial_function_total f) <= M%:E)%E) ->
  (elliptic_l2_norm (measure_restrict mu U) (partial_function_total f) <= M%:E)%E.
Proof.
move=> hS hSU hEx hf hNorm.
pose nu := measure_restrict mu U.
have hn := measure_restrict_is_measure hm U.
pose T := inner_metric_space hB.
pose F n x := if pselect (S n x) then f x else (0:T).
have hM n : measure_measurable nu (S n) :=
  @measure_restrict_measurable R X mu U (S n) (hS n).
have hFM n : is_measure_measurable_function nu (partial_function_total (F n)).
  exact: (@measurable_total_cutoff R X T nu hn (S n) f 0 (hM n) hf).
have hZ n : partial_function_total (F n) =
    partial_function_zero_extension 0 (S n) (partial_function_total f).
  apply: partial_function_graph_extensionality=> x y.
  rewrite partial_function_zero_extension_graph.
  change (F n x = y <-> (S n x /\ f x=y) \/ (~ S n x /\ y=(0:T))).
  rewrite /F; case: (pselect (S n x))=> hx; split.
  - by move=> he; left.
  - by move=> [[_ h]|[hnx _]]; [exact: h|exfalso; exact: hnx hx].
  - by move=> he; right; split.
  - by move=> [[h _]|[_ h]]; [exfalso; exact: hx h|symmetry].
have hRestriction n : measure_restrict nu (S n) = measure_restrict mu (S n).
  apply: funext=> A.
  rewrite /nu !/measure_restrict.
  have hEq : U `&` (S n `&` A) = S n `&` A.
    apply/seteqP; split; first by move=> x [_ h].
    by move=> x [hx hAx]; split; first exact: hSU n x hx.
  by rewrite hEq.
have hLe n : (elliptic_l2_norm nu (partial_function_total (F n)) <= M%:E)%E.
  rewrite hZ (@elliptic_l2_norm_zero_extension R X V B hB nu hn (S n)
    (partial_function_total f) (hM n) hf) hRestriction.
  exact: hNorm n.
apply: (@elliptic_l2_limit_bound R X mu V B hB U F f M hm hFM hf _ hLe)=> x hx.
have [N hN] := hEx x hx.
have hNear : \forall n \near \oo, F n x=f x.
  exists N=> // n hAfter.
  by rewrite /F; case: (pselect (S n x))=> // h; exfalso; exact: h (hN n hAfter).
exact: (cvg_near_cst (f x) hNear).
Qed.
