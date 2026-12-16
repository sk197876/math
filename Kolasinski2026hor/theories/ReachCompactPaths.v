(** MK2, Corollary 3.17. Compactness of uniformly Lipschitz
    paths into the compact part of the graph. Use Arzelà–Ascoli
    and retain evaluation at each endpoint. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology normedtype lra.
From mathcomp Require Import topology_theory.function_spaces.
From Federer Require Import LipschitzFunctionClosed MetricPairDistance RealMetricBackground
  InvariantIntegralExistence CompactMaximum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Definition pointed_path_target (R : realType) (Y : metricType R) (y : Y) : Type := Y.

Section ReachCompactPaths.
Variables (R : realType) (Y : metricType R).
Local Notation U := R^o.
Local Notation G := ({ptws U -> Y}).

Definition mk2_compact_path_family (K : set Y) (C : R) (f : U -> Y) : Prop :=
  (forall z, K (f z)) /\ forall x y, mdist (f x) (f y) <= C * `|x-y|.

Lemma mk2_pointwise_path_evaluation_continuous (t : U) : continuous (fun f : G => f t).
Proof.
move=> f.
have hSelf : {ptws, nbhs f --> f} by [].
have hFilter : Filter (nbhs f) by typeclasses eauto.
exact: ((@pointwise_cvgP _ _ (nbhs f) f hFilter).1 hSelf t).
Qed.

Variable y0 : Y.
Local Notation Z := (@pointed_path_target R Y y0).
#[local] HB.instance Definition _ := Metric.copy Z Y.
#[local] HB.instance Definition _ := isPointed.Build Z y0.
Local Notation F := ({family compact, U -> Z}).

Lemma mk2_lipschitz_path_family_compact (K : set Y) (C : R) :
  compact K -> 0 <= C -> compact (mk2_compact_path_family K C : set G).
Proof.
move=> hK hC.
pose P : set F := mk2_compact_path_family K C.
have hPoint : @pointwise_precompact [the topologicalType of U] [the puniformType of Z] F P id.
  move=> x.
  have hKp : precompact (K : set Z).
    by rewrite precompactE -((closure_id K).1 (compact_closed (@metric_hausdorff R Y) hK)).
  apply: (precompact_subset _ hKp).
  by move=> y [f [hf _] <-]; exact: hf.
have hEqui : @equicontinuous [the topologicalType of U] [the puniformType of Z] F P id.
  move=> x E; rewrite -entourage_from_ballE=> [[e he hE]].
  have hC1 : 0 < C+1 by lra.
  have hd : 0 < e/(C+1) by rewrite divr_gt0.
  apply: (filterS _ (@nbhsx_ballx R U x (e/(C+1)) hd))=> y hxy f [_ hf].
  apply: hE; change (ball (f x) e (f y)).
  rewrite ballEmdist; change (mdist (f x) (f y)<e).
  apply: le_lt_trans (hf x y) _.
  have hNorm : `|x-y| < e/(C+1).
    change (is_true (`|x-y| < e/(C+1))) in hxy.
    exact hxy.
  have h : (C+1) * `|x-y| < (C+1)*(e/(C+1)) by rewrite (ltr_pM2l hC1).
  rewrite [(C+1)*(e/(C+1))]mulrC divfK ?gt_eqF // in h.
  apply: le_lt_trans _ h.
  by rewrite mulrDl mul1r lerDl normr_ge0.
have hCompact : precompact P := ((@Ascoli _ _ (@metric_hausdorff R [the metricType R of Z]) P
  (@locally_compactR R)).1 (conj hPoint hEqui)).2.
have hClosure : compact (closure P : set F) by rewrite -precompactE.
have hProduct : compact (closure P : set G) := uniform_pointwise_compact hClosure.
have hEq : (mk2_compact_path_family K C : set G) =
    (\bigcap_(t in [set: U]) [set f : G | K (f t)]) `&`
    (\bigcap_(xy in [set: (U*U)%type]) [set f : G | mdist (f xy.1) (f xy.2)<=C * `|xy.1-xy.2|]).
  apply/seteqP; split.
  - by move=> f [hf hD]; split; [move=> x _; apply: hf|move=> [x y] _; apply: hD].
  - by move=> f [hf hD]; split; [move=> x; exact: hf x Logic.I|move=> x y; exact: hD (x,y) Logic.I].
have hClosed : closed (mk2_compact_path_family K C : set G).
  rewrite hEq; apply: closedI.
  - apply: closed_bigI=> t _.
    change (closed ((fun f : G => f t) @^-1` K)).
    apply: (@preimage_closed [the topologicalType of G] (Y : topologicalType) (fun f => f t) K).
    + by move=> f _; exact: mk2_pointwise_path_evaluation_continuous t f.
    + exact: (compact_closed (@metric_hausdorff R Y) hK).
  - apply: closed_bigI=> xy hxy.
    exact: (@continuous_metric_distance_constraint_closed R [the topologicalType of G] Y
      (fun f=>f xy.1) (fun f=>f xy.2) (C * `|xy.1-xy.2|)
      (@mk2_pointwise_path_evaluation_continuous xy.1) (@mk2_pointwise_path_evaluation_continuous xy.2)).
exact: (@subclosed_compact [the topologicalType of G] _ _ hClosed hProduct
  (@subset_closure [the topologicalType of F] P)).
Qed.
End ReachCompactPaths.
