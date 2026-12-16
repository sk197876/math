(** Simon (1983), Section 7, p. 43. A smooth field with support
    in a compact subset of the chart domain can be extended by
    zero for integration of its coordinate divergence. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology
  NormRegularity NormRegularityOperations NormRegularityLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactChartFieldExtension.
Variables (R : realType) (E F : lmodType R).
Variables (NE : E -> R) (NF : F -> R).
Variables (hE : is_real_norm NE) (hF : is_real_norm NF).
Variables (A K : set E) (g : E -> F).
Local Notation X := (real_norm_metric_space hE).

Theorem simon_7_2_compact_chart_field_extension :
  @closed X K -> K `<=` A -> norm_class_all_orders hE hF A g ->
  (forall z, A z -> ~ K z -> g z = 0) ->
  exists u : E -> F,
    [ /\ norm_class_all_orders hE hF setT u,
      (forall z, A z -> u z = g z) & forall z, ~ K z -> u z = 0 ].
Proof.
move=> closed_K K_A smooth off_K.
pose u z := if `[< A z >] then g z else 0.
have at_A z : A z -> u z = g z by move=> /asboolP Az; rewrite /u Az.
have at_off_K z : ~ K z -> u z = 0.
  move=> outside; rewrite /u; case: ifP=> // /asboolP Az.
  exact: off_K z Az outside.
exists u; split=> // j.
apply: (@norm_class_local_representatives R E F NE NF hE hF setT u j)=> a _.
case: (pselect (A a))=> [Aa | outside].
- exists A, g; split=> //.
  split; first by move=> z _.
  split; first exact: smooth.
  by move=> z Az; rewrite at_A.
- pose W := ~` K.
  have Wa : W a by move=> Ka; exact: outside (K_A _ Ka).
  have open_W : @open X W := closed_openC closed_K.
  have interior z : W z -> norm_domain_interior NE W z.
    by move=> Wz; apply: (norm_domain_interior_neighbourhood hE W z).2;
      exact: open_nbhs_nbhs (conj open_W Wz).
  exists W, (fun _=>0); split=> //.
  split; first by move=> z _.
  split; first exact: norm_class_constant interior.
  by move=> z Wz; rewrite at_off_K.
Qed.

End CompactChartFieldExtension.
