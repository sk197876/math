(** OpenAI (2026), Lemma 2.9. Test functions obtained by
    restriction to the chart and extension by zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground MetricClosedBalls
  CompactSupportFunctionUP CompactSupportFunctionLattice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactPatchTest.
Variables (R : realType) (X : metricType R).
Local Notation line := (real_line_metric R).
Local Notation probe := (@compactly_supported_continuous_functions R X).
Variables (A K : set X).
Local Notation J := (@metric_subset R X A).
Local Notation p := (set_val : J -> X).

(** Source for [aer_patch_test]: blueprint eq:st:variation,
    compact support within a fixed closed set. *)
Lemma aer_patch_test (f : X -> R) :
  compact K -> continuous (f : X -> line) ->
  (forall x, ~ K x -> f x = 0) -> probe f.
Proof.
move=> ck cf off; split=> //.
apply: (subclosed_compact (@real_function_support_closed R X f) ck).
exact (real_function_support_in_closed_set
  (compact_closed (@metric_hausdorff R X) ck) off).
Qed.

(** Source for [aer_chart_test_extension]: blueprint lt:gaussian.
    The values on the complement of the chart are immaterial
    to continuity near K. *)
Theorem aer_chart_test_extension (f : X -> R) :
  compact K -> (forall x, K x -> nbhs x A) ->
  continuous (fun z : J => (f (p z) : line)) ->
  (forall x, ~ K x -> f x = 0) -> probe f.
Proof.
move=> ck inside cf off.
apply: (aer_patch_test ck _ off)=> x U hu.
case: (pselect (K x))=> kx.
- have near := inside x kx.
  have ax : A x := nbhs_singleton near.
  pose z : J := exist _ x (mem_set ax).
  have hz : nbhs z [set w | U (f (p w))] := cf z U hu.
  have [r rp ball] := proj1 (metricType_numDomainType.nbhs_mdistP z _) hz.
  have hr : nbhs x [set y | mdist x y < r].
    by apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)); exists r.
  apply: (filterS _ (filterI near hr))=> y [ay hy].
  exact (ball (exist _ y (mem_set ay)) hy).
have op : open (~` K) := closed_openC (compact_closed (@metric_hausdorff R X) ck).
have near : nbhs x (~` K) := open_nbhs_nbhs (conj op kx).
apply: (filterS _ near)=> y ny.
change (U (f y)); rewrite (off _ ny) -(off _ kx).
exact: nbhs_singleton hu.
Qed.
End CompactPatchTest.
