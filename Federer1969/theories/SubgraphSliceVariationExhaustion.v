(** Federer (1969), 4.5.9 (13), p. 489. The variation identity on
    an increasing exhaustion passes to the whole set by continuity
    from below and monotone convergence. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureContinuityBelow
  MeasureApproximateBoundary
  MeasureIntegralUP PartialFunctionBasic ExtendedRealOrderTopology
  ExtendedIncreasingLimitSupremum TotalIncreasingIntegralSupremum
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentSpaces CurrentDomain NormalisedCurrentSealed NormalTopSlabForm
  NormalTopStatement SlicePropertiesFiniteVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_local_slice_variation_measure]: the selected
    variation used for slice currents in Federer 4.5.9 (13), p. 489,
    is a measure. On the exceptional set use zero as in 4.5.8, p. 481. *)
Lemma subgraph_local_slice_variation_measure (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (P : @current_space R h2 (n + 1) setT
      (@normal_top_whole_interior R n) m) :
  is_measure (@normal_top_variation R h2 n m P).
Proof.
rewrite /normal_top_variation; case: pselect => [hP|_].
  exact: slice_variation_measure hP.
exact: measure_approximate_zero_measure_law.
Qed.

Local Open Scope ereal_scope.

(** Source for [subgraph_slice_variation_exhaustion]: apply 2.1.3(4)
    and 2.4.7 to the measure identity of Federer 4.5.9 (13), p. 489.
    No finiteness of the measure on the full cylinder is needed. *)
Theorem subgraph_slice_variation_exhaustion (R : realType)
    (X Y : choiceType) (nu : set Y -> \bar R) (hn : is_measure nu)
    (mu : set X -> \bar R) (hm : is_measure mu) (sigma : Y -> set X -> \bar R)
    (hs : forall y, is_measure (sigma y)) (F : nat -> set X) :
  (forall j, measure_measurable mu (F j)) ->
  (forall y j, measure_measurable (sigma y) (F j)) ->
  (forall j k, (j <= k)%N -> F j `<=` F k) ->
  (forall j, is_measure_integral nu
    (partial_function_total (fun y : Y => sigma y (F j))) (mu (F j))) ->
  is_measure_integral nu
    (partial_function_total (fun y : Y => sigma y (\bigcup_j F j)))
    (mu (\bigcup_j F j)).
Proof.
move=> hF hSF hMono hInt.
apply: (@total_increasing_integral_supremum R Y nu hn _ _ _ _ _ _ hInt).
- move=> j y; exact: (@measure_nonnegative R X (sigma y) (hs y) (F j)).
- move=> y; exact: (measure_continuity_below (hs y) (hSF y) hMono).
exact: extended_increasing_limit_supremum
  (measure_continuity_below hm hF hMono).
Qed.
