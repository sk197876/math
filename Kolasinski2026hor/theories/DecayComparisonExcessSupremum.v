(** Kolasiński, Theorem 9.25. Lift the two pointwise bounds of 9.14
    to the suprema of the cylindrical comparison excesses. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From MK2 Require Import DecayExcess DecayComparisonExcessFamily DecaySupremum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonExcessSupremum.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variables (W : set (X n)) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R).
Variables (T : GA) (p : Hom (E n) (E m)) (P : R -> X m -> GA) (M : R -> set (X n)).
Local Notation beta := (fun t => fine (@mk2_9_8_beta R m l W T (0:X n) t V (M t))).
Local Notation psi := (@mk2_9_11_comparison_tilt R m l W V T p P).
Local Notation xi := (@mk2_9_11_comparison_tilt_supremum R m l W V T p P).
Local Notation zeta := (@mk2_9_25_decay_supremum R beta).

Theorem mk2_9_25_bounds_on_comparison_suprema (s cpsi epsilon CHT B : R) :
  0 < s -> 0 <= CHT ->
  (forall t, 0 < t <= s -> beta t <= B) ->
  (forall t, 0 < t <= s -> psi t <= cpsi*epsilon /\ psi t <= CHT*beta t) ->
  0 <= xi s <= cpsi*epsilon /\ xi s <= CHT*zeta s /\
  forall t, 0 < t <= s -> beta t <= zeta s.
Proof.
move=> s0 C0 height_bound tilt_bound.
have [small _] := @mk2_9_11_comparison_tilt_supremum_bounds R m l W V T p P s (cpsi*epsilon)
  s0 (fun t ht => (tilt_bound t ht).1).
have [height_le _] := @mk2_9_25_decay_supremum_specification R beta s B s0 height_bound.
have [_ xi_le] := @mk2_9_25_decay_supremum_specification R psi s (cpsi*epsilon) s0
  (fun t ht => (tilt_bound t ht).1).
split=> //; split=> //.
apply: xi_le=> t ht.
exact: le_trans (tilt_bound t ht).2 (ler_wpM2l C0 (height_le t ht)).
Qed.

End DecayComparisonExcessSupremum.
