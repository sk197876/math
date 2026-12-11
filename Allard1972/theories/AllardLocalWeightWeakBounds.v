(** Allard (1972), 2.6(2)(a)(c) and 3.1, pp. 425
    and 429. Under weak convergence of varifolds over
    an open domain, the associated weights have the
    open-set and compact-set limits within that domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground SubtypeCompactHausdorff IsotropyGroupTopology OpenSubspaceMeasure
  MeasurePushforward MetricSubsetSeparability.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardWeakTopology AllardWeakConvergence
  AllardRadonMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.

Section LocalWeightWeakBounds.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation pre A := ((set_val : L -> GB) @^-1` (pi @^-1` A)).
Local Notation weight V := (@local_varifold_weight R n k U V).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).

Theorem allard_local_weight_weak_bounds :
  open U -> (forall i, allard_local_varifold (V_ i)) ->
  allard_local_varifold V ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  (forall G : set X, open G -> (weight V G <= limn_einf (fun i => weight (V_ i) G))%E) /\
  (forall C : set X, compact C -> C `<=` U ->
    (limn_esup (fun i => weight (V_ i) C) <= weight V C)%E).
Proof.
move=> open_U is_V_ is_V weak.
have [Q [count_Q dense_Q]] :=
  @metric_subset_separable R GB (pi @^-1` U) (@grassmann_bundle_separable R n k).
have open_bundle : open (pi @^-1` U).
  exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) U open_U).
have locally_compact := @pseudometric_open_subspace_locally_compact R GB
  (@grassmann_bundle_locally_compact R n k) (pi @^-1` U) open_bundle.
have radon (mu : set L -> \bar R) : allard_local_varifold mu -> is_allard_radon_measure mu.
  move=> [measure_mu radon_mu].
  exact: (@allard_2_6_2_federer_to_allard R L mu measure_mu radon_mu).
have [lower upper] := (allard_2_6_2_c count_Q dense_Q locally_compact
  (fun i => radon (V_ i) (is_V_ i)) (radon V is_V)).1 weak.
split.
- move=> G open_G.
  have open_base : open (pi @^-1` G).
    exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) G open_G).
  have open_pre : open (pre G).
    exact: ((continuousP _).1 (@metric_subset_inclusion_continuous R GB (pi @^-1` U)) _ open_base).
  exact: lower (pre G) open_pre.
- move=> C compact_C inside.
  have compact_pre : compact (pre C).
    apply: (@set_type_compact_preimage GB (pi @^-1` U)).
    - exact: grassmann_bundle_point_proper compact_C.
    - by move=> z hz; apply: inside.
  exact: upper (pre C) compact_pre.
Qed.

End LocalWeightWeakBounds.
