(** Allard (1972), proof of 6.4, p. 458, for an open domain.
    A compact cut with null limiting boundary gives a weakly
    convergent ambient sequence of integral varifolds. Its weight
    and first variation agree with the original ones in the
    interior of the cut. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricDensities BorelRegularMeasureUP TopologicalBorel
  MeasureUP MeasureBasic MeasureRestriction.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardWeakTopology AllardLocalVarifolds AllardLocalIntegralCut AllardLocalWeightRegularity
  AllardCompactnessStatement AllardExtendedLimits AllardCompactnessRestrictedLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessCutSequence.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U K : set X).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R).
Local Notation cut v := (@allard_local_base_cut R n k U v K).
Local Notation mu v := (@local_varifold_weight R n k U v).

Theorem allard_6_4_compact_cut_sequence :
  open U -> compact K -> K `<=` U ->
  (forall i, is_local_integral_varifold (V_ i)) -> allard_local_varifold V ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  mu V (K `\` interior K) = 0%E ->
  [ /\ (forall i, is_integral_varifold (cut (V_ i))), is_varifold (cut V) &
    (fun i => (cut (V_ i) : allard_weak_space R GB)) @ \oo --> (cut V : allard_weak_space R GB)].
Proof.
move=> open_U compact_K K_U integral_V_ is_V weak null_boundary.
have is_V_ i := (integral_V_ i).1.
have integral_cut i := allard_local_integral_cut open_U compact_K K_U (integral_V_ i).
have cut_varifold := allard_local_base_cut_varifold is_V compact_K K_U.
have borel_K : borel_set K := closed_borel_set (compact_closed (@metric_hausdorff R X) compact_K).
have no_loss : limn_esup (fun i => mu (V_ i) (K `\` K)) = 0%E.
  under eq_fun do rewrite setDv (measure_empty (allard_local_weight_is_measure (is_V_ _))).
  apply/le_anti/andP; split.
  - apply: limn_esup_le=> c c0; exact: nearW (fun _ => ltW c0).
  - rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N _ <-].
    apply: ereal_sup_ubound; by exists N=> //; exact: leqnn.
have [_ weak_cut] := @allard_6_3_good_restrictions_weak R n k U K V_ V (fun _ => K)
  open_U compact_K K_U is_V_ is_V weak (fun _ => conj borel_K (@subset_refl X K)) null_boundary no_loss.
have -> : (fun i => (cut (V_ i) : allard_weak_space R GB)) =
    (fun i => (measure_restrict (cut (V_ i)) (pi @^-1` K) : allard_weak_space R GB)).
  by apply: funext=> i; symmetry; exact: (@allard_6_3_cut_restrict R n k U K (V_ i) K (@subset_refl X K)).
by split.
Qed.

End CompactnessCutSequence.
