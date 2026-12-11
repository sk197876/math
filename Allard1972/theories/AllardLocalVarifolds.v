(** Allard (1972), 3.1 and 4.2, pp. 429 and 434.
    A varifold on an open part of the Euclidean plane
    bundle gives a whole-space varifold after restriction
    to a compact part of its open domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology subtype_topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasurePushforward
  MeasureDensity MeasureDensityUP MeasureSubsetIntegral MeasureBoundGraphEquivalence
  ExtendedRealOrderTopology PartialFunctionUP PartialZeroExtension RestrictedUpperIntegral
  RadonMeasureUP RadonBorelRegularity RadonCompactRestriction RadonCarriedProperPushforward
  PushforwardMeasurableSets
  MetricSubsetBackground ProperMapUP SubtypeCompactHausdorff IsotropyGroupTopology.
From Allard Require Import AllardGrassmann AllardVarifolds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Apply the Radon image theorem to a map proper on the
    compact carrier of the restricted measure. *)
Local Lemma allard_compact_restriction_pushforward_radon
    (R : realType) (X Y : topologicalType) (mu : set X -> \bar R)
    (p : X -> Y) (K : set X) :
  is_measure mu -> is_radon_measure mu -> compact K -> continuous p ->
  hausdorff_space Y -> locally_compact [set: Y] ->
  is_radon_measure (measure_pushforward p (measure_restrict mu K)).
Proof.
move=> measure_mu radon_mu compact_K continuous_p hausdorff_Y locally_compact_Y.
pose nu := measure_restrict mu K.
have measure_nu := measure_restrict_is_measure measure_mu K.
have radon_nu := radon_measure_compact_restriction measure_mu radon_mu compact_K.
have carried : nu (~` K) = 0%E.
  exact: (@measure_restrict_outside_null R X mu measure_mu K (~` K) (fun x hx => hx)).
apply: (@carried_proper_radon_pushforward R X Y nu measure_nu radon_nu K carried p
  continuous_p hausdorff_Y locally_compact_Y)=> L compact_L.
have closed_preimage : closed ((fun x : set_type K => p (set_val x)) @^-1` L).
  apply: preimage_closed; last exact: compact_closed hausdorff_Y compact_L.
  move=> x _.
  exact: (continuous_comp (@set_type_val_continuous X K x) (continuous_p (set_val x))).
exact: (subclosed_compact closed_preimage (set_type_compact_whole compact_K) (subsetT _)).
Qed.

Section AllardLocalVarifolds.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).

Definition allard_local_varifold (V : set L -> \bar R) : Prop :=
  is_measure V /\ is_radon_measure V.

Definition allard_local_to_ambient (V : set L -> \bar R) : set GB -> \bar R :=
  measure_pushforward inc V.

Definition allard_local_compact_cut (V : set L -> \bar R) (K : set L) : set GB -> \bar R :=
  measure_pushforward inc (measure_restrict V K).

Theorem allard_local_compact_cut_varifold (V : set L -> \bar R) (K : set L) :
  allard_local_varifold V -> compact K -> is_varifold (allard_local_compact_cut V K).
Proof.
move=> [measure_V radon_V] compact_K; split.
- exact: (measure_pushforward_is_measure inc (measure_restrict_is_measure measure_V K)).
- exact: (@allard_compact_restriction_pushforward_radon R L GB V inc K
    measure_V radon_V compact_K (@metric_subset_inclusion_continuous R GB (pi @^-1` U))
    (@metric_hausdorff R GB) (@grassmann_bundle_locally_compact R n k)).
Qed.

Definition allard_local_base_cut (V : set L -> \bar R) (C : set X) : set GB -> \bar R :=
  allard_local_compact_cut V (inc @^-1` (pi @^-1` C)).

Theorem allard_local_base_cut_varifold (V : set L -> \bar R) (C : set X) :
  allard_local_varifold V -> compact C -> C `<=` U -> is_varifold (allard_local_base_cut V C).
Proof.
move=> is_V compact_C sub_C.
apply: allard_local_compact_cut_varifold is_V _.
apply: (@set_type_compact_preimage GB (pi @^-1` U)).
- exact: (@grassmann_bundle_point_proper R n k C compact_C).
- by move=> z hz; apply: sub_C.
Qed.

Theorem allard_local_base_cut_agreement (V : set L -> \bar R) (C : set X) (A : set GB) :
  A `<=` pi @^-1` C -> allard_local_base_cut V C A = allard_local_to_ambient V A.
Proof.
move=> sub_A.
rewrite /allard_local_base_cut /allard_local_compact_cut /allard_local_to_ambient
  /measure_pushforward /measure_restrict.
congr V; apply/seteqP; split=> z.
- by move=> [_ hz].
- by move=> hz; split; first exact: sub_A.
Qed.

Theorem allard_local_base_cut_density_agreement (V : set L -> \bar R) (C : set X)
    (A : set GB) (w : partial_function GB (extended_real_line R)) :
  allard_local_varifold V -> compact C -> C `<=` U -> A `<=` pi @^-1` C ->
  measure_with_density (allard_local_base_cut V C) w A =
    measure_with_density (allard_local_to_ambient V) w A.
Proof.
move=> [measure_V radon_V] compact_C sub_C sub_A.
pose B := pi @^-1` C.
pose M := allard_local_to_ambient V.
have cut_as_restriction : allard_local_base_cut V C = measure_restrict M B by [].
have compact_preimage : compact (inc @^-1` B).
  exact: (@set_type_compact_preimage GB (pi @^-1` U) B
    (@grassmann_bundle_point_proper R n k C compact_C) (fun z hz => sub_C _ hz)).
have measurable_B : measure_measurable M B.
  apply: pushforward_measurable_from_preimage.
  exact: (@radon_compact_measurable R L V measure_V radon_V _ compact_preimage).
have measure_M : is_measure M := measure_pushforward_is_measure inc measure_V.
rewrite cut_as_restriction !(measure_with_density_laws _ w A) /measure_subset_upper_integral
  (@restricted_upper_integral_zero_extension R GB M measure_M B _ measurable_B).
apply: measure_upper_integral_graph_equivalent=> z a.
case: (pselect (B z))=> hz.
- exact: (@partial_function_zero_extension_on GB (extended_real_line R)
    0 B (partial_function_zero_extension 0 A w) z a hz).
- have hn : ~ A z by move=> ha; exact: hz (sub_A z ha).
  by rewrite (@partial_function_zero_extension_off GB (extended_real_line R)
    0 B (partial_function_zero_extension 0 A w) z a hz)
    (@partial_function_zero_extension_off GB (extended_real_line R) 0 A w z a hn).
Qed.

End AllardLocalVarifolds.
