(** Menne (2012), proof of 5.7(7), p. 31.
    The bad-region projection has a Radon image
    measure by Federer 2.2.17. The full and short
    base measures are finite measurable restrictions
    of Lebesgue measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanAdditiveGroup StructureEuclideanFiniteRadon
  EuclideanProjectionSpace EuclideanProjectionMetric
  MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasurePushforward
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP BorelRegularRestriction
  BorelRegularFiniteRestriction TopologicalBorel ProperMapUP CompactPushforwardSupport
  RadonCarriedProperPushforward IsotropyGroupTopology.
From Allard Require Import AllardGrassmann AllardVarifolds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectBaseMeasures.
Variables (R : realType) (m n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variable p : orthogonal_projection_metric_space R n m.
Local Notation f := (euclidean_projection_linear p).

Theorem menne_defect_bad_image_radon (V : set GB -> \bar R) (B K : set X) :
  is_varifold V -> borel_set B -> B `<=` K -> compact K ->
  is_measure (measure_pushforward (f : X -> Y) (measure_restrict (varifold_weight V) B)) /\
  is_radon_measure (measure_pushforward (f : X -> Y) (measure_restrict (varifold_weight V) B)).
Proof.
move=> is_V borel_B inside_K compact_K.
pose mu := varifold_weight V.
pose beta := measure_restrict mu B.
have [measure_mu radon_mu] := allard_3_1 is_V.
have measure_beta := measure_restrict_is_measure measure_mu B.
have radon_beta : is_radon_measure beta.
  apply: (@structure_euclidean_finite_borel_radon R n beta measure_beta).
  - exact: (@borel_regular_restrict_borel R X mu measure_mu
      (radon_borel_regular measure_mu radon_mu) B borel_B).
  - rewrite /beta /measure_restrict setIT.
    exact: le_lt_trans (measure_mono measure_mu inside_K)
      (@radon_compact_finite R X mu radon_mu K compact_K).
have beta_carried : beta (~` K) = 0%E.
  apply: (@measure_restrict_outside_null R X mu measure_mu B (~` K)).
  by move=> x outside_K in_B; exact: outside_K (inside_K x in_B).
have cont_f : continuous (f : X -> Y) := @euclidean_projection_continuous R n m p.
pose KT := [the topologicalType of set_type K].
have compact_KT : @compact KT setT.
  have h := @set_type_compact_preimage X K K compact_K (fun _ hx => hx).
  have -> : @setT KT = set_val @^-1` K.
    apply/seteqP; split; last exact: subsetT.
    by move=> x _; exact: set_valP.
  exact: h.
have cont_on_K : continuous (fun x : KT => f (set_val x) : Y).
  by move=> x; exact: continuous_comp (@set_type_val_continuous X K x) (cont_f (set_val x)).
have proper_on_K := @compact_source_continuous_map_proper KT Y (fun x => f (set_val x))
  compact_KT (@metric_hausdorff R Y) cont_on_K.
split; first exact: (@measure_pushforward_is_measure R X Y f beta measure_beta).
exact: (@carried_proper_radon_pushforward R X Y beta measure_beta radon_beta K beta_carried f
  cont_f (@metric_hausdorff R Y) (@euclidean_locally_compact R m) proper_on_K).
Qed.

Theorem menne_defect_base_restriction_regular (A : set Y) :
  measure_measurable L A -> (L A < +oo)%E ->
  is_measure (measure_restrict L A) /\ is_borel_regular_measure (measure_restrict L A).
Proof.
move=> measurable_A finite_A.
have measure_L := euclidean_lebesgue_is_measure R m.
split; first exact: measure_restrict_is_measure measure_L A.
exact: (@borel_regular_finite_measurable_restriction R Y L measure_L
  (@euclidean_lebesgue_borel_regular R m) A measurable_A finite_A).
Qed.

End DefectBaseMeasures.
