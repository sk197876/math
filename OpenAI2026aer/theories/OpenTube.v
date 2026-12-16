(** OpenAI (2026), Theorem 1.1.
    Passage to the open neighbourhood of the centre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground MeasureSupport MeasureUP MeasureBasic
  MeasurePushforward MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalVarifolds
  AllardLocalVarifoldOpenRestriction AllardLocalIntegralDensity.
From OpenAI2026aer Require Import RegularityStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenTube.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hP).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation L U := (@metric_subset R G (pi @^-1` U)).

Variables U O : set X.
Variable V : set (L U) -> \bar R.
Hypotheses (ou : O `<=` U) (oo : open O).
Local Notation Vo := (@allard_local_open_restrict R n m U O V).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation nuo := (@local_varifold_weight R n m O Vo).

(** Source for [aer_open_support]: blueprint thm:main and
    ce:new-typical. The support of the weight agrees with that
    of the restricted weight on the open subset. *)
Lemma aer_open_support (var : allard_local_varifold V) (b : X) :
  O b -> (measure_support nuo b <-> measure_support mu b).
Proof.
move=> ob; rewrite !measure_support_formula.
split=> pos [A [oa zero] ab]; apply: pos.
- exists A=> //; split=> //.
  rewrite allard_local_open_restrict_weight.
  exact: (measure_null_subset (local_varifold_weight_is_measure var) (@subIsetl X A O) zero).
exists (A `&` O); last exact (conj ab ob).
split; first exact (openI oa oo).
by rewrite allard_local_open_restrict_weight in zero.
Qed.
(** Source for [aer_open_integral_stationary]: blueprint
    ce:new-typical and thm:main. Allard 3.1 and 3.5 apply
    to the open neighbourhood used for the tube. *)
Lemma aer_open_integral_stationary :
  is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  is_local_integral_varifold Vo /\
  @allard_local_total_first_variation R n m O Vo O = 0%E.
Proof.
move=> integral zero; split.
- exact (allard_local_open_restrict_integral ou oo integral).
rewrite (allard_local_open_restrict_variation ou oo integral.1 (@subset_refl X O)).
exact (measure_null_subset (allard_local_total_first_variation_is_measure integral.1) ou zero).
Qed.

(** Source for [aer_open_regularity]: blueprint thm:main.
    Transfer the equality of the varifolds on every subset over
    the smaller neighbourhood through the inclusion of bundles. *)
Theorem aer_open_regularity (var : allard_local_varifold V) (b : X) :
  @aer_regular_points R n m O Vo b -> @aer_regular_points R n m U V b.
Proof.
move=> [ob [sb [W [S [q [[ow wo] sub qp smooth same]]]]]].
split; first exact (ou ob).
split; first exact ((aer_open_support var ob).1 sb).
exists W,S,q; split=> //; first exact (conj ow (subset_trans wo ou)).
move=> A aw.
pose C := (set_val : L U -> G) @` A.
pose A' := (set_val : L O -> G) @^-1` C.
have image : (set_val : L O -> G) @` A' = C.
  apply/seteqP; split=> z.
  - by move=> [w hw <-].
  move=> [v av <-].
  have ov := wo _ (aw _ av).
  exists (exist _ (set_val v) (mem_set ov) : L O)=> //.
  by exists v.
have pull : (set_val : L U -> G) @^-1` C = A.
  apply/seteqP; split=> z.
  - by move=> [w hw eq]; have -> : z = w by apply: val_inj; exact: esym eq.
  by move=> az; exists z.
have sub' : A' `<=` [set z : L O | W (pi (set_val z))].
  by move=> z [w hw eq]; rewrite /= -eq; exact (aw _ hw).
have result := same A' sub'.
by rewrite /allard_local_open_restrict /allard_local_to_ambient
  /measure_pushforward image pull in result.
Qed.
End OpenTube.
