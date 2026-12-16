(** Menne (2010), proof of Lemma 3.15(6), p. 396, and
    Menne (2012), proof of Lemma 5.7(8), p. 33. The full
    fibres and the two collections of enlarged balls cover
    the relevant measure up to the null lift of the missing
    closure points. All three restrictions are measurable. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import TopologicalBorel MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureFiniteClosure MeasureCountableClosure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightCoverRegions.
Variables (R : realType) (X I0 : choiceType) (Y : topologicalType).
Variable pi : X -> Y.
Variable mu : set X -> \bar R.
Variables (F base : set Y) (I J : set I0) (E : I0 -> set Y).
Local Notation A := (pi @^-1` F).
Local Notation K := (I `\` J).
Local Notation lift i := (pi @^-1` E i).
Local Notation UJ := (\bigcup_(i in J) lift i).
Local Notation UK := (\bigcup_(i in K) lift i).

Theorem menne_height_cover_regions :
  is_measure mu -> (forall B, borel_set B -> measure_measurable mu (pi @^-1` B)) ->
  mu (~` (pi @^-1` base)) = 0%E -> mu (pi @^-1` (closure F `\` F)) = 0%E ->
  countable I -> J `<=` I -> (forall i, I i -> borel_set (E i)) ->
  (base `\` closure F) `<=` \bigcup_(i in I) E i ->
  measure_measurable mu A /\ measure_measurable mu UJ /\ measure_measurable mu UK /\
  measure_almost_everywhere_on mu setT ((A `|` UJ) `|` UK).
Proof.
move=> measure_mu lift_meas outside null_boundary count_I sub_J borel_E cover.
split.
  have cl_meas := lift_meas (closure F) (closed_borel_set (@closed_closure Y F)).
  have null_meas := measure_null_measurable measure_mu null_boundary.
  have -> : A = (pi @^-1` closure F) `\` (pi @^-1` (closure F `\` F)).
    apply/seteqP; split=> x /=.
    - move=> Fx; split; first exact: subset_closure Fx.
      by move=> [_ no_F].
    - move=> [clx outside_boundary].
      by apply: contrapT=> not_F; apply: outside_boundary; split.
  exact: (@measure_measurable_difference R X mu measure_mu (pi @^-1` closure F)
    (pi @^-1` (closure F `\` F)) cl_meas null_meas).
split.
  have count_J := sub_countable (subset_card_le sub_J) count_I.
  exact: (@measure_measurable_countable_union R X I0 mu measure_mu J _ count_J
    (fun i hi => lift_meas (E i) (borel_E i (sub_J i hi)))).
split.
  have sub_K : K `<=` I by move=> i [].
  have count_K := sub_countable (subset_card_le sub_K) count_I.
  exact: (@measure_measurable_countable_union R X I0 mu measure_mu K _ count_K
    (fun i hi => lift_meas (E i) (borel_E i hi.1))).
apply: (@measure_null_subset R X mu measure_mu _ ((~` (pi @^-1` base)) `|` (pi @^-1` (closure F `\` F))) _
  (measure_null_union measure_mu outside null_boundary)).
move=> x [_ missed].
case: (pselect (base (pi x)))=> [in_B|not_B]; last by left.
have not_F : ~ F (pi x) by move=> Fx; apply: missed; left; left.
case: (pselect (closure F (pi x)))=> [clx|not_cl]; first by right; split.
have [i hi hE] := cover (pi x) (conj in_B not_cl).
exfalso; apply: missed.
case: (pselect (J i))=> [high|low].
- by left; right; exists i.
- right; exists i; first exact: (conj hi low).
  exact: hE.
Qed.

End HeightCoverRegions.
