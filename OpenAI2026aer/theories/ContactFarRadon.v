(** OpenAI (2026), Proposition 4.3. Regularity of a charge
    dominated by the projected tilt on the coordinate space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact MeasureUP
  MeasureBasic MeasureRestriction BorelRegularMeasureUP TopologicalBorel
  BorelRegularRestriction RadonMeasureUP RadonBorelRegularity
  CountableLocalFiniteMetricRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FarRadon.
Variables (R : realType) (n : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable H : set X -> \bar R.

(** Source for [aer_contact_dominated_radon]: blueprint
    eq:ct:separated-estimate. The open balls about the origin
    form a countable cover on which both measures are finite. *)
Theorem aer_contact_dominated_radon (F : set X -> \bar R) :
    is_radon_measure H -> is_measure F -> is_borel_regular_measure F ->
    (forall U, (F U <= H U)%E) -> is_radon_measure F.
Proof.
move=> rh mf bf dom.
pose o : X := (0 : R_n R n).
pose C (j : nat) := @metric_closed_ball R V o j.+1%:R.
pose W (j : nat) := @metric_open_ball R V o j.+1%:R.
have cc j : compact (C j) := @euclidean_closed_metric_ball_compact R n o _.
have wc j : W j `<=` C j by move=> x wx; exact: ltW wx.
have fin K (ck : compact K) := le_lt_trans (dom K) (radon_compact_finite rh ck).
have cover : setT `<=` \bigcup_j W j.
  move=> x _.
  pose j := Num.bound (mdist o x).
  have hit : mdist o x < j%:R := archi_boundP (mdist_ge0 o x).
  exists j=> //; apply: lt_le_trans hit _.
  by rewrite ler_nat leqnSn.
apply: (@countable_locally_finite_metric_radon R V F C W mf bf
  (radon_locally_compact rh) fin cc _ _ cover).
- move=> x hx; have [j _ wx] := cover _ hx.
  by exists j=> //; exact (wc j _ wx).
move=> j; split; first exact (@metric_open_ball_open R V o _).
exact (le_lt_trans (measure_mono mf (wc j)) (fin _ (cc j))).
Qed.

(** Source for [aer_contact_far_restriction]: blueprint
    eq:ct:separated-estimate. A Borel restriction in the
    coordinate space preserves the order on arbitrary sets. *)
Lemma aer_contact_far_restriction (B : set X) :
    is_measure H -> is_radon_measure H -> borel_set B ->
    let G := measure_restrict H B in
    is_measure G /\ is_radon_measure G /\ forall U, (G U <= H U)%E.
Proof.
move=> mh rh bb G.
have mg := measure_restrict_is_measure mh B.
have bg := borel_regular_restrict_borel mh (radon_borel_regular mh rh) bb.
have sub U : (G U <= H U)%E := measure_mono mh (@subIsetr X B U).
exact (conj mg (conj (@aer_contact_dominated_radon G rh mg bg sub) sub)).
Qed.
End FarRadon.
