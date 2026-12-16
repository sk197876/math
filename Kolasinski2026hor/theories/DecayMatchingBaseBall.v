(** Kolasiński, Lemma 9.22. The open ball used for interpolation
    and the closed ball used for the good-base norm have the same
    omitted measure, since their boundary sphere is Lebesgue null. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume
  InnerMetric InnerNormedTopology CoveringFamilyUP MetricClosedBalls TopologicalBorel MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction.
From MK2 Require Import DecayMatchingNormTriangle.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingBaseBall.
Variables (R : realType) (k : nat).
Local Notation m := (k.+1).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (s : R) (G : set X).
Local Notation U := (@metric_open_ball R X 0 s).
Local Notation C := (@metric_closed_ball R X 0 s).

Theorem mk2_9_22_base_ball_data :
  0 < s -> measure_measurable Leb U /\ measure_measurable Leb C /\ U `<=` C /\
  Leb U = (omega*s^+m)%:E /\ 0 < omega*s^+m /\ Leb C=Leb U /\ Leb (U `\` G)=Leb (C `\` G).
Proof.
move=> s0.
have UC : U `<=` C by move=> x Ux; exact: ltW Ux.
have measured_U : measure_measurable Leb U := euclidean_borel_measurable (open_borel_set (@metric_open_ball_open R X 0 s)).
have measured_C : measure_measurable Leb C := euclidean_borel_measurable (closed_borel_set (@metric_closed_ball_closed R X 0 s)).
have volume : Leb U = (omega*s^+m)%:E.
  have same : U = [set x : X | `|x-0| < s].
    by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite same (@euclidean_ball_measure R m 0 s s0).
have positive := mulr_gt0 (@euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m s0).
have same_volume H : H `<=` C -> Leb (U `&` H)=Leb H.
  move=> HC.
  have eq := @mk2_9_22_closed_base_restriction R k s H s0 HC.
  have at_whole := congr1 (fun mu => mu setT) eq.
  by rewrite /measure_restrict !setIT in at_whole.
have eq_C : Leb C=Leb U.
  have eq := same_volume C (@subset_refl _ C).
  by rewrite (setIidl UC) in eq.
have eq_holes : Leb (U `\` G)=Leb (C `\` G).
  have eq := same_volume (C `\` G) (fun x hx => hx.1).
  have collapse : U `&` (C `\` G) = U `\` G.
    apply/seteqP; split=> x; first by move=> [Ux [_ Gx]]; split.
    by move=> [Ux Gx]; split=> //; split; first exact: UC x Ux.
  by rewrite collapse in eq.
exact: (conj measured_U (conj measured_C (conj UC (conj volume (conj positive (conj eq_C eq_holes)))))).
Qed.

End DecayMatchingBaseBall.
