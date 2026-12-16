(** Menne (2012), proof of Lemma 6.1. Exhaustion by the
    interior domains of Lemma 7.3 of Gilbarg and Trudinger
    recovers the measure of the averaging subset. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanLebesgueBoxes
  MeasureUP MeasureBasic MeasureSplit MeasureFiniteClosure MeasureContinuityBelow ExtendedRealOrderLimit
  TopologicalBorel.
From GT2001 Require Import LocalMollification.
From Menne2012 Require Import InterpolationInteriorConvex.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationInteriorMass.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U A : set X) (v : R).
Local Notation core h := (@gt_7_3_interior_domain R m (U : set Y) h).
Local Notation recip j := ((j.+1%:R:R)^-1).

Theorem menne_6_1_interior_averaging_mass :
  open U -> measure_measurable Leb A -> A `<=` U -> Leb A=v%:E ->
  forall e, 0 < e -> exists j,
    measure_measurable Leb (A `&` core (recip j)) /\
    (Leb (A `\` core (recip j)) <= e%:E)%E.
Proof.
move=> open_U measured_A inside volume e e0.
pose F j := A `&` core (recip j).
have measured_core j : measure_measurable Leb (core (recip j)).
  apply: euclidean_borel_measurable; apply: open_borel_set.
  exact: (@menne_6_1_interior_open R m U (recip j)).
have measured j : measure_measurable Leb (F j).
  exact: (@measure_measurable_intersection R X Leb measure_Leb A (core (recip j)) measured_A (measured_core j)).
have increases j l : (j <= l)%N -> F j `<=` F l.
  move=> jl x [Ax cx].
  have compare : recip l <= recip j by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat.
  exact: (conj Ax (@menne_6_1_interior_nested R m U _ _ compare x cx)).
have union_value : (\bigcup_j F j)=A.
  apply/seteqP; split=> x; first by move=> [j _ [Ax _]].
  move=> Ax; have Ux := inside x Ax.
  rewrite -(@menne_6_1_interior_exhaustion R m U open_U) in Ux.
  by have [j _ cx] := Ux; exists j=> //.
have [_ lower] := @measure_continuity_below R X Leb measure_Leb F measured increases.
rewrite union_value volume in lower.
have threshold : ((v-e)%:E < v%:E)%E.
  by rewrite lte_fin ltrBlDr -[ltLHS]addr0 ltrD2l.
have [j hj] := lower.1 _ threshold.
have large := hj j (leqnn j).
exists j; split; first exact: measured.
pose E := A `\` core (recip j).
have sub_F : F j `<=` A by move=> x [Ax _].
have sub_E : E `<=` A by move=> x [Ax _].
have below : (Leb A < +oo)%E by rewrite volume ltry.
have finite_subset (S : set X) (sub : S `<=` A) : Leb S \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_Leb S)).
  exact: le_lt_trans (@measure_mono R X Leb measure_Leb S A sub) below.
have finite_F := fineK (finite_subset (F j) sub_F).
have finite_E := fineK (finite_subset E sub_E).
have partition : (Leb A = Leb (F j)+Leb E)%E := measured_core j A.
rewrite volume -finite_F -finite_E -EFinD in partition.
have sum := EFin_inj partition.
rewrite -finite_F lte_fin in large.
rewrite -finite_E lee_fin.
apply: ltW.
by move: large; rewrite ltrBlDr sum ltrD2l.
Qed.

End InterpolationInteriorMass.
