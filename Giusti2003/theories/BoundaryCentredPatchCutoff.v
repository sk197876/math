(** Giusti (2003), section 8.5 and Proposition 10.1.
    Choose a unit cutoff between concentric chart neighbourhoods,
    with its actual gradient supported in the larger one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP NormClassOneUP NormRegularity NormOpenDomainLaws
  EuclideanNormClosedBalls MetricClosedBalls SmoothCompactSet
  EuclideanLebesgueDimensions MeasureUP BorelRegularMeasureUP TopologicalBorel.
From Giusti2003 Require Import BoundaryPatchCutoff.
From Giusti2003 Require Import BoundaryCutoffPlateau.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCentredPatchCutoff.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Theorem giusti_10_1_centred_patch_cutoff (z : X) (rho r : R) :
  rho < r ->
  exists (eta : X -> R^o) (J : X -> Hom X R^o) (C : set E) (L : R),
    norm_class_all_orders GX GS setT eta /\ is_norm_class_one_field NX NS setT eta J /\
    compact C /\ measure_measurable Leb C /\ (forall x, C x -> NX (x-z) < r) /\
    (forall x, NX (x-z) <= rho -> eta x = 1 /\ J x = 0) /\
    (forall x, `|eta x| <= 1) /\
    (forall x, ~ C x -> eta x = 0 /\ J x = 0) /\
    0 <= L /\ (forall x y, `|J x y| <= L*NX y).
Proof.
move=> hr.
pose U : set X := [set x | NX (x-z) < r].
have hU x (hx : U x) : norm_domain_interior NX U x :=
  @norm_open_ball_domain_interior R X NX GX z r x hx.
pose K := [set x : T | NX (x-z) <= rho].
have hK0 := @euclidean_norm_closed_ball_compact R m (z:T) rho.
have eK : metric_closed_ball (z:T) rho = K.
  by rewrite euclidean_norm_closed_ballE.
rewrite eK in hK0.
have hKU : K `<=` U.
  by move=> x hx; exact: le_lt_trans hx hr.
pose A := @Build_smooth_compact_set R X NX GX U K hKU hK0.
have [eta [J [C [W [L [hInf [hEta [hC [hCU [hW [hKW [hOne [hRange [hOff [hL hJ]]]]]]]]]]]]]]] :=
  @giusti_10_3_patch_cutoff R m U hU A.
have hCZ := @giusti_10_3_cutoff_plateau_differential_zero R m eta J W hEta hW hOne.
have hCM := @borel_regular_borel_measurable R E Leb (@euclidean_lebesgue_is_measure R m) (@euclidean_lebesgue_borel_regular R m) C
  (closed_borel_set (compact_closed (@metric_hausdorff R E) hC)).
exists eta,J,C,L; split=> //; split=> //; split=> //; split=> //.
split; first exact: hCU.
split; first by move=> x hx; exact: (conj (@hOne x (@hKW x hx)) (@hCZ x (@hKW x hx))).
split; last by split=> //.
move=> x; have /andP[h0 h1] := hRange x.
by rewrite ger0_norm.
Qed.
End BoundaryCentredPatchCutoff.
