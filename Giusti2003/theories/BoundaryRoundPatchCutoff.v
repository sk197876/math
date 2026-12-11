(** Giusti (2003), section 8.5 and Proposition 10.1.
    Choose a unit cutoff between concentric chart neighbourhoods,
    with its actual gradient supported in the larger one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP NormClassOneUP NormRegularity
  EuclideanLebesgueDimensions MeasureUP.
From Giusti2003 Require Import BoundaryCentredPatchCutoff.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryRoundPatchCutoff.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Theorem giusti_10_3_round_patch_cutoff (rho r : R) :
  rho < r ->
  exists (eta : X -> R^o) (J : X -> Hom X R^o) (C : set E) (L : R),
    norm_class_all_orders GX GS setT eta /\ is_norm_class_one_field NX NS setT eta J /\
    compact C /\ measure_measurable Leb C /\ (forall x, C x -> NX x < r) /\
    (forall x, NX x <= rho -> eta x = 1 /\ J x = 0) /\
    (forall x, `|eta x| <= 1) /\
    (forall x, ~ C x -> eta x = 0 /\ J x = 0) /\
    0 <= L /\ (forall x y, `|J x y| <= L*NX y).
Proof.
move=> hr.
have [eta [J [C [L [hInf [hEta [hC [hCM [hIn [hOne
  [hB [hOff [hL hJ]]]]]]]]]]]]] := @giusti_10_1_centred_patch_cutoff R m 0 rho r hr.
exists eta,J,C,L; split=> //; split=> //; split=> //; split=> //.
split; first by move=> x hx; have h := hIn x hx; rewrite subr0 in h.
split; last by split=> //; split.
move=> x hx; apply: hOne.
by rewrite subr0.
Qed.
End BoundaryRoundPatchCutoff.
