(** Gilbarg and Trudinger (2001), Lemma 7.3, p. 150.
    The order-one classical multiindex derivative of the
    regularisation is the corresponding differential entry. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP NormDifferentialDirectional NormHigherDifferentialFirst
  NormHigherMultiPartialUP ContinuousMultilinearOne ContinuousMultilinearSealed FiniteCoordinates.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevFirstOrderTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FirstPartial.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Z := (fun i => @ContinuousMultilinear.space R i X R^o NX NS GX GS).
Local Notation ev := (fun i => @ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZN := (fun i => @ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Local Notation hZ := (fun i => @ContinuousMultilinear.laws R i X R^o NX NS GX GS).
Local Notation ex := (@coordinate_basis R n).

Lemma gt_7_3_first_partial_differential (U : set X) (f : X -> R^o)
    (j : 'I_n) x b (D : Hom X R^o) :
  has_norm_differential NX NS U f x D ->
  has_norm_multi_partial NX ev ZN U f (gt_one_coordinate_multiindex j) x b ->
  D (ex j) = b.
Proof.
move=> hd [z [hz eb]].
have h := (@norm_higher_differential_first R X R^o NX NS GX GS Z ev ZN hZ U f x z).1 hz.
have he := norm_differential_unique GX GS hd h.
rewrite he.
change (ev 1%N [ffun _ : 'I_1 => ex j] z = b).
rewrite -eb; congr (ev 1%N _ z).
apply/ffunP=> a; rewrite /norm_multi_partial_arguments !ffunE.
by rewrite (tnth_nth (0:X)) gt_7_22_coordinate_word; case: a=> -[|a].
Qed.
End FirstPartial.
