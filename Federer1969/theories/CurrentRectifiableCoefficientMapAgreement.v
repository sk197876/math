(** Federer (1969), 4.1.30, pp. 387–388:
    both intrinsic exterior coefficients depend only
    on the original partial map g=G restricted
    to W. An ambient replacement agreeing there
    keeps the normalized and unnormalised partial graphs,
    including their undefined and critical points. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialFunctionExtensionality PartialSourceTotalAgreement
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed
  CurrentRectifiableDifferentialImageUP CurrentRectifiableDifferentialImageSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_rectifiable_normalised_image_maps_equal]:
    the original normalized summand of 4.1.30,
    p. 388, has the same exact
    partial graph under agreement of the original
    maps on W. No differential outside that
    domain is used or chosen. *)
Theorem current_rectifiable_normalised_image_maps_equal (R:realType) n nu m
    (W:R_n R n->Prop) (F G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m):
  (forall x,W x->F x=G x)->
  @CurrentRectifiableNormalisedImage.value R n nu m W F xi=
    @CurrentRectifiableNormalisedImage.value R n nu m W G xi.
Proof.
move=>hAgree.
have hPartial:=@partial_source_total_agreement (R_n R n) (R_n R nu) W F G hAgree.
apply:partial_function_graph_extensionality=>x v.
rewrite (@CurrentRectifiableNormalisedImage.laws R n nu m W F xi x v)
  (@CurrentRectifiableNormalisedImage.laws R n nu m W G xi x v).
by rewrite /current_rectifiable_normalised_image_relation hPartial.
Qed.

(** Source for [current_rectifiable_differential_image_maps_equal]:
    the unnormalised coefficient in the source integral
    of 4.1.30, pp. 387–388, obeys
    the same original-domain equality. Critical points
    are retained, since this coefficient has no
    nonzero-Jacobian condition. *)
Theorem current_rectifiable_differential_image_maps_equal (R:realType) n nu m
    (W:R_n R n->Prop) (F G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m):
  (forall x,W x->F x=G x)->
  @CurrentRectifiableDifferentialImage.value R n nu m W F xi=
    @CurrentRectifiableDifferentialImage.value R n nu m W G xi.
Proof.
move=>hAgree.
have hPartial:=@partial_source_total_agreement (R_n R n) (R_n R nu) W F G hAgree.
apply:partial_function_graph_extensionality=>x v.
rewrite (@CurrentRectifiableDifferentialImage.laws R n nu m W F xi x v)
  (@CurrentRectifiableDifferentialImage.laws R n nu m W G xi x v).
by rewrite /current_rectifiable_differential_image_relation hPartial.
Qed.
