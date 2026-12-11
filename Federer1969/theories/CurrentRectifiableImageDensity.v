(** Federer (1969), 4.1.30, p. 388:
    eta is the original full-fibre sum of
    the intrinsic normalized image coefficient. This
    abbreviation uses the already independently specified
    opaque sum operation; no further choice witness,
    default differential or fibre restriction is exposed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  PartialFunctionUP CurrentAreaFibreSumUP CurrentAreaFibreDensitySealed
  CurrentAreaFibreSupportMapAgreement CurrentRectifiableNormalisedImageUP
  CurrentRectifiableNormalisedImageSealed CurrentRectifiableCoefficientMapAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_rectifiable_image_density]: eta in
    the second image-current formula of 4.1.30,
    p. 388. The indexing fibre is
    the full original inverse image, and the
    preceding partial normalized coefficient supplies its
    actual definedness conditions. *)
Definition current_rectifiable_image_density (R:realType)
    (h2:(1+1:R)!=0) n nu m (W:R_n R n->Prop)
    (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m):=
  @CurrentAreaFibreDensity.value R h2 (R_n R n) nu m G
    (@CurrentRectifiableNormalisedImage.value R n nu m W G xi).

(** Source for [current_rectifiable_image_density_graph]: the
    exact original full-fibre formula for eta in
    4.1.30, p. 388, including its
    actual partial domain and every zero summand. *)
Theorem current_rectifiable_image_density_graph (R:realType)
    (h2:(1+1:R)!=0) n nu m (W:R_n R n->Prop)
    (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m) y eta:
  partial_function_graph (@current_rectifiable_image_density R h2 n nu m W G xi) y eta<->
  @is_current_area_fibre_sum R (R_n R n) nu m G
    (@CurrentRectifiableNormalisedImage.value R n nu m W G xi) y eta.
Proof. exact:CurrentAreaFibreDensity.laws. Qed.

(** Source for [current_rectifiable_image_density_maps_equal]:
    the actual partial eta of 4.1.30,
    p. 388, is unchanged under replacing
    G off W. The original full fibres
    are compared through their defined zero coefficients;
    exceptional points on W are never filled in. *)
Theorem current_rectifiable_image_density_maps_equal (R:realType)
    (h2:(1+1:R)!=0) n nu m (W:R_n R n->Prop)
    (F G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m):
  (forall x,W x->F x=G x)->
  @current_rectifiable_image_density R h2 n nu m W F xi=
    @current_rectifiable_image_density R h2 n nu m W G xi.
Proof.
move=>hAgree.
have hU:=@current_rectifiable_normalised_image_maps_equal R n nu m W F G xi hAgree.
rewrite /current_rectifiable_image_density -hU.
apply:(@current_area_fibre_density_support_maps_equal R h2 (R_n R n) nu m F G
  (@CurrentRectifiableNormalisedImage.value R n nu m W F xi) W _ hAgree).
move=>x hOutside.
apply:(@CurrentRectifiableNormalisedImage.laws R n nu m W F xi x 0).2.
left;by split.
Qed.
