(** Federer (1969), 4.1.30, p. 388:
    the original scalar image integrands depend
    only on the map restricted to W.
    Exact partial-map agreement preserves the actual
    coefficients; outside W the original coefficient
    is defined and zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing PairingLinear
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality
  CurrentRectifiableDifferentialImageUP CurrentRectifiableDifferentialImageSealed
  CurrentRectifiableCoefficientMapAgreement CurrentRectifiableImageDensity
  CurrentRectifiablePairedIntegrands.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [current_rectifiable_action_integrand_maps_equal]:
    the original-domain compact localization in
    4.1.30, p. 388, preserves the
    exact first scalar partial integrand. No
    agreement of maps off W or
    extension of the differential domain is required. *)
Theorem current_rectifiable_action_integrand_maps_equal
    (R:realType) n nu m (W:R_n R n->Prop)
    (F G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m):
  (forall x,W x->F x=G x)->
  @current_rectifiable_action_integrand R n nu m W F xi k=
    @current_rectifiable_action_integrand R n nu m W G xi k.
Proof.
move=>hAgree.
have hCoefficient:=@current_rectifiable_differential_image_maps_equal
  R n nu m W F G xi hAgree.
have hPair x v:partial_function_graph
    (@CurrentRectifiableDifferentialImage.value R n nu m W F xi) x v->
    pairing v (k (F x))=pairing v (k (G x)).
  move=>hV.
  case:(pselect (W x))=>hWX;first by rewrite (hAgree x hWX).
  have hZero:partial_function_graph
      (@CurrentRectifiableDifferentialImage.value R n nu m W F xi) x 0.
    apply:(@CurrentRectifiableDifferentialImage.laws R n nu m W F xi x 0).2.
    left;by split.
  have hVZero:v=0:=partial_function_single_valued hV hZero.
  by rewrite hVZero -!pairing_leftE !linear0.
apply:partial_function_graph_extensionality=>x t.
rewrite !current_rectifiable_action_integrand_graph;split.
- move=>[v [hV hValue]];exists v;split.
  + by rewrite -hCoefficient.
  + by rewrite -(hPair x v hV).
- move=>[v [hV hValue]].
  have hVF:partial_function_graph
      (@CurrentRectifiableDifferentialImage.value R n nu m W F xi) x v.
    by rewrite hCoefficient.
  exists v;split;first exact:hVF.
  by rewrite (hPair x v hVF).
Qed.

(** Source for [current_rectifiable_image_pairing_maps_equal]:
    the exact original full-fibre density and
    its scalar pairing in 4.1.30,
    p. 388, survive the same original-domain
    localization. Every defined zero summand off
    W is retained in the full fibre. *)
Theorem current_rectifiable_image_pairing_maps_equal
    (R:realType) (h2:(1+1:R)!=0) n nu m (W:R_n R n->Prop)
    (F G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m):
  (forall x,W x->F x=G x)->
  @current_rectifiable_image_pairing R h2 n nu m W F xi k=
    @current_rectifiable_image_pairing R h2 n nu m W G xi k.
Proof.
move=>hAgree.
by rewrite /current_rectifiable_image_pairing
  (@current_rectifiable_image_density_maps_equal R h2 n nu m W F G xi hAgree).
Qed.
