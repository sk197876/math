(** Federer (1969), 4.1.30, p. 388:
    the scalar coarea auxiliary depends only
    on the original partial map g=G|W.
    An ambient Lipschitz replacement agreeing on
    W preserves its exact graph, including
    genuine critical scalar zero and original exceptions. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionExtensionality
  PartialSourceTotalAgreement CurrentRectifiablePairingQuotientUP
  CurrentRectifiablePairingQuotientSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_rectifiable_pairing_quotient_maps_equal]:
    the original W-domain is the only
    map data used in the weighted-coarea
    reduction of 4.1.30, p. 388.
    Values of either ambient map outside
    W impose no additional hypothesis. *)
Theorem current_rectifiable_pairing_quotient_maps_equal (R:realType) n nu m
    (W:R_n R n->Prop) (F G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m):
  (forall x,W x->F x=G x)->
  @CurrentRectifiablePairingQuotient.value R n nu m W F xi k=
    @CurrentRectifiablePairingQuotient.value R n nu m W G xi k.
Proof.
move=>hAgree.
have hPartial:=@partial_source_total_agreement (R_n R n) (R_n R nu) W F G hAgree.
apply:partial_function_graph_extensionality=>x t.
rewrite (@CurrentRectifiablePairingQuotient.laws R n nu m W F xi k x t)
  (@CurrentRectifiablePairingQuotient.laws R n nu m W G xi k x t).
split; move=> [[hOutside hZero]|[d [hLinear [j [z [hWX [hApprox [hNorm [hExterior hValue]]]]]]]]].
- left;by split.
- right;exists d,hLinear,j,z;split;first exact:hWX.
  split;first by rewrite -hPartial.
  split;first exact:hNorm.
  split;first exact:hExterior.
  by rewrite -(@hAgree x hWX).
- left;by split.
- right;exists d,hLinear,j,z;split;first exact:hWX.
  split;first by rewrite hPartial.
  split;first exact:hNorm.
  split;first exact:hExterior.
  by rewrite (@hAgree x hWX).
Qed.
