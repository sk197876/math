(** Federer (1969), 4.2.26, p. 426: the classes of polyhedral chains
    modulo nu.  "Furthermore we let
      P^nu_m(U) = {(T)^nu: T in P_m(U)}."
    Here P_m(U) is the group of integral polyhedral chains of 4.1.22,
    p. 379 ([is_integral_polyhedral_current], PolyhedralCurrentUnion.v),
    and (T)^nu is the coset of T in F^nu_m(U) = F_m(U)/[F_m(U) cap
    {T: T = 0 mod nu}] ([nu_flat_chain_class],
    FlatChainsModNuCongruence.v), defined on the carrier of F_m(U).
    Since P_m(U) c I_m(U) c R_m(U) c F_m(U) (4.1.24, p. 381), every
    T in P_m(U) has a coset, and P^nu_m(U) c R^nu_m(U). *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces TopologicalGroupUP
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion AdditiveSubgroupRepresentationUP
  IntegralCurrentGroupSpaces FlatChainsModNuFactor FlatChainsModNuSize
  FlatChainsModNuCongruence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuPolyhedral.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation C d:=(@current_space R h2 n U hU d).
Local Notation GG d:=(@global_integral_flat_current_group R h2 n d U hU).
Local Notation ginc d:=(@global_integral_flat_current_inclusion R h2 n d U hU).
Local Notation hGG d:=
  (@global_integral_flat_current_group_laws R h2 n d U hU).
Local Notation Poly d T:=(@is_integral_polyhedral_current R h2 n d U hU T).
Local Notation class d z:=(@nu_flat_chain_class R h2 n U hU nu d z).

(** Source for [nu_polyhedral_classes]: Federer 4.2.26, p. 426,
    "Furthermore we let P^nu_m(U) = {(T)^nu: T in P_m(U)}".
    Definition, on the carrier of F_m(U), as for R^nu_m(U)
    ([nu_rect_classes]). *)
Definition nu_polyhedral_classes m:
  set (@nu_flat_chain_group R h2 n U hU nu m):=
  [set t|exists z,Poly m (ginc m z)/\t=class m z].

(** Source for [federer_4_2_26_polyhedral_classes]: Federer 4.2.26,
    p. 426, "P^nu_m(U) = {(T)^nu: T in P_m(U)}".  Direct formalisation
    of the content of the definition: every T in P_m(U) lies in F_m(U)
    (4.1.24, p. 381), hence has a coset (T)^nu, which belongs to
    P^nu_m(U); and P^nu_m(U) c R^nu_m(U), because P_m(U) c R_m(U). *)
Theorem federer_4_2_26_polyhedral_classes m:
  (forall T:C m,Poly m T->
    exists z,ginc m z=T/\@nu_polyhedral_classes m (class m z))/\
  (forall t,@nu_polyhedral_classes m t->
    @nu_rect_classes R h2 n U hU nu m t).
Proof.
split.
  move=> T hT.
  have hTI:=@integral_polyhedral_current_is_integral R h2 n m U hU T hT.
  have hTR:=@integral_current_is_rectifiable R h2 n m U hU T hTI.
  have hTF:=@rectifiable_current_is_integral_flat R h2 n m U hU T hTR.
  have [z ez]:=additive_subgroup_representation_full (hGG m) hTF.
  by exists z; split=> //; exists z; split=> //; rewrite ez.
move=> t [z [hz ->]]; exists z; split=> //.
apply: (@integral_current_is_rectifiable R h2 n m U hU).
exact: (@integral_polyhedral_current_is_integral R h2 n m U hU).
Qed.

End NuPolyhedral.
