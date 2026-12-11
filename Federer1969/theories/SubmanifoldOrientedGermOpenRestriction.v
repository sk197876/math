(** Federer (1969), 4.1.31(2), pp. 389-390:
    the original local Hausdorff-current
    comparison persists after restricting to
    any original open neighbourhood of
    its component. Use the actual
    transitivity and linearity of open
    current restriction. Every local test
    and integral remains the original one. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormLinearDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  CurrentSpaces CurrentOpenRestriction CurrentOpenRestrictionTransitive
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction
  SubmanifoldOrientationUP SubmanifoldOrientationOpenRestriction
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentOpenRestriction
  SubmanifoldOrientationSetTransport SubmanifoldComponentConstancyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_oriented_germ_open_restriction]:
    the original support exclusion in
    4.1.31(2), p. 389, is
    local at each component point.
    Restriction to an open set
    containing that component preserves its
    exact original orientation and coefficient.
    There is no mass, representation
    or local Hausdorff-finiteness premise. *)
Theorem submanifold_oriented_germ_open_restriction
    (R:realType) (h2:(1+1:R)!=0) n m
    (U V:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hV:forall x,V x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) V x)
    (hVU:V `<=` U) (C:set (R_n R n))
    (hCV:C `<=` V) (hC:@is_euclidean_submanifold R n m 1%N C)
    (zeta:set_type (C:set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))))->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hZeta:@is_submanifold_orienting_field R h2 n m C zeta)
    (T:@current_space R h2 n U hU m) (r:R):
  @is_submanifold_oriented_current_germ R h2 n m U hU C zeta T r ->
  @is_submanifold_oriented_current_germ R h2 n m V hV C zeta
    (@current_open_restriction R h2 n m V U hV hU hVU T) r.
Proof.
move=>hGerm b.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT:=real_norm_metric_space hNX.
have [O [hO [hOU [hOpenO [hPoint [S [hS hEqual]]]]]]]:=hGerm b.
pose W:=O `&` V.
pose hW:=fun x (hx:W x)=>@norm_domain_intersection_interior R X NX
  O V x (@hO x hx.1) (@hV x hx.2).
pose hWO:=fun (x:X) (hx:W x)=>hx.1.
pose hWV:=fun (x:X) (hx:W x)=>hx.2.
pose hWU:=fun (x:X) (hx:W x)=>@hOU x hx.1.
pose sourceField:=@submanifold_orientation_restriction R h2 n m C O zeta.
pose targetField:=@submanifold_orientation_restriction R h2 n m C W zeta.
pose S':=@current_open_restriction R h2 n m W O hW hO hWO S.
have hOpenV:@open XT V.
  rewrite openE=>x hx.
  exact:(@norm_domain_interior_neighbourhood R X NX hNX V x).1 (@hV x hx).
have hOpenW:@open XT W:=openI hOpenO hOpenV.
have hSectionClass:=@euclidean_submanifold_open_restriction R n m 1%N
  C O hC hOpenO.
have hSectionOrientation:=@submanifold_orientation_restriction_laws R h2 n m
  C O zeta hOpenO hZeta.
have hRestrictedAction:=@submanifold_orientation_current_open_restriction R h2 n m
  O W hO hW hWO (C `&` O) sourceField hSectionClass hSectionOrientation S hS.
have hCarrier:(C `&` O) `&` W=C `&` W.
  apply/seteqP;split=>x hx.
  - exact:conj hx.1.1 hx.2.
  - exact:conj (conj hx.1 hx.2.1) hx.2.
have hFieldValues
    (a:set_type (((C `&` O) `&` W):set XT))
    (c:set_type ((C `&` W):set XT)):
  set_val a=set_val c ->
  (@submanifold_orientation_restriction R h2 n m (C `&` O) W sourceField) a=
    targetField c.
  move=>hSame.
  rewrite /targetField /sourceField /submanifold_orientation_restriction.
  congr (zeta _);apply:val_inj;exact:hSame.
have hAction:=@submanifold_orientation_current_set_transport R h2 n m W hW
  ((C `&` O) `&` W) (C `&` W)
  (@submanifold_orientation_restriction R h2 n m (C `&` O) W sourceField)
  targetField S' hCarrier hFieldValues hRestrictedAction.
have hViaV:=@current_open_restriction_transitive R h2 n m W V U
  hW hV hU hWV hVU hWU T.
have hViaO:=@current_open_restriction_transitive R h2 n m W O U
  hW hO hU hWO hOU hWU T.
have hRestriction:
    @current_open_restriction R h2 n m W V hW hV hWV
      (@current_open_restriction R h2 n m V U hV hU hVU T)=r*:S'.
  by rewrite hViaV -hViaO hEqual linearZ.
exists W,hW,hWV;split;first exact:hOpenW.
split;first exact:conj hPoint (@hCV (set_val b) (set_valP b)).
exists S';split;[exact:hAction|exact:hRestriction].
Qed.
