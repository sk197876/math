(** Federer (1969), 4.1.31, pp. 390-391:
    restrict the original oriented current
    to an open section, then
    identify that section with its
    equal original point set. This
    is the actual manifold-current comparison
    used after boundary straightening. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  CurrentSpaces CurrentOpenRestriction EuclideanSubmanifoldUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationOpenRestriction SubmanifoldOrientationSetTransport
  SubmanifoldOrientationCurrentOpenRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_current_equal_section]:
    the original Hausdorff current and
    its unit orientation on the
    open manifold section are retained
    at every original point and
    test, 4.1.31, pp. 390-391.
    No compactness, local Hausdorff-finiteness,
    mass, normality or representation premise
    is needed for restriction of
    the supplied actual current. *)
Theorem submanifold_orientation_current_equal_section
    (R:realType) (h2:(1+1:R)!=0) n m
    (U O:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hO:forall x,O x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) O x)
    (hOU:O `<=` U) (B A:set (R_n R n))
    (zeta:set_type (B:set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))))->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hB:@is_euclidean_submanifold R n m 1%N B)
    (hZeta:@is_submanifold_orienting_field R h2 n m B zeta)
    (T:@current_space R h2 n U hU m)
    (hT:@is_submanifold_orientation_current R h2 n m U hU B zeta T):
  B `&` O=A ->
  exists eta:set_type (A:set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))))->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m),
    @is_submanifold_orienting_field R h2 n m A eta /\
    @is_submanifold_orientation_current R h2 n m O hO A eta
      (@current_open_restriction R h2 n m O U hO hU hOU T).
Proof.
move=>hEqual.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT:=real_norm_metric_space hNX.
pose AT:=[the topologicalType of set_type (A:set XT)].
pose BWT:=[the topologicalType of set_type ((B `&` O):set XT)].
pose VT:=real_norm_metric_space (@current_vector_mass_real_norm R h2 n m).
have hInB (a:AT):B (set_val a).
  have hPoint:(B `&` O) (set_val a) by rewrite hEqual;exact:set_valP a.
  exact:hPoint.1.
pose eta (a:AT):VT:=zeta (exist _ (set_val a) (mem_set (hInB a))).
pose original:=@submanifold_orientation_restriction R h2 n m B O zeta.
have hValues (b:BWT) (a:AT):set_val b=set_val a->original b=eta a.
  move=>hSame.
  rewrite /original /submanifold_orientation_restriction /eta.
  congr (zeta _);apply:val_inj;exact:hSame.
have hOpen:@open XT O.
  rewrite openE=>x hx.
  exact:(@norm_domain_interior_neighbourhood R X NX hNX O x).1 (@hO x hx).
have hOrient:=@submanifold_orientation_restriction_laws R h2 n m B O zeta
  hOpen hZeta.
have hAction:=@submanifold_orientation_current_open_restriction R h2 n m
  U O hU hO hOU B zeta hB hZeta T hT.
exists eta;split.
- exact:(@submanifold_orienting_field_set_transport R h2 n m
    (B `&` O) A original eta hEqual hValues hOrient).
- exact:(@submanifold_orientation_current_set_transport R h2 n m O hO
    (B `&` O) A original eta
    (@current_open_restriction R h2 n m O U hO hU hOU T)
    hEqual hValues hAction).
Qed.
