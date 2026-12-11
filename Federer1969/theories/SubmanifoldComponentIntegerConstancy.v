(** Federer (1969), 4.1.31(2), p. 390:
    the coefficient selected on an entire
    connected component is an integer when
    the original current is locally rectifiable.
    The existing common patch labels and
    local integer law give this postscript
    without a new representation or mass
    premise. Every original orientation has
    a nonzero signed integer coefficient in
    the actual current germ on U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentBoundary CurrentSupportGeometry
  FlatCurrentsUP IntegralCurrentClassesUP EuclideanSubmanifoldUP
  SubmanifoldOrientationUP SubmanifoldOrientationConnected
  SubmanifoldConstancyPatchUP SubmanifoldConstancyPatchInteger
  SubmanifoldComponentConstancyUP SubmanifoldComponentPatchTopology
  SubmanifoldComponentPatchCover SubmanifoldComponentFieldGluing
  SubmanifoldComponentCurrentGerm SubmanifoldComponentSupport
  SubmanifoldOrientedGermSign.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentIntegerConstancy.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable B : set X.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Variable a : X.
Local Notation C := (@connected_component XT B a).
Local Notation CT := [the topologicalType of set_type (C:set XT)].
Variable T : @current_space R h2 n U hU m.
Hypothesis hLocal : @is_locally_flat_current R h2 n m U hU T.
Hypothesis hLocalRect : @is_locally_rectifiable_current R h2 n U hU m T.
Hypothesis hExtraneous : @closed (subspace (U:set XT))
  (@current_support R h2 n U hU m T `\` B).
Hypothesis hBoundary : @current_support R h2 n U hU j
  (@current_boundary R h2 n j U hU T) `<=` U `\` B.
Hypothesis hMeet : exists x:X,C x /\ @current_support R h2 n U hU m T x.
Local Notation I := (@submanifold_component_patch R h2 n j U hU B C T).
Local Notation base := (@component_patch_base R h2 n j U hU B C T).
Local Notation Q := (@component_patch_carrier R h2 n j U hU B C T).
Local Notation coefficient := (@component_patch_coefficient R h2 n j U hU B C T).
Local Notation eta := (fun i => @component_patch_field R h2 n j U hU B C T i).
Local Notation laws := (@component_patch_laws R h2 n j U hU B C T).
Local Notation P := (@component_patch_on_component R h2 n j U hU B a T).

(** Source for [submanifold_component_positive_integer_constancy]:
    the positive coefficient in the original
    component gluing is a positive integer,
    4.1.31(2), p. 390. All original
    certified patch coefficients retain that same
    value. No compact Hausdorff finiteness of
    the whole component, finite global mass,
    normality or integration representation is assumed. *)
Theorem submanifold_component_positive_integer_constancy :
  exists q:nat,exists zeta:CT->VT,
    (0<q)%N /\ @is_submanifold_orienting_field R h2 n m C zeta /\
    (C `<=` @current_support R h2 n U hU m T) /\
    @is_submanifold_oriented_current_germ R h2 n m U hU C zeta T q%:R /\
    forall i:I,coefficient i=q%:R.
Proof.
have hCover := @submanifold_component_patch_cover R h2 n j U hU B hBU hB a T
  hLocal hExtraneous hBoundary.
have hPositive := @submanifold_component_patch_positive_anchor R h2 n j U hU B
  hBU hB a T hLocal hExtraneous hBoundary hMeet.
have [r [zeta [hR [hZeta [hLabels hFields]]]]] :=
  @submanifold_component_positive_field_gluing R h2 n j U hU B hBU hB a T
    hCover hPositive.
have [i [c [hc hCoefficientPositive]]] := hPositive.
have [q [hQ hInteger]] := @submanifold_constancy_patch_positive_integer
  R h2 n j U hU B hBU hB T hLocalRect
  (set_val (base i)) (Q i) (coefficient i) (eta i) (laws i)
  hCoefficientPositive.
have hIntegerR : r=q%:R := eq_trans (esym (hLabels i)) hInteger.
have hSupport := @submanifold_positive_component_support R h2 n j U hU B
  hBU hB a T r hR hLabels.
have hGerm := @submanifold_component_patches_give_germ R h2 n j U hU B
  hBU hB a T hLocal hExtraneous hBoundary r zeta hLabels hFields.
rewrite hIntegerR in hGerm.
exists q,zeta;split;first exact hQ.
split;first exact hZeta.
split;first exact hSupport.
split;first exact hGerm.
move=>k;exact:eq_trans (hLabels k) hIntegerR.
Qed.

(** Source for [submanifold_component_signed_integer_constancy]:
    for every original orientation of C
    the coefficient of 4.1.31(2), p. 390,
    is a nonzero signed integer. The
    comparison remains the exact original-U
    germ. An orientation current on the
    whole of U is not supplied as
    a new premise or constructed from
    an unproved whole-component finiteness assertion. *)
Theorem submanifold_component_signed_integer_constancy
    (zeta:CT->VT)
    (hZeta:@is_submanifold_orienting_field R h2 n m C zeta) :
  exists k:int,k!=0 /\
    @is_submanifold_oriented_current_germ R h2 n m U hU C zeta T k%:~R.
Proof.
have [q [theta [hQ [hTheta [hSupport [hGerm hLabels]]]]]] :=
  submanifold_component_positive_integer_constancy.
have hPositive : (0:R)<q%:R by rewrite ltr0n.
have hRealNonzero : (q%:R:R)!=0 := lt0r_neq0 hPositive.
have hIntegerNonzero : (Posz q)!=0.
  apply/eqP=>hZero.
  have hCast := congr1 (fun k:int=>(k%:~R:R)) hZero.
  change ((q%:R:R)=0) in hCast.
  exact:(negP hRealNonzero) (introT eqP hCast).
have [hSame|hOpposite] := @submanifold_orientations_at_most_two R h2 n m C
  theta zeta hTheta hZeta (@component_connected XT B a).
- exists (Posz q);split;first exact hIntegerNonzero.
  by rewrite hSame.
- exists (-Posz q)%Z;split;first by rewrite oppr_eq0.
  rewrite mulrNz hOpposite.
  exact:(@submanifold_oriented_current_germ_opposite R h2 n m U hU C
    theta T q%:R hGerm).
Qed.
End ComponentIntegerConstancy.
