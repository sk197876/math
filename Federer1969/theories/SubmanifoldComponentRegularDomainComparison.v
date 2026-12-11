(** Federer (1969), 4.1.31(2), pp. 389-390:
    the original component comparison on
    the canonical open domain obtained
    by deleting extraneous current support.
    On this domain the component
    is relatively closed and its
    actual Hausdorff orientation current exists.
    No whole-U Hausdorff finiteness is
    inferred or added as a premise. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  CurrentSpaces CurrentBoundary CurrentOpenRestriction FlatCurrentsUP
  EuclideanSubmanifoldUP EuclideanSubmanifoldComponents HausdorffMeasure
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentSealed SubmanifoldComponentConstancyUP
  SubmanifoldComponentLocalConstancy CurrentExtraneousSupportDomain
  CurrentComponentRelativeClosed RelativelyClosedSubmanifoldSubsetFinite
  SubmanifoldOrientedGermOpenRestriction SubmanifoldOrientedGermSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ComponentRegularDomainComparison.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation m:=j.+1.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation VT:=(real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable B:set X.
Hypothesis hBU:B `<=` U.
Hypothesis hB:@is_euclidean_submanifold R n m 1%N B.
Variable a:X.
Local Notation C:=(@connected_component XT B a).
Local Notation CT:=[the topologicalType of set_type (C:set XT)].
Variable T:@current_space R h2 n U hU m.
Hypothesis hLocal:@is_locally_flat_current R h2 n m U hU T.
Local Notation support:=(@current_support R h2 n U hU m T).
Hypothesis hExtraneous:@closed (subspace (U:set XT)) (support `\` B).
Hypothesis hBoundary:@current_support R h2 n U hU j
  (@current_boundary R h2 n j U hU T) `<=` U `\` B.
Hypothesis hMeet:exists x:X,C x /\ support x.
Local Notation O:=(U `\` (support `\` B)).
Let hOpenO:=@current_extraneous_support_open_domain R h2 n m U hU B T hExtraneous.
Let hO:=fun x (hx:O x)=>
  (@norm_domain_interior_neighbourhood R X NX hNX O x).2
    (open_nbhs_nbhs (conj hOpenO hx)).
Let hOU:=fun (x:X) (hx:O x)=>hx.1.
Local Notation restriction:=(@current_open_restriction R h2 n m O U hO hU hOU).

(** Source for [submanifold_component_regular_domain_constancy]:
    every original orientation of C
    gives the printed nonzero constant
    and support exclusion on the
    full canonical neighbourhood of C,
    4.1.31(2), pp. 389-390.
    Relative closedness and all compact
    local Hausdorff bounds are consequences
    of the original hypotheses. The
    original whole-U neighbourhood comparison
    remains available separately, without a
    whole-U finiteness or representation premise. *)
Theorem submanifold_component_regular_domain_constancy:
  (exists zeta:CT->VT,@is_submanifold_orienting_field R h2 n m C zeta) /\
  (C `<=` support) /\
  forall eta:CT->VT,@is_submanifold_orienting_field R h2 n m C eta ->
    exists r:R,exists P:@current_space R h2 n O hO m,
      r!=0 /\ @is_submanifold_orientation_current R h2 n m O hO C eta P /\
      @current_support R h2 n O hO m (restriction T-r*:P) `<=` O `\` C.
Proof.
have [hOrientable [hCS hAll]]:=@submanifold_component_local_constancy R h2 n j
  U hU B hBU hB a T hLocal hExtraneous hBoundary hMeet.
have hCB:C `<=` B:=@connected_component_sub XT B a.
have hCO:C `<=` O.
  move=>x hx;split;first exact:(@hBU x (@hCB x hx)).
  move=>hBad;exact:hBad.2 (@hCB x hx).
have [x [hxC hxSupport]]:=hMeet.
have haB:B a:=@connected_component_sub XT B x a
  (@connected_component_sym XT B a x hxC).
have hClosed:=@current_supported_component_relative_closed R h2 n m U hU B T
  a haB hCS.
have hClass:=@euclidean_submanifold_component R n m 1%N B a hB.
have hFinite:=@relatively_closed_submanifold_subset_compact_finite R n m
  B C O hB hCB hClosed.
split;first exact:hOrientable.
split;first exact:hCS.
move=>eta hEta.
have [r [hR hGerm]]:=hAll eta hEta.
pose P:=@SubmanifoldOrientationCurrent.value R h2 n m O hO C eta
  hCO hClass hFinite hEta.
have hP:=@SubmanifoldOrientationCurrent.laws R h2 n m O hO C eta
  hCO hClass hFinite hEta.
have hRestricted:=@submanifold_oriented_germ_open_restriction R h2 n m
  U O hU hO hOU C hCO hClass eta hEta T r hGerm.
exists r,P;split;first exact:hR.
split;first exact:hP.
exact:(@submanifold_oriented_germ_support_iff R h2 n m O hO C hCO hClass
  eta hEta (restriction T) P hP r).1 hRestricted.
Qed.
End ComponentRegularDomainComparison.
