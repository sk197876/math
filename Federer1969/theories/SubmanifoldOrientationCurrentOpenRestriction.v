(** Federer (1969), 4.1.31(2), p.390:
    the actual oriented Hausdorff current
    restricts to its literal manifold section
    B intersect O. The orientation is the
    existing restricted field. Only its original
    all-test action is a current premise;
    no local Hausdorff finiteness is added. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  CurrentCoefficientNorms CurrentSpaces CurrentOpenRestriction
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationExtension
  SubmanifoldOrientationAmbientAction SubmanifoldOrientationOpenRestriction
  CurrentRectifiableSourceUP CurrentRectifiableSourceOpenRestriction
  CurrentRectifiableSourceOrientationAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_current_open_restriction]:
    the actual current under open restriction
    retains exactly the original relative Hausdorff
    pairing integral on B intersect O.
    The zero extension used inside the proof
    is derived from the supplied orienting field.
    See Federer 4.1.31(2), p. 390. *)
Theorem submanifold_orientation_current_open_restriction
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U O : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (hO : forall x,O x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) O x)
    (hOU : O `<=` U)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (hB : @is_euclidean_submanifold R n m 1%N B)
    (hZeta : @is_submanifold_orienting_field R h2 n m B zeta)
    (T : @current_space R h2 n U hU m) :
  @is_submanifold_orientation_current R h2 n m U hU B zeta T ->
  @is_submanifold_orientation_current R h2 n m O hO (B `&` O)
    (@submanifold_orientation_restriction R h2 n m B O zeta)
    (@current_open_restriction R h2 n m O U hO hU hOU T).
Proof.
move=> hT.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose A := B `&` O.
pose eta := @submanifold_orientation_restriction R h2 n m B O zeta.
have [g [hOn [hOff [hMeas hUnit]]]] :=
  @submanifold_orientation_measurable_extension R h2 n m B zeta hB hZeta.
have hOriginal := @submanifold_orientation_current_ambient_action R h2 n m U hU
  B zeta g T hB hOn hOff hT.
pose h := fun x=>if pselect (O x) then g x else 0.
have hSame : forall x,O x->g x=h x.
  move=> x hx; rewrite /h; case: pselect=> hOx; [reflexivity|exact: False_ind _ (hOx hx)].
have hRestricted := @current_rectifiable_source_open_restriction_agreement R h2 n m
  U O hU hO hOU g h T hOriginal hSame.
have hOpen : @open XT O.
  rewrite openE=> x hx; exact: (@norm_domain_interior_neighbourhood R X NX hNX O x).1
    (@hO x hx).
have hA := @euclidean_submanifold_open_restriction R n m 1%N B O hB hOpen.
have hOnA : forall a : set_type (A : set XT),h (set_val a)=eta a.
  move=> a; have ha := set_valP a.
  rewrite /h; case: pselect=> hOx; last exact: False_ind _ (hOx ha.2).
  pose b : set_type (B : set XT) := exist _ (set_val a) (mem_set ha.1).
  have hField : eta a=zeta b.
    rewrite /eta /submanifold_orientation_restriction.
    congr (zeta _); apply: val_inj; reflexivity.
  exact: eq_trans (hOn b) (esym hField).
have hOffA : forall x,~A x->h x=0.
  move=> x hx; rewrite /h; case: pselect=> hOx; last reflexivity.
  apply: (@hOff x); move=> hBx; exact: hx (conj hBx hOx).
exact: (@current_rectifiable_source_orientation_action R h2 n m O hO A eta h
  (@current_open_restriction R h2 n m O U hO hU hOU T)
  hA hOnA hOffA hRestricted).
Qed.
