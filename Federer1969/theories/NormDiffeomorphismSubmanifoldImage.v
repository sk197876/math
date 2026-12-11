(** Federer (1969), 4.1.31, p. 391:
    a class-one diffeomorphism transports
    the original submanifold to its
    actual image. Restrict each earlier
    straightening inside the original source,
    then compose it with the given
    inverse. No ambient extension is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormLinearDomainLaws NormDiffeomorphismUP
  NormDiffeomorphismComposition NormDiffeomorphismSourceRestriction
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  GrassmannSubspaces EuclideanInnerProduct EuclideanSubmanifoldUP
  SubmanifoldStraighteningMembership.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [norm_diffeomorphism_submanifold_image]:
    the submanifold f(B) oriented in
    4.1.31, p. 391. All
    chart domains remain inside the
    given open source and target;
    empty sets and dimension zero
    require no selected base point. *)
Theorem norm_diffeomorphism_submanifold_image (R : realType) n m
    (U V B : set (R_n R n)) (f g : R_n R n -> R_n R n) :
  is_norm_diffeomorphism
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N ->
  B `<=` U -> @is_euclidean_submanifold R n m 1 B ->
  @is_euclidean_submanifold R n m 1 (f @` B).
Proof.
move=> hD hBU hB y [b hBb <-].
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
have [T [D [sigma [tau [Z hChart]]]]] := hB b hBb.
pose hChartD := submanifold_straightening_diffeomorphism hChart.
pose W := T `&` U.
have hWOpen x (hx : W x) : norm_domain_interior NX W x.
  exact: (@norm_domain_intersection_interior R X NX T U x
    (@norm_class_continuous R X X NX NX hNX hNX T sigma 1%N
      (norm_diffeomorphism_forward_class hChartD) x hx.1).1
    (@norm_class_continuous R X X NX NX hNX hNX U f 1%N
      (norm_diffeomorphism_forward_class hD) x hx.2).1).
have hWT : W `<=` T by move=> x hx; exact hx.1.
have hWU : W `<=` U by move=> x hx; exact hx.2.
pose S := fun z : X => V z /\ W (g z).
pose C := fun z : X => D z /\ W (tau z).
have hFW := @norm_diffeomorphism_source_restriction R X X NX NX hNX hNX
  U W V f g 1%N hD hWU hWOpen.
have hChartW := @norm_diffeomorphism_source_restriction R X X NX NX hNX hNX
  T W D sigma tau 1%N hChartD hWT hWOpen.
pose p := fun z : X => sigma (g z).
pose q := fun z : X => f (tau z).
have hComposite : is_norm_diffeomorphism hNX hNX S C p q 1%N.
  exact: (@norm_diffeomorphism_composition R X X X NX NX NX hNX hNX hNX
    S W C g f sigma tau 1%N (norm_diffeomorphism_symmetric hFW) hChartW).
have hbU := @hBU b hBb.
have hbT := @norm_domain_interior_member R X NX hNX T b
  (submanifold_straightening_neighbourhood hChart).
have hSb : S (f b).
  split; first exact: (@norm_diffeomorphism_maps R X X NX NX hNX hNX
    U V f g 1%N hD b hbU).
  rewrite (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
    U V f g 1%N hD b hbU).
  exact: (conj hbT hbU).
exists S,C,p,q,Z; constructor.
- exact: (@norm_class_continuous R X X NX NX hNX hNX S p 1%N
    (norm_diffeomorphism_forward_class hComposite) (f b) hSb).1.
- exact hComposite.
- apply/seteqP; split=> z.
  + move=> [x [hxB hxS] <-]; split.
    * have hxBack : B (g x).
        have [a ha <-] := hxB.
        by rewrite (@norm_diffeomorphism_left_inverse R X X NX NX hNX hNX
          U V f g 1%N hD a (@hBU a ha)).
      exact: (@submanifold_straightening_membership R n m 1 B T D b
        sigma tau Z hChart (g x) hxS.2.1).1 hxBack.
    * exact: (@norm_diffeomorphism_maps R X X NX NX hNX hNX
        S C p q 1%N hComposite x hxS).
  + move=> [hzZ hzC].
    have hTauB : B (tau z).
      apply: (@submanifold_straightening_membership R n m 1 B T D b
        sigma tau Z hChart (tau z) hzC.2.1).2.
      by rewrite (@norm_diffeomorphism_right_inverse R X X NX NX hNX hNX
        T D sigma tau 1%N hChartD z hzC.1).
    exists (q z); last exact: (@norm_diffeomorphism_right_inverse R X X NX NX
      hNX hNX S C p q 1%N hComposite z hzC).
    split; first by exists (tau z).
    exact: (@norm_diffeomorphism_inverse_maps R X X NX NX hNX hNX
      S C p q 1%N hComposite z hzC).
Qed.
