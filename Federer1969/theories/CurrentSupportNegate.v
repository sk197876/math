(** Federer (1969), 4.1.7, pp.355–356,
    supporting the planar example in 4.1.31,
    p.390: negation preserves the actual
    support of an arbitrary current. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentPointEvaluation FunctionalSupportUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_support_negate]: local
    annihilation and its inverse give both
    inclusions, without a mass hypothesis.
    See Federer 4.1.7, pp. 355–356. *)
Theorem current_support_negate (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m) :
  @current_support R h2 n U hU m (-T)=@current_support R h2 n U hU m T.
Proof.
have hOne (S : @current_space R h2 n U hU m) :
    @current_support R h2 n U hU m (-S) `<=` @current_support R h2 n U hU m S.
  move=> x hx.
  move: hx=> [hx hNo]; split; first exact: hx.
  move=> [W [[hW hZero] hWx]]; apply: hNo.
  exists W; split; last exact: hWx.
  split; first exact: hW.
  move=> phi hPhi.
  by rewrite current_value_negate (hZero phi hPhi) oppr0.
apply: funext=> x; apply: propext; split; first exact: hOne.
have hBack := hOne (-T).
move=> hx; apply: (@hBack x).
by rewrite opprK.
Qed.
