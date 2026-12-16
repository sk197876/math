(** MK2, Lemma 4.4, the differentiated normality equation.
    Differentiate tau(p(x)) alpha(x) = 0 by the chain rule
    and the bounded bilinear evaluation map. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator FiniteCoordinates HomSpaceTopology
  NormDifferentialUP NormDifferentialChain NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialLinear NormDifferentialArithmetic NormClassZeroComposition NormClassOneUP
  NormOpenDomainLaws NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNearestCalculus.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation ev := (fun (T:H) (v:X)=>T v).

Lemma mk2_height_differential_normality (A B : set X) (p alpha : X -> X) (F : X -> H)
    (x : X) (Dp Da : H) (DF : Hom X H) :
  (forall y, A y -> B (p y)) ->
  (forall y, A y -> F (p y) (alpha y) = 0) ->
  has_norm_differential N N A p x Dp ->
  has_norm_differential N N A alpha x Da ->
  has_norm_differential N ON B F (p x) DF ->
  forall u, F (p x) (Da u) + DF (Dp u) (alpha x) = 0.
Proof.
move=> hB hZero hDp hDa hDF u.
have hChain := @norm_differential_chain R X X H N N ON GN GN GO A B p F x Dp DF hDp hDF.
have hSub y (hy : A y) : A y /\ B (p y) := conj hy (hB y hy).
have hComp := @norm_differential_restrict R X H N ON _ A _ x _
  hSub (norm_differential_interior hDp) hChain.
have hEv : bilinear ev.
  split.
  - move=> v c f g; by rewrite hom_addE hom_scaleE.
  - move=> f; exact: hom_linear.
have hBound (T : H) (v : X) : N (T v) <= 1*(ON T*N v).
  rewrite mul1r.
  exact: (@hom_operator_norm_bound R X X (@euclidean_inner_product R n) (@euclidean_inner_product R n)
    hP hP n (@coordinate_basis R n) (@coordinate_basisP R n) T v).
have hProd := @norm_differential_bilinear_product R X H X X N ON N N GN GO GN GN
  ev hEv 1 A (fun y=>F (p y)) alpha x (hom_comp DF Dp) Da ler01 hBound hComp hDa.
have hEq := @norm_differential_domain_agreement R X X N N GN A
  (fun y=>F (p y) (alpha y)) (fun _=>0) x _ hZero hProd.
have hConst := @norm_differential_constant R X X N N GN GN A x 0 (norm_differential_interior hDp).
have h := @norm_differential_unique R X X N N GN GN A (fun _=>0) x _ _ hEq hConst.
have he := congr1 (fun L : H=>L u) h.
change (DF (Dp u) (alpha x) + F (p x) (Da u) = 0) in he.
by rewrite addrC.
Qed.
End HeightNearestCalculus.
