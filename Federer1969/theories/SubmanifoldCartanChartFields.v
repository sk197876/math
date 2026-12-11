(** Federer (1969), 5.4.12, p. 634. Transport the two coordinate
    subspaces by the inverse chart differential and the forward chart
    differential’s adjoint. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom ModuleQuotient GrassmannSubspaces GrassmannAbbreviations EuclideanInnerProduct
  EuclideanAdjoint InnerNorm HilbertFormCompactness NormalConeUP TangentConeUP
  NormDifferentialUP NormDiffeomorphismUP NormDifferentialInverseIdentities EuclideanSubmanifoldUP
  SubmanifoldStraighteningTangent SubmanifoldStraighteningNormal NormRegularity NormRegularityOperations
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne ContinuousMultilinearNorm
  NormRegularityDerivativeField NormFirstAdjointEvaluation NormFirstEvaluationBilinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CartanChartFields.
Variables (R : realType) (n m k : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation adj := (@euclidean_adjoint R n).
Local Notation Z1 := (@ContinuousMultilinear.space R 1%N X X N N hN hN).
Local Notation ev := (@ContinuousMultilinear.evaluation R 1%N X X N N hN hN).
Local Notation NZ := (@ContinuousMultilinear.norm R 1%N X X N N hN hN).
Local Notation hZ := (@ContinuousMultilinear.laws R 1%N X X N N hN hN).
Local Notation hNZ := (continuous_multilinear_norm_is_norm hN hZ).
Local Notation op := (@continuous_multilinear_one_operator R X X Z1 N N ev NZ hZ).

(** Source for [submanifold_cartan_chart_fields]: 5.4.12, p. 634,
    construction of a local tangent and normal frame. This supporting
    lemma obtains the actual chart fields before orthonormalisation.
    The chart may have any positive finite class. *)
Theorem submanifold_cartan_chart_fields (B U V : set X) (a : X)
    (s t : X -> X) (Z : G X m) :
  @is_submanifold_straightening R n m k.+1 B a U V s t Z ->
  exists D E : X -> H,
    (forall x,U x -> has_norm_differential N N U s x (D x)) /\
    (forall y,V y -> has_norm_differential N N V t y (E y)) /\
    (forall v, norm_class hN hN U (fun x => E (s x) v) k /\
      norm_class hN hN U (fun x => adj (D x) v) k) /\
    (forall x,U x -> cancel (D x) (E (s x)) /\ cancel (E (s x)) (D x)) /\
    (forall x,U x -> forall u v, P (E (s x) u) (adj (D x) v) = P u v) /\
    forall x,U x -> B x -> forall v,
      (norm_tangent_cone N B x v <-> exists z : X, grassmann_val Z z /\ E (s x) z=v) /\
      (inner_normal_cone N P B x v <-> exists z : X,
        (forall w, grassmann_val Z w -> P z w=0) /\ adj (D x) z=v).
Proof.
move=> hChart.
have hDf := submanifold_straightening_diffeomorphism hChart.
have hs := norm_diffeomorphism_forward_class hDf.
have ht := norm_diffeomorphism_inverse_class hDf.
have [G [hG hDs]] := @norm_class_derivative_field R X X N N hN hN U s k hs.
have [F [hF hDt]] := @norm_class_derivative_field R X X N N hN hN V t k ht.
pose D x := op (G x).
pose E x := op (F x).
have hsV x (hx : U x) : V (s x) := @norm_diffeomorphism_maps R X X N N hN hN U V s t k.+1 hDf x hx.
have htU y (hy : V y) : U (t y) := @norm_diffeomorphism_inverse_maps R X X N N hN hN U V s t k.+1 hDf y hy.
have hts x (hx : U x) : t (s x)=x := @norm_diffeomorphism_left_inverse R X X N N hN hN U V s t k.+1 hDf x hx.
have hst y (hy : V y) : s (t y)=y := @norm_diffeomorphism_right_inverse R X X N N hN hN U V s t k.+1 hDf y hy.
have hInv x (hx : U x) : cancel (D x) (E (s x)) /\ cancel (E (s x)) (D x).
  have hL := @norm_differentials_left_inverse R X X N N hN hN U V s t x (D x) (E (s x))
    hsV hts (hDs x hx) (hDt (s x) (hsV x hx)).
  have hd : has_norm_differential N N U s (t (s x)) (D x) by rewrite (hts x hx); exact (hDs x hx).
  have hR := @norm_differentials_left_inverse R X X N N hN hN V U t s (s x) (E (s x)) (D x)
    htU hst (hDt (s x) (hsV x hx)) hd.
  split=> v.
  - exact (congr1 (fun L : H => L v) hL).
  exact (congr1 (fun L : H => L v) hR).
exists D,E; split; first exact hDs.
split; first exact hDt.
split.
- move=> v.
  have hsK := norm_class_lower (leqnSn k) hs.
  have hOpen x (hx : U x) := (@norm_class_continuous R X X N N hN hN U s k hsK x hx).1.
  have hConst := @norm_class_constant R X X N N hN hN U v k hOpen.
  have hComp := @norm_class_compose_on R X X Z1 N N NZ hN hN hNZ U V s F k hsV hsK hF.
  split.
  + exact (@norm_class_first_evaluation R X X Z1 N N ev NZ hZ X N hN hN hN
      U (fun x => F (s x)) (fun _=>v) k hComp hConst).
  exact (@norm_class_first_adjoint_evaluation R n Z1 ev NZ hZ X N hN U G (fun _=>v) k hG hConst).
split; first exact hInv.
split.
- move=> x hx u v.
  by rewrite euclidean_adjoint_pairing (hInv x hx).2.
move=> x hx hBx v.
have [hL hR] := hInv x hx.
have h1 : (1 <= k.+1)%N by [].
have hTan := @submanifold_straightening_tangent R n m k.+1 B U V a s t Z D
  h1 hChart hDs x hx hBx v.
have hNor := @submanifold_straightening_normal R n m k.+1 B U V a s t Z D E
  h1 hChart hDs hDt x hx hBx v.
split.
- split.
  + move=> hv; exists (D x v); split; first exact (hTan.1 hv).
    exact (hL v).
  move=> [z [hz hv]]; apply: hTan.2.
  by rewrite -hv hR.
have hAdL := @euclidean_adjoint_inverse R n (D x) (E (s x)) hL.
have hAdR := @euclidean_adjoint_inverse R n (E (s x)) (D x) hR.
split.
- move=> hv; exists (adj (E (s x)) v); split; first exact (hNor.1 hv).
  exact (hAdL v).
move=> [z [hz hv]]; apply: hNor.2.
by rewrite -hv hAdR.
Qed.
End CartanChartFields.
