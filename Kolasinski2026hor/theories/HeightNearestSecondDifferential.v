(** MK2, Remark 4.2. Differentiate the nearest-point
    differential on the submanifold. The correction
    contains the normal displacement, which vanishes
    at the point where the second differential is taken. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator FiniteCoordinates HomSpaceTopology
  NormDifferentialUP NormClassOneUP NormClassOneLaws NormClassZeroComposition NormClassHigherRestriction
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  ContinuousOperatorUP NormOperatorNormUP NormClassZeroPostcompose NormClassZeroBilinear
  NormBilinearDifferentialAlgebra EuclideanSubmanifoldUP TangentConeUP.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardFiniteTangentProjector.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightCurvatureSecondForm HeightNearestClass HeightNearestIdentity HeightNearestSecondOperator HeightZeroFactorDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNearestSecondDifferential.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation J := (Hom X H).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation ON2 := (@mk2_height_second_operator_norm R n).
Local Notation GO2 := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation swap := (@mk2_height_swap_linear R n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Unp := (@federer1959_unp R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation alpha := (@mk2_height_normal_displacement R n).
Local Notation Id := (hom_of_linear (linear_id X)).

Lemma mk2_height_nearest_second_differential_at_member (M A B : set X) (F : X -> H)
    (DP : X -> H) (DF : X -> J) (a : X) :
  @is_euclidean_submanifold R n m 2 M -> M a -> A a ->
  (forall y, A y -> Unp M y) ->
  (forall y, A y -> B (npp M y)) ->
  (forall y, M y -> B y -> F y = tau M y) ->
  is_norm_class_one_field N N A (npp M) DP ->
  is_norm_class_one_field N ON B F DF ->
  DP a = tau M a /\ exists Hess : J,
    has_norm_differential N ON A DP a Hess /\
    forall u v, Hess u v =
      DF a (tau M a u) v + DF a (tau M a v) ((Id-tau M a) u).
Proof.
move=> hM ha haA hUnp hMap hF hDP hDF.
pose p := npp M.
have hpa : p a = a := mk2_height_nearest_at_member ha.
have hAlpha : alpha M a = 0 by rewrite /mk2_height_normal_displacement -/p hpa subrr.
have haB : B a by rewrite -hpa; exact: hMap.
have hpD x (hx : A x) := norm_class_one_differential hDP hx.
have hfD x (hx : A x) := norm_class_one_differential hDF (hMap x hx).
have hIdentity x (hx : A x) u :=
  @mk2_height_nearest_differential_identity R n m M A B F x (DP x) (DF (p x))
    hM hUnp hMap hF (hpD x hx) (hfD x hx) u.
have hDPa : DP a = tau M a.
  apply: hom_ext=> u.
  have he := hIdentity a haA u.
  change (DP a u = F (p a) u + DF (p a) (DP a u) (alpha M a)) in he.
  by rewrite hAlpha (lin0 (hom_linear (DF (p a) (DP a u)))) addr0 hpa (hF a ha haB) in he.
split; first exact hDPa.
have hOp x y (_ : B x) (_ : B y) := @mk2_height_second_operator_normP R n (DF x-DF y).
have hCF : norm_class_zero N ON2 B DF.
  move=> x hx; split; first exact (norm_class_one_zero hDF hx).1.
  exact ((@norm_field_continuous_operator R X H N ON GN B DF
    (fun x y=>ON2 (DF x-DF y)) hOp).1 (norm_class_one_continuity hDF) x hx).
have hOD x y (_ : A x) (_ : A y) :
    is_norm_operator_norm N N (DP x-DP y) (ON (DP x-DP y)).
  exact: (continuous_operator_norm_laws (@euclidean_hom_operator_space R n n)).
have hCP : norm_class_zero N ON A DP.
  move=> x hx; split; first exact (norm_class_one_zero hDP hx).1.
  exact ((@norm_field_continuous_operator R X X N N GN A DP
    (fun x y=>ON (DP x-DP y)) hOD).1 (norm_class_one_continuity hDP) x hx).
have hPre := @norm_class_zero_composition R X X J N N ON2 A B p DF (norm_class_one_zero hDP) hCF.
have hSub x (hx : A x) : A x /\ B (p x) := conj hx (hMap x hx).
have hOpen x (hx : A x) := (norm_class_one_zero hDP hx).1.
have hAlong := @norm_class_zero_open_restriction R X J N ON2 _ A _ hSub hOpen hPre.
pose G x := hom_comp (DF (p x)) (DP x).
have hG : norm_class_zero N ON2 A G :=
  @norm_class_zero_bilinear R X J H J N ON2 ON ON2 GO2 GO GO2 (@hom_comp R X X H)
    (@mk2_height_compose_operator_bound R n) A (fun x=>DF (p x)) DP hAlong hCP.
have hSwap := @norm_class_zero_postcompose R X J J N ON2 ON2 GO2 A G swap hG
  (@mk2_height_swap_linear_bound R n).
pose ev := fun (J0 : J) (v : X)=>J0 v.
have hEv : @TensorUP.bilinear R J X H ev.
  split.
  - exact: hom_eval_linear.
  - exact: hom_linear.
have hEvB (T : J) v : ON (ev T v) <= 1*(ON2 T*N v).
  rewrite mul1r.
  exact: norm_operator_bound (@mk2_height_second_operator_normP R n T) v.
have hAlD := @mk2_height_displacement_differential R n M A a (DP a) (hpD a haA).
have hCorrection := @mk2_differential_bilinear_vanishing_right R X J X H N ON2 N ON GN GO2 GN GO
  ev hEv 1 A (fun x=>swap (G x)) (alpha M) a (Id-DP a) ler01 hEvB haA hSwap hAlD hAlpha.
have hDiff := @norm_differential_chain R X X H N N ON GN GN GO A B p F a (DP a) (DF (p a))
  (hpD a haA) (hfD a haA).
have hTD := @norm_differential_restrict R X H N ON _ A _ a _ hSub (hOpen a haA) hDiff.
have hAdd := @norm_differential_add R X H N ON GO A _ _ a _ _ hTD hCorrection.
have hEq y (hy : A y) : F (p y) + ev (swap (G y)) (alpha M y) = DP y.
  apply: hom_ext=> u.
  rewrite hom_addE /ev mk2_height_swap_linearE /G hom_compE.
  exact: esym (hIdentity y hy u).
have hHess := @norm_differential_domain_agreement R X H N ON GN A _ DP a _ hEq hAdd.
exists (hom_comp (DF (p a)) (DP a) +
  norm_bilinear_product_linear_term hEv (swap (G a)) (alpha M a) 0 (Id-DP a)).
split; first exact hHess.
move=> u v.
change ((DF (p a) (DP a u) +
  (ev ((0 : Hom X J) u) (alpha M a) + ev (swap (G a)) ((Id-DP a) u))) v =
  DF a (tau M a u) v + DF a (tau M a v) ((Id-tau M a) u)).
have hZ : ev ((0 : Hom X J) u) (alpha M a) = 0 by rewrite /ev !hom_zeroE.
rewrite hZ add0r hom_addE.
change (DF (p a) (DP a u) v + swap (G a) ((Id-DP a) u) v =
  DF a (tau M a u) v + DF a (tau M a v) ((Id-tau M a) u)).
by rewrite (@mk2_height_swap_linearE R n (G a) ((Id-DP a) u) v) /G hom_compE hpa hDPa.
Qed.
End HeightNearestSecondDifferential.
