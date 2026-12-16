(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The shape operator as a function of the tensor and the
    normal displacement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormOperatorNormUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialBilinearProduct
  NormDifferentialLocal NormDifferentialDirectional RelativeClassUP
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities EuclideanHomOperator
  FiniteCoordinates TangentConeUP NormalConeUP EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity.
From OpenAI2026aer Require Import NearestTube TangentTensor OperatorCalculus.
From Federer Require Import EuclideanAdjoint EuclideanAdjointBound EuclideanRelativeExtension
  ProductInnerDifferential NormDifferentialSubtraction.
From OpenAI2026aer Require Import NearestDifferential.
From Federer Require Import NormClassHigherOperatorInverseField ContinuousMultilinearUP
  ContinuousMultilinearSealed HomOperatorNorm HomNormBound HomSpaceTopology InnerCauchy.
From OpenAI2026aer Require Import LiftField ShapeInverse.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShapeField.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation OJ := (@mk2_height_second_operator_norm R n).
Local Notation GJ := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation swap := (@mk2_height_swap_linear R n).
Local Notation iota := (@coordinate_basis R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation X := (inner_metric_space hB).
Local Notation ad := (@euclidean_adjoint R n).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation hb := (inner_bilinear hB).

(** Source for [aer_shape_linear]: blueprint lt:new-lift,
    eq:lt:lift:scalar. *)
Lemma aer_shape_linear (T : J) (z : E) :
  linear (fun v => ad (T v) z).
Proof.
by move=> c v w; rewrite (hom_linear T c v w) (@euclidean_adjoint_linear R n).
Qed.

(** Source for [aer_shape_map]: blueprint lt:new-nearest,
    item:lt:np:differential. *)
Definition aer_shape_map (T : J) (z : E) : H :=
  @HomMap R E E (fun v => ad (T v) z) (asboolT (aer_shape_linear T z)).

(** Source for [aer_shape_map_bound]: blueprint lt:new-lift,
    eq:lt:lift:scalar. The bilinear map has bound one. *)
Lemma aer_shape_map_bound :
  norm_bounded_bilinear OJ N ON aer_shape_map.
Proof.
split.
- split.
  + move=> z c T W; apply: hom_ext=> v.
    rewrite (hom_eval_linear _ _ _ _).
    change (ad ((c*:T+W) v) z = c*:ad (T v) z + ad (W v) z).
    by rewrite (hom_eval_linear _ _ _ _) (@euclidean_adjoint_linear R n).
  move=> T c z w; apply: hom_ext=> v.
  rewrite (hom_eval_linear _ _ _ _).
  exact: linearP.
exists 1; split; first exact: ler01.
move=> T z; rewrite mul1r.
have op := @mk2_height_second_operator_normP R n T.
have t0 := norm_operator_nonnegative op.
have z0 := inner_norm_nonnegative hB z.
apply: (@hom_operator_norm_least R E E B B hB hB n _ basis (aer_shape_map T z)).
- exact: mulr_ge0.
move=> v.
have bound := aer_endomorphism_norm (T v).
apply: (le_trans (@euclidean_adjoint_same_bound R n (T v) (ON (T v))
  (norm_operator_nonnegative bound) (norm_operator_bound bound) z)).
by rewrite [leRHS]mulrAC; exact: (ler_wpM2r z0 (norm_operator_bound op v)).
Qed.
(** Source for [aer_shape_inverse_class]: Federer (1969), 3.1.11,
    p. 220, applied to the inverse in blueprint lt:new-nearest,
    item:lt:np:differential. *)
Lemma aer_shape_inverse_class (U : set X) (A : E -> H) :
  norm_class GN GO U A 1%N -> (forall x, U x -> 2*ON (A x) <= 1) ->
  exists L : E -> H, norm_class GN GO U (fun x => Id-A x) 1%N /\
    norm_class GN GO U L 1%N /\
    forall x, U x -> cancel (Id-A x) (L x) /\ cancel (L x) (Id-A x).
Proof.
move=> ca small.
have sel x : exists L : H, U x -> cancel (Id-A x) L /\ cancel L (Id-A x).
  case: (pselect (U x))=> ux; last by exists 0.
  have [L [inv rev]] := aer_shape_inverse (small x ux).
  by exists L.
have [L hL] := choice sel.
have inside x (ux : U x) := (norm_class_continuous ca ux).1.
have ci := @norm_class_constant R E H N ON GN GO U Id 1 inside.
have cj := norm_class_subtract ci ca.
exists L; split=> //; split=> //.
pose idH := hom_of_linear (linear_id H).
pose M j := @ContinuousMultilinear.space R j E H N ON GN GO.
pose ev j := @ContinuousMultilinear.evaluation R j E H N ON GN GO.
pose MN j := @ContinuousMultilinear.norm R j E H N ON GN GO.
have hM j := @ContinuousMultilinear.laws R j E H N ON GN GO.
have hInv x : U x ->
    (forall v, idH (L x) (idH (Id-A x) v) = v) /\
    (forall v, idH (Id-A x) (idH (L x) v) = v).
  move=> ux; have [l1 l2] := hL x ux.
  split=> v; rewrite /idH !hom_of_linearE; [exact: l1 v|exact: l2 v].
exact: (@norm_class_higher_operator_inverse_field R E E E H H N N N GN GN GN
  idH ON idH ON (@euclidean_hom_operator_space R n n)
  (@euclidean_hom_operator_space R n n) M M ev MN ev MN hM hM U
  (fun x => Id-A x) L 1 hInv cj).
Qed.
End ShapeField.
