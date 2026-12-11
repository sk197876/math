(** Federer (1969), 4.3.17(1), p. 457. The actual proper
    Lipschitz image preserves the ordinary agreement germ
    of the convex cell and its affine plane at an interior point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness LipschitzUP CurrentSpaces CurrentSupportGeometry
  CurrentSupportExtensionality CurrentSupportLinearUnion
  CurrentProperSupport CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic CurrentLipschitzImageLinear
  CurrentLipschitzImageSupport FlatCurrentsUP FlatCurrentUnion
  IntegralCurrentLocalClasses TopologicalGroupUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDiffeomorphicGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Flat := (@is_locally_flat_current R h2 n m Full hFull).
Variable f : X -> X.
Hypothesis hf : @is_locally_metric_lipschitz R XT XT Full f.
Local Notation image := (fun (_ : X) (_ : True) => (Logic.I : True)).
Local Notation Proper T := (@is_current_proper_on_support R h2 n n m
  Full hFull Full T f image).
Hypothesis hP : forall T, Proper T.
Arguments hP : clear implicits.
Local Notation Push T hT := (@CurrentLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f image hf T hT (hP T%R)).

(** Source for [current_tangent_diffeomorphic_germ]:
    The 4.3.17(1), p. 457, comparison of the cell and its affine extension
    passes through the actual support-proper image. *)
Lemma current_tangent_diffeomorphic_germ (T Q : C) (hT : Flat T) (hQ : Flat Q)
  b :
  injective f -> ~ spt (T-Q) b -> ~ spt (Push T hT - Push Q hQ) (f b).
Proof.
move=> hInj hOff.
pose c := (-1 : R).
pose D := c *: Q + T.
pose hDF := @locally_flat_current_linear_combination R h2 n m Full hFull
  c Q T hQ hT.
have eD : D = T-Q by rewrite /D /c scaleN1r addrC.
have e := @current_lipschitz_pushforward_linear R h2 n n m Full Full
  hFull hFull f image hf c Q T hQ hT (hP Q) (hP T) (hP D).
change (Push D hDF = c *: Push Q hQ + Push T hT) in e.
rewrite /c scaleN1r addrC in e.
rewrite -e=> hS.
have [x hX hx] := @current_lipschitz_image_support R h2 n n m Full Full
  hFull hFull f image hf D hDF (hP D) (Push D hDF)
  (@CurrentLipschitzPushforward.laws R h2 n n m Full Full hFull hFull f image
    hf D hDF (hP D)) (f b) hS.
apply: hOff.
by move: hX; rewrite (@hInj x b hx) eD.
Qed.

(** Source for [current_tangent_image_zero_flat]:
    The zero current used in the linear pushforward proof of the weighted-
    cell case on p. 457 is locally flat. *)
Lemma current_tangent_image_zero_flat : Flat (0 : C).
Proof.
apply: locally_integral_flat_current_is_locally_flat.
apply: locally_rectifiable_current_is_integral_flat.
exact: (subgroup_unit (@locally_rectifiable_current_subgroup R h2 n m
  Full hFull)).
Qed.

(** Source for [current_tangent_image_scale_flat]:
    The locally flat class used for weighted images in 4.3.17(1), p. 457, is
    closed under scalar multiplication. *)
Lemma current_tangent_image_scale_flat c (T : C) : Flat T -> Flat (c *: T).
Proof.
move=> hT.
have h := @locally_flat_current_linear_combination R h2 n m Full hFull
  c T 0 hT current_tangent_image_zero_flat.
by rewrite addr0 in h.
Qed.

(** Source for [current_tangent_image_scale]:
    The proper image commutes with scalar cell multiplicity in the
    polyhedral step of 4.3.17(1), p. 457. *)
Lemma current_tangent_image_scale c (T : C) (hT : Flat T) (hC : Flat (c *: T)) :
  Push (c *: T) hC = c *: Push T hT.
Proof.
pose h0 := current_tangent_image_zero_flat.
have e0 : Push 0 h0 = 0.
  apply: (@current_empty_support_iff_zero R h2 n m Full hFull _).1 => y hy.
  have [x hx _] := @current_lipschitz_pushforward_support R h2 n n m
    Full Full hFull hFull f image hf 0 h0 (hP 0) y hy.
  exact: ((@current_empty_support_iff_zero R h2 n m Full hFull 0).2 erefl x hx).
have h := @current_lipschitz_pushforward_linear R h2 n n m Full Full hFull
  hFull f image hf c T 0 hT h0 (hP T) (hP 0) (hP (c *: T + 0)).
pose hSum := @locally_flat_current_linear_combination R h2 n m Full hFull
  c T 0 hT h0.
have eS : c *: T + 0 = c *: T by rewrite addr0.
have hh := @current_lipschitz_pushforward_congruence R h2 n n m Full Full
  hFull hFull f image hf (c *: T + 0) (c *: T) hSum hC (hP _) (hP _) eS.
by rewrite hh e0 addr0 in h.
Qed.

(** Source for [current_tangent_scale_germ]:
    Scaling a cell and its affine extension preserves their agreement in
    4.3.17(1), p. 457. *)
Lemma current_tangent_scale_germ c (T Q : C) b :
  ~ spt (T-Q) b -> ~ spt ((c *: T) - (c *: Q)) b.
Proof.
move=> hOff.
rewrite -scalerBr -[(c *: (T-Q))]addr0=> hBad.
case: (@current_support_linear_union R h2 n m Full hFull c (T-Q) 0 b hBad).
- exact: hOff.
exact: ((@current_empty_support_iff_zero R h2 n m Full hFull 0).2 erefl b).
Qed.
End CurrentTangentDiffeomorphicGerm.
