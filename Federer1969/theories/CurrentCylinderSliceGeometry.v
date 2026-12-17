(** Federer (1969), 4.3.15, p. 455. The axial height
    has Lipschitz bound one and its translations preserve the
    locally rectifiable class used for the zero-height section. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanOneNormDifferential RealNormUP NormMetric NormDifferentialUP NormRegularity
  NormOpenDomainLaws InnerNorm InnerNormInequalities HilbertFormCompactness LipschitzUP LipschitzBasic
  CurrentSpaces CurrentTranslations CurrentPushforwardMapAgreement CurrentOpenIdentitySmooth
  CurrentInvertibleMapProperSupport CurrentProperSupport CurrentLipschitzPushforwardSmooth CurrentDilation
  CurrentTangentRescaling IntegralCurrentClassesUP CurrentCylinderMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderSliceGeometry.
Variable R : realType.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation M j := (real_norm_metric_space (hN j)).
Local Notation U j := (fun _ : X j => True).
Local Notation hU j := (fun (x : X j) (_ : True) =>
  @norm_full_domain_interior R (X j) (N j) x).
Variable n : nat.
Variable u : X n.
Local Notation f := (@current_cylinder_height R n u).
Local Notation F := (@current_cylinder_height_map R n u).

(** The height f in Federer 4.3.15, p. 455, has Lipschitz
    bound one by 1.7.1, p. 28. This supplies the hypothesis
    of the original slicing definition 4.3.1, p. 437. *)
Lemma current_cylinder_height_locally_lipschitz :
  N n u = 1 ->
  @is_locally_metric_lipschitz R (M n) (M 1) (U n) F.
Proof.
move=> hu.
apply: metric_lipschitz_is_local; exists 1; split; first exact: ltr01.
split; first exact: ler01.
move=> x y _ _; rewrite !real_norm_metric_distanceE mul1r -(linearB (hom_as_linear F)).
change (is_true (N 1 (@euclidean_one_embed R (f (x-y))) <= N n (x-y))).
rewrite euclidean_one_norm_coordinate /euclidean_one_embed ffunE.
have h := @inner_cauchy R (X n) (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) u (x-y).
rewrite hu mul1r in h; exact h.
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation C j := (@current_space R h2 n (U n) (hU n) j).
Local Notation LRect j := (@is_locally_rectifiable_current R h2 n (U n) (hU n) j).
Local Notation tau j t := (@current_translation_pushforward R h2 n j (t*:u)).

(** Translates preserve the locally rectifiable germs of
    Federer 4.1.24, pp. 380–381. Apply the corresponding
    local similarity law with dilation factor one. *)
Lemma current_cylinder_translation_locally_rectifiable j t (Q : C j) :
  LRect j Q -> LRect j (tau j t Q).
Proof.
move=> hQ.
have h := @current_tangent_rescale_locally_rectifiable R h2 n j (-(t*:u))
  1 ltr01 Q hQ.
rewrite /current_tangent_rescale opprK in h.
pose S := tau j t Q.
have hClass := @current_open_identity_smooth R n (U n) (hU n).
have hProper : @is_current_proper_on_support R h2 n n j (U n) (hU n) (U n)
    S (fun x => x) (fun x (hx : U n x) => hx).
  exact: (@current_invertible_map_proper_on_support R h2 n n j (U n) (U n)
    (hU n) S (fun x => x) (fun x => x) (fun x hx => hx) (fun x hx => hx)
    (fun x hx => erefl x) (fun x hx => erefl x) (norm_class_continuous (hClass 0%N))).
have hMap x (_ : U n x) : @current_dilation_map R n 1 x = x.
  by rewrite current_dilation_mapE scale1r.
have hEq := @current_pushforward_map_agreement R h2 n n j (U n) (U n)
  (hU n) (hU n) (@current_dilation_map R n 1) (fun x => x)
  (@current_dilation_image R n 1) (fun x hx => hx)
  (@current_dilation_smooth R n 1) hClass S
  (@current_dilation_proper R h2 n j 1 ltr01 S) hProper hMap.
rewrite (@current_support_proper_identity_pushforward R h2 n j (U n) (hU n)) in hEq.
change (@current_dilation R h2 n j 1 ltr01 S = S) in hEq.
change (LRect j (@current_dilation R h2 n j 1 ltr01 S)) in h.
by rewrite hEq in h.
Qed.
End CurrentCylinderSliceGeometry.
