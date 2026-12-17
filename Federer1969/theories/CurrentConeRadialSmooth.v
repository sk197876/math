(** Federer (1969), 4.3.14, p. 453. On the compact support of a
    test away from zero, the radial map has a smooth representative
    equal to it on an open neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology NormRegularity
  NormRegularityOperations NormRegularityLocal NormRegularityBilinear
  InnerNorm InnerNormalizationSmooth HilbertFormCompactness SmoothCompactSet FiniteCoordinates
  SmoothCompactCutoffUP SmoothCompactCutoffSealed CompactSupportFunctionUP
  EuclideanRadialDifferential EuclideanOneCoordinate EuclideanOneNormDifferential
  ScalarEuclideanDifferentialTarget CurrentOpenIdentitySmooth LipschitzUP LipschitzBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialSmooth.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Whole := (@setT X).
Local Notation P := [set x : XT | x != (0 : X)].
Local Notation f := (@euclidean_radial_norm R n).
Local Notation Abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).

(** Federer (1969), 3.2.13, p. 250, used in the ordinary
    slice definition of 4.3.1, p. 437. *)
Lemma current_cone_radial_lipschitz : @is_locally_metric_lipschitz R XT YT Whole f.
Proof.
apply: metric_lipschitz_is_local.
by exists 1; split; [exact: ltr01|exact: euclidean_radial_unit_lipschitz].
Qed.

Lemma current_cone_punctured_open : @open XT P.
Proof.
have h0 : @closed XT [set (0 : X)].
  apply: accessible_closed_set1; apply: hausdorff_accessible; exact: metric_hausdorff.
have hP : P = ~` [set (0 : X)].
  apply: funext=> x; apply: propext; split.
  - by move=> hx /eqP h; move: hx; rewrite /P /= h.
  by move=> hx; apply/eqP.
by rewrite hP; exact: closed_openC.
Qed.

Lemma current_cone_punctured_interior x : P x -> norm_domain_interior NX P x.
Proof.
move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX P x).2.
by have hO := current_cone_punctured_open; move: hO; rewrite openE=> h; exact: h x hx.
Qed.

(** Federer (1969), 3.2.13, p. 250, and 3.1.11, pp. 221–222.
    The norm is smooth away from the origin. *)
Lemma current_cone_radial_punctured_smooth : norm_class_all_orders hNX hNY P f.
Proof.
pose E := @scalar_euclidean_target_hom R R^o (hom_of_linear (linear_id R^o)).
have hBound : norm_bounded_linear Abs NY E.
  exists 1; split; first exact: ler01.
  move=> t; rewrite mul1r /E euclidean_one_norm_coordinate.
  change (`|euclidean_one_embed t ord0| <= `|t|).
  by rewrite /euclidean_one_embed ffunE.
move=> j.
have hF := @current_open_identity_smooth R n P current_cone_punctured_interior j.
have hNorm := @inner_norm_nonzero_norm_class R X X NX hNX _ ip P _ j hF (fun _ hx => hx).
have hE := @norm_class_linear R R^o Y Abs NY hAbs hNY setT E j
  (fun t _ => norm_full_domain_interior Abs t) hBound.
exact: (@norm_class_compose_on R X R^o Y NX Abs NY hNX hAbs hNY P setT NX E j
  (fun _ _ => Logic.I) hNorm hE).
Qed.

(** Federer (1969), 4.1.1, pp. 344–345, supplies a compact scalar
    cutoff supported in the punctured domain and equal to one near
    the prescribed compact. The zero and nonzero open germs combine
    by the local class property of 3.1.11, pp. 221–222. *)
Lemma current_cone_radial_smooth_replacement (K : set XT) :
  compact K -> K `<=` P ->
  exists (G : X -> Y) (W : set XT), norm_class_all_orders hNX hNY Whole G /\
    open W /\ K `<=` W /\ W `<=` P /\ forall x, W x -> f x = G x.
Proof.
move=> hK hKP.
pose J := @Build_smooth_compact_set R X NX hNX P K hKP hK.
pose chi := @SmoothCompactCutoff.value R X NX hNX n (@coordinate_basis R n)
  (@coordinate_basisP R n) P J current_cone_punctured_interior.
have hChi := @SmoothCompactCutoff.laws R X NX hNX n (@coordinate_basis R n)
  (@coordinate_basisP R n) P J current_cone_punctured_interior.
pose G x := chi x *: f x.
have hG : norm_class_all_orders hNX hNY Whole G.
  move=> j; apply: norm_class_local_representatives=> x _.
  case: (pselect (P x))=> hx.
  - exists P,G; split=> //; split; first by [].
    split=> //.
    exact: (@norm_class_scalar_product R X Y NX NY hNX hNY P chi f j
      (@norm_class_open_restriction R X R^o NX Abs hNX hAbs Whole P chi j
        (fun _ _ => Logic.I) current_cone_punctured_interior (smooth_cutoff_class hChi j))
      (current_cone_radial_punctured_smooth j)).
  pose V := ~` (@real_function_support R XT chi).
  have hV : @open XT V := closed_openC (@real_function_support_closed R XT chi).
  exists V,(fun _ => 0); split.
  - have hSub : @real_function_support R XT chi `<=` P := smooth_cutoff_support_in_domain hChi.
    move=> hS; exact: hx (hSub x hS).
  split; first by [].
  split.
  - apply: norm_class_constant=> y hy.
    apply: (@norm_domain_interior_neighbourhood R X NX hNX V y).2.
    by move: hV; rewrite openE=> h; exact: h y hy.
  move=> y hy; by rewrite /G (@real_function_zero_off_support R XT chi y hy) scale0r.
have [V [hV [hJV hOne]]] := smooth_cutoff_neighbourhood_plateau hChi.
exists G,(V `&` P); split=> //; split; first exact: openI hV current_cone_punctured_open.
split; first by move=> x hx; split; [exact: hJV x hx | exact: hKP x hx].
split; first exact: (fun _ hx => hx.2).
by move=> x hx; rewrite /G /chi (hOne x hx.1) scale1r.
Qed.
End CurrentConeRadialSmooth.
