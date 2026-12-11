(** Federer (1969), 5.2.3, p. 536: a compact smooth test
    whose selected two-by-two gradient minor equals one on
    a ball. Multiplication by a unit cutoff preserves the
    rank-two derivative on that ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct CoordinateProjection EuclideanRankOneInner EuclideanHomOperator
  InnerMetric InnerNorm HilbertFormCompactness EuclideanDistributionMeasureContext
  NormRegularity NormRegularityOperations NormRegularityBilinear
  NormDifferentialUP NormDifferentialLocal NormDifferentialLocalAgreement NormDifferentialLinear NormOpenDomainLaws
  HomSpaceTopology CurrentMapDifferential CompactSupportFunctionUP
  EllipticSystemForms EllipticRadiusCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MinorReferenceTest.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m.+2).
Local Notation Y := (R_n R k.+2).
Local Notation hX := (@euclidean_inner_productP R m.+2).
Local Notation hY := (@euclidean_inner_productP R k.+2).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation ex := (@coordinate_basis R m.+2).
Local Notation ey := (@coordinate_basis R k.+2).
Variables (i0 i1 : 'I_m.+2) (j0 j1 : 'I_k.+2).
Hypothesis hi : i0 != i1.
Local Notation B := [set x : X | NX (x-0) < 1].
Local Notation D := (@current_map_differential R m.+2 k.+2 setT).

(** Source for [elliptic_minor_reference_test_exists]:
    the chosen alpha in the variable-coefficient example
    of Federer 5.2.3, p. 536, has the prescribed two
    coordinate derivatives on an open ball. *)
Theorem elliptic_minor_reference_test_exists :
  exists f : X -> Y,
    is_elliptic_system_test setT f /\
    forall x, B x -> D f x (ex i0) = ey j0 /\ D f x (ex i1) = ey j1.
Proof.
have hHalf : (0 < 1/2 :> R) by lra.
have hRadius : (1/2 < 2-1 :> R) by lra.
have [phi [L [hp [_ [hOne [hK [hU _]]]]]]] :=
  @elliptic_radius_cutoff_exists R m.+2 0 1 2 (1/2) ltr01 hHalf hRadius.
pose K := @real_function_support R NT phi.
pose G := euclidean_rank_one_hom (ex i0) (ey j0) + euclidean_rank_one_hom (ex i1) (ey j1).
pose f x := phi x *: G x.
have hFull (x : X) (_ : setT x) := @norm_full_domain_interior R X NX x.
have hG : norm_bounded_linear NX NY G.
  exists (@euclidean_operator_norm R m.+2 k.+2 G); split.
  - exact: hom_operator_norm_nonnegative.
  - exact: hom_operator_norm_bound.
have hF : norm_class_all_orders GX GY setT f.
  move=> n; exact: norm_class_scalar_product (hp n)
    (@norm_class_linear R X Y NX NY GX GY setT G n hFull hG).
have hKC := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m.+2)) hK.
change (@compact T ((fun x : X=>x) @` K)) in hKC.
rewrite image_id in hKC.
exists f; split.
- split; first exact: hF.
  exists K; split; first exact: hKC.
  split; first by [].
  move=> x hx.
  by rewrite /f (@real_function_zero_off_support R NT phi x hx) scale0r.
move=> x hx.
have [δ [hδ hBall]] := @norm_open_ball_domain_interior R X NX GX 0 1 x hx.
have hDeriv : D f x = G.
  apply: current_map_differential_unique.
  apply: (@norm_differential_local_agreement R X Y NX NY GX setT setT G f x G δ) => //.
  - move=> z hz _.
    by rewrite /f (hOne _ (ltW (hBall z hz))) scale1r.
  - exact: (@norm_differential_linear R X Y NX NY GX GY setT x G (hFull x Logic.I) hG).
have hBasis i j : euclidean_inner_product (ex i) (ex j) = if i == j then 1 else 0.
  by rewrite euclidean_inner_basis /coordinate_basis ffunE eq_sym.
rewrite hDeriv /G !hom_addE.
split.
- change (euclidean_inner_product (ex i0) (ex i0) *: ey j0 +
    euclidean_inner_product (ex i0) (ex i1) *: ey j1 = ey j0).
  by rewrite !hBasis eqxx (negbTE hi) scale1r scale0r addr0.
- change (euclidean_inner_product (ex i1) (ex i0) *: ey j0 +
    euclidean_inner_product (ex i1) (ex i1) *: ey j1 = ey j1).
  by rewrite !hBasis eqxx eq_sym (negbTE hi) scale0r scale1r add0r.
Qed.
End MinorReferenceTest.
