(** OpenAI (2026), Lemma 2.1(4) and Proposition 8.4.
    The mean value test on an arbitrary plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HomNormBound InnerNorm InnerCauchy
  InnerNormInequalities HomInnerCoordinates NormDifferentialUP NormClassOneUP.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestIdentity.
From OpenAI2026aer Require Import TiltBlock TiltSpectrum ShapeTrace
  NearestTube NormalTrace MeanHeightBound.

From Federer Require Import TensorUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanHeightPlane.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom E E).
Local Notation IP := (hom_inner hB hB basis).
Local Notation HS := (hom_norm hB hB basis).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation X := (inner_metric_space hB).
Variables (S U : set X) (k : R).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation z := (fun x : X => x-p x).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Local Notation surface := (aer_tube_manifold tube).

(** Source for [aer_mean_height_pair]: blueprint lt:new-tilt,
    item:lt:tilt:e, and in:finish, eq:in:highermoment.
    The mixed term contains the projection of a normal vector. *)
Lemma aer_mean_height_pair (A T : G) (v w : E) :
  P A v = 0 ->
  `|B v (P T w)| <= HS (P A-P T)*N v*N w.
Proof.
move=> zero.
have bound := @hom_norm_vector_bound R E E B B hB hB n _ basis (P A-P T) v.
rewrite (linB (hom_eval_linear _)) zero sub0r inner_normN in bound.
rewrite -(orthogonal_projector_symmetric (projection_grassmannP T)).
exact (le_trans (inner_cauchy hB _ _) (ler_wpM2r (inner_norm_nonnegative hB w) bound)).
Qed.

Variables (M H : R).
Local Notation L := (aer_mean_height_coefficient m%:R k M).

(** Source for [aer_mean_height_plane]: blueprint in:finish,
    eq:in:highermoment. Apply eq:ce:normaltrace to the gradient
    of half the squared distance to the centre. *)
Theorem aer_mean_height_plane (x : X) (v h : E) (D : Hom E E) (T : G) :
  (0 < m)%N -> 0 <= M -> 0 <= H -> U x ->
  has_norm_differential N N U p x D ->
  @allard_is_finite_mean_curvature R n m S (p x) h ->
  4*k*N (z x) <= 1 -> (N h)^+2 <= M*H -> 32*L*(N v)^+2 <= 1 ->
  0 <= (1+L*(N v)^+2)*IP (Id-D) (P T) +
    L*((N (z x))^+2+H) * m%:R + 4*L*B (z x) (P T v).
Proof.
move=> mp M0 H0 ux diff mean small high bound.
have sy := aer_tube_range tube ux.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S (p x) surface sy.
pose A := aer_tangent_plane surface sy.
have zero : P A (z x) = 0 :=
  mk2_height_normal_in_projector_kernel surface sy (aer_tube_normal tube ux).
have trace := aer_normal_trace tube ux T diff form mean.
have eqn : (HS (P A-P T))^+2 = 2*aer_tilt A T.
  by rewrite aer_tilt_distance mulrC divfK ?pnatr_eq0.
have one : 1 <= (m%:R:R) by rewrite ler1n.
exact (aer_mean_height_bound one M0 H0 (andP (aer_tilt_trace_square A T).1).1
  small high (inner_cauchy hB _ _) trace bound eqn (aer_mean_height_pair T v zero)).
Qed.

End MeanHeightPlane.
