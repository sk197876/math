(** Kolasiński and Menne (2017), Lemma 7.5(2), p. 33
    (arXiv:1501.07037v2, Lemma 7.7(2)). A scalar Lipschitz
    function of a multiple point has approximate differential
    bounded by its Lipschitz constant times the affine slope. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities HilbertFormCompactness RealNormUP FiniteCoordinates NormFiniteLinearBound TangentConeUP
  ApproximateDifferentialUP ApproximateDifferentialRemainder EuclideanFullDensityTangent EuclideanZeroDensityUnion
  PartialFunctionUP MeasureSetDensity CenteredBallRelations EuclideanLebesgueDimensions HomSpaceTopology.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints AffineMetricSlope ApproximateAffineUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarCompositionApproximateDifferential.
Variables (R : realType) (n m Q : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N := (inner_norm (IP n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation A := (menne_multiple_point_space (X m) Q).
Local Notation G := (@menne_matching_distance R (X m) Q).
Local Notation abs := (fun x : R^o => `|x|).
Variables (S : set (X n)) (f : X n -> A) (a : E n) (sigma : A -> R^o) (L : R).
Variables (b : 'I_Q -> E m) (F : 'I_Q -> Hom (E n) (E m)) (D : Hom (E n) R^o).
Local Notation model := (menne_affine_multiple_point b F).
Local Notation slope := (fine (menne_affine_metric_slope b F (0:E n))).
Local Notation g := (fun x : E n => sigma (f x)).

Theorem kolasinski_menne_7_5_2_scalar_approximate_differential :
  (0 < n)%N -> (0 < Q)%N -> 0 <= L -> (forall S T, `|sigma S-sigma T| <= L*G S T) ->
  menne_approximate_affine_model S f a model -> f a = model 0 ->
  has_approximate_differential abs S g a D ->
  forall v, `|D v| <= (L*slope)*N v.
Proof.
move=> dim Q0 L0 lip affine base diff v.
have /andP [nonnegative upper] := menne_affine_metric_slope_hilbert_upper b F (0:E n).
have finite : menne_affine_metric_slope b F (0:E n) \is a fin_num.
  rewrite (ge0_fin_numE nonnegative); exact: le_lt_trans upper (ltry _).
have slope0 : 0 <= slope := fine_ge0 nonnegative.
have model_lip : forall x y, G (model x) (model y) <= slope*N (x-y).
  apply: (menne_affine_metric_slope_bound b F (0:E n) slope0).1.
  by rewrite fineK.
have [K [K0 bound]] := @norm_finite_linear_bounded R (E n) R^o N abs (inner_norm_real_norm (IP n))
  (scalar_absolute_value_norm R) n (@coordinate_basis R n) (@coordinate_basisP R n) D.
pose C := K+L*slope+(1+L)*(N v+1)+1.
have C0 : 0 < C.
  have size := inner_norm_nonnegative (IP n) v.
  rewrite /C; nra.
apply/ler_addgt0Pr=> delta delta0.
pose e := Num.min 1 (delta/C).
have e0 : 0 < e by rewrite /e lt_min ltr01 divr_gt0.
have e1 : e <= 1 by rewrite /e ge_min lexx.
have eC : e*C <= delta.
  by rewrite -ler_pdivlMr // /e ge_min lexx orbT.
pose good_f := [set x : X n | S x /\ x != a /\ G (f x) (model (x-a)) < e*N (x-a)].
pose good_g := approximate_remainder_good_points abs S g a D e.
have density_f := menne_affine_model_good_density affine e0.
have density_g := @approximate_remainder_exceptional_density R n R^o abs (scalar_absolute_value_norm R)
  S g a D e diff e0.
have full := euclidean_zero_density_union density_f density_g.
have tangent : norm_tangent_cone N (good_f `&` good_g) a v.
  have density : partial_function_graph (measure_set_density Leb
      (@centered_closed_ball_relation R [the metricType R of X n]) (~` (good_f `&` good_g))) a 0%E.
    by rewrite setCI; exact full.
  by rewrite (euclidean_full_density_tangent density).
have [x [c [[[_ [_ close_f]] [_ [_ close_g]]] [c0 [_ close_v]]]]] := tangent e e0.
pose w := x-a.
have w0 := inner_norm_nonnegative (IP n) w.
have affine_gap := model_lip w 0.
rewrite subr0 in affine_gap.
have near_f := menne_matching_distance_triangle (f x) (model w) (f a).
rewrite base in near_f.
have small_f : G (f x) (model w) <= e*N w := ltW close_f.
have gap_f : G (f x) (f a) <= (slope+e)*N w.
  rewrite {1}base mulrDl addrC.
  exact (le_trans near_f (lerD small_f affine_gap)).
have gap_g := le_trans (lip (f x) (f a)) (ler_wpM2l L0 gap_f).
have dw_size : `|D w| <= (L*slope+(1+L)*e)*N w.
  have equal : D w = (g x-g a) - (g x-g a-D w) by rewrite opprB addrCA subrr addr0.
  rewrite {1}equal.
  have tri := ler_normD (g x-g a) (- (g x-g a-D w)).
  rewrite normrN in tri.
  apply: le_trans tri (le_trans (lerD gap_g (ltW close_g)) _).
  change (L*((slope+e)*N w)+e*N w <= (L*slope+(1+L)*e)*N w).
  have algebra : L*((slope+e)*N w)+e*N w = (L*slope+(1+L)*e)*N w by ring.
  by rewrite algebra.
have close_v' : N (v-c*:w) < e by rewrite -inner_normN opprB.
have size_cw : N (c*:w) <= N v+e.
  have -> : c*:w = v+(c*:w-v) by rewrite addrC subrK.
  exact: le_trans (inner_norm_triangle (IP n) _ _) (lerD (lexx _) (ltW close_v)).
have coeff0 : 0 <= L*slope+(1+L)*e :=
  addr_ge0 (mulr_ge0 L0 slope0) (mulr_ge0 (addr_ge0 ler01 L0) (ltW e0)).
have scaled : `|D (c*:w)| <= (L*slope+(1+L)*e)*N (c*:w).
  rewrite (linZ (hom_linear D)).
  change (`|c*D w| <= (L*slope+(1+L)*e)*N (c*:w)).
  rewrite normrM (inner_normZ (IP n)) !(ger0_norm (ltW c0)).
  have reorder : (L*slope+(1+L)*e)*(c*N w) = c*((L*slope+(1+L)*e)*N w) by ring.
  rewrite reorder (ler_pM2l c0).
  exact dw_size.
have split_v : D v = D (v-c*:w)+D (c*:w) by rewrite -(linD (hom_linear D)) subrK.
have composed : `|D v| <= K*e+(L*slope+(1+L)*e)*(N v+e).
  rewrite split_v.
  apply: le_trans (ler_normD _ _) (lerD _ _).
  - exact: le_trans (bound _) (ler_wpM2l K0 (ltW close_v')).
  exact: le_trans scaled (ler_wpM2l coeff0 size_cw).
apply: le_trans composed _.
have control := ler_wpM2l (mulr_ge0 (addr_ge0 ler01 L0) (ltW e0)) (lerD (lexx (N v)) e1).
have expand : K*e+(L*slope+(1+L)*e)*(N v+e) =
    (L*slope)*N v+(K*e+L*slope*e+(1+L)*e*(N v+e)) by ring.
rewrite expand lerD2l.
apply: le_trans (lerD (lexx _) control) _.
have error_sum : K*e+L*slope*e+(1+L)*e*(N v+1) = e*C-e by rewrite /C; ring.
rewrite error_sum.
apply: le_trans _ eC.
by rewrite lerBlDr lerDl; exact: ltW e0.
Qed.

End ScalarCompositionApproximateDifferential.
