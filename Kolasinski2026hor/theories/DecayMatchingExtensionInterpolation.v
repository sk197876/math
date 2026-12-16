(** Kolasiński, Lemma 9.22, equation (ip:k).
    Apply Menne 6.3 to the matching extension and use its
    coincidence-set identity in the term of exponent one. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  Hom InnerMetric InnerNorm CoveringFamilyUP HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates
  MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic FiniteBorelProductRestriction
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm PositiveFiniteLpStrictOrder
  LinfinitySequenceEnvelope FunctionLatticeSeminormUP RealPower.
From GT2001 Require Import MollificationLpRestriction.
From Menne2012 Require Import InterpolationFiniteMeasureHolder.
From MK2 Require Import DecayInterpolationMenne DecayMatchingWeakGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingExtensionInterpolation.
Variables (R : realType) (m Q : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation mR := (m%:R:R).
Variables (a : X) (s lambda : R) (A : set X) (K d : X -> R) (DK : X -> Hom (R_n R m) R^o).
Local Notation U := (@metric_open_ball R X a s).
Local Notation mu := (measure_restrict Leb U).
Local Notation avg := (measure_restrict Leb A).
Local Notation root := (Num.sqrt (Q%:R : R)).
Local Notation L mu k := (total_scalar_lp mu (k:R)%:E).
Local Notation norm mu k := (finite_total_scalar_lp_norm mu (k:R)%:E).
Local Notation length w := (fun x : X => NX ([ffun j : 'I_m => w j x] : X)).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.

Theorem mk2_9_22_matching_extension_interpolation (mass B : R) :
  (2 <= m)%N -> 0 < s -> 0 < lambda -> lambda <= omega/2 ->
  measure_measurable Leb U -> measure_measurable Leb A -> A `<=` U ->
  (Leb (U `\` A) <= (lambda*s^+m)%:E)%E -> 0 < mass -> mu setT=mass%:E ->
  0 <= B -> (forall x, `|K x| <= B) -> (forall x y, `|K x-K y| <= 2*NX (x-y)) ->
  (forall x, 0 <= d x) -> (forall x, A x -> K x=root*d x) -> L mu 1 d ->
  measure_almost_everywhere mu [set x : X | has_norm_differential NX (fun v : R^o => `|v|) setT K x (DK x)] ->
  exists w : 'I_m -> X -> R, L mu 2 K /\ L mu 2 (length w) /\
    measure_almost_everywhere mu [set x : X |
       [ffun j : 'I_m => w j x] = [ffun j : 'I_m => DK x (@coordinate_basis R m j)] /\ length w x <= 2] /\
    real_power s (-((mR+2)/2))*norm mu 2 K <=
      (@mk2_9_22_interpolation_constant R m)*(real_power lambda mR^-1*(real_power s (-(mR/2))*norm mu 2 (length w)) +
        real_power lambda (-(1/2))*(root*(real_power s (-mR-1)*norm mu 1 d))).
Proof.
move=> dim s0 lambda0 lambda_cap measured_U measured_A AU omitted mass0 volume B0 bounded lip d0 identity Ld actual.
have dim0 : (0 < m)%N := ltn_trans (ltnSn 0) dim.
have two0 : 0 <= (2:R) by rewrite ler0n.
have one_two : (1:R) < 2 by rewrite ltr1n.
have measure_mu := measure_restrict_is_measure LM U.
have measure_avg := measure_restrict_is_measure LM A.
have [w [Lk [coordinates [Lg gradient]]]] := @mk2_9_22_matching_extension_weak_gradient R m U K DK hU
  mass B 2 dim0 (ltW mass0) volume B0 two0 measured_U (fun x _ => bounded x) lip actual.
have Lk1 := (@menne_6_3_finite_measure_holder R X mu mass 1 2 K measure_mu mass0 volume (lexx _) one_two Lk).1.
have [_ interpolate] := @mk2_9_22_menne_scalar_interpolation R m a s lambda B A K (length w) w hU
  dim s0 lambda0 lambda_cap measured_A AU omitted Lk1 Lg B0 bounded
  (fun x => inner_norm_nonnegative IP _) (fun x _ => lexx (length w x)) (fun j => (coordinates j).2).
have restrict_A v : L mu 1 v -> L avg 1 v /\ norm avg 1 v <= norm mu 1 v.
  move=> Lv.
  have local := @gt_7_2_restriction_lp_bound R X mu measure_mu 1 (lexx _) A
    (measure_restrict_measurable _ measured_A) v Lv.
  by rewrite (measure_restrict_nested_subset Leb AU) in local.
have [Ld_A d_order] := restrict_A d Ld.
have [Lk_A _] := restrict_A K Lk1.
pose abs_K x := `|K x|.
pose qd x := root*d x.
have Labs := @total_scalar_lp_absolute R X avg measure_avg (1:R)%:E K Lk_A.
have Lqd := @total_scalar_lp_scale R X avg measure_avg (1:R)%:E root d Ld_A.
have norm_abs := @finite_total_scalar_lp_norm_order R X avg measure_avg (1:R)%:E K abs_K Lk_A Labs
  (fun x => ltac:(by rewrite /abs_K normr_id)).
have ae : measure_almost_everywhere avg [set x | abs_K x <= qd x].
  apply: (@measure_almost_everywhere_mono R X avg measure_avg A _ _
    (@measure_restrict_outside_null R X Leb LM A (~` A) (fun _ hx => hx))).
  move=> x Ax; change (`|K x| <= root*d x).
  by rewrite (identity x Ax) (ger0_norm (mulr_ge0 (sqrtr_ge0 _) (d0 x))).
have order := @positive_finite_lp_norm_almost_order R X avg measure_avg 1 abs_K qd Labs Lqd
  (fun x => normr_ge0 (K x)) (fun x => mulr_ge0 (sqrtr_ge0 _) (d0 x)) ae.
have homogeneity := function_seminorm_scale (finite_total_scalar_lp_norm_laws measure_avg (1:R)%:E) root Ld_A.
rewrite (ger0_norm (sqrtr_ge0 _)) in homogeneity.
have lower : norm avg 1 K <= root*norm mu 1 d.
  apply: le_trans norm_abs (le_trans order _).
  fold qd; rewrite homogeneity.
  exact: (@ler_wpM2l R root (sqrtr_ge0 _) _ _ d_order).
exists w; split=> //; split=> //; split=> //.
apply: le_trans interpolate _.
apply: ler_wpM2l; first exact: mk2_9_22_interpolation_constant_nonnegative.
apply: lerD (lexx _) _.
apply: (@ler_wpM2l R (real_power lambda (-(1/2))) (real_power_nonnegative _ _)).
rewrite [root*(_*norm mu 1 d)]mulrCA.
exact: (@ler_wpM2l R (real_power s (-mR-1)) (real_power_nonnegative _ _) _ _ lower).
Qed.

End DecayMatchingExtensionInterpolation.
