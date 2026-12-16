(** Kolasiński, Lemma 9.22, equation (ip:v). Apply the scalar
    estimate on the whole base ball to the length of the vector
    difference, using the weak gradient of that length. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanHomInnerCharts Hom InnerMetric InnerNorm CoveringFamilyUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealPower.
From Menne2012 Require Import InterpolationFiniteMeasureHolder.
From MK2 Require Import DecayInterpolationMenne DecayNormWeakGradient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonDifferenceInterpolation.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation mR := (m%:R:R).
Variables (a : X m) (s lambda : R) (u : X m -> X l) (Du : X m -> Hom (R_n R m) (R_n R l)).
Local Notation U := (@metric_open_ball R (X m) a s).
Local Notation mu := (measure_restrict Leb U).
Local Notation f := (fun x : X m => N l (u x)).
Local Notation F := (fun x : X m => inner_norm (@euclidean_hom_inner_productP R m l) (Du x)).
Local Notation L k := (total_scalar_lp mu (k:R)%:E).
Local Notation norm k := (finite_total_scalar_lp_norm mu (k:R)%:E).
Hypothesis hU : forall x, U x -> norm_domain_interior (N m) U x.

Theorem mk2_9_22_comparison_difference_interpolation (mass B C : R) :
  (2 <= m)%N -> 0 < s -> 0 < lambda -> lambda <= omega/2 ->
  measure_measurable Leb U -> 0 < mass -> mu setT=mass%:E -> 0 <= B -> 0 <= C ->
  (forall x, N l (u x) <= B) -> (forall x y, U x -> U y -> N l (u x-u y) <= C*N m (x-y)) ->
  measure_almost_everywhere mu [set x : X m | has_norm_differential (N m) (N l) U u x (Du x)] ->
  L 2 F -> L 2 f /\ L 1 f /\ real_power s (-((mR+2)/2))*norm 2 f <=
    (@mk2_9_22_interpolation_constant R m)*(real_power lambda mR^-1*(real_power s (-(mR/2))*norm 2 F) +
      real_power lambda (-(1/2))*(real_power s (-mR-1)*norm 1 f)).
Proof.
move=> dim s0 lambda0 lambda_cap measured mass0 volume B0 C0 bounded lip diff energy.
have dim0 : (0 < m)%N := ltn_trans (ltnSn 0) dim.
have measure_mu := measure_restrict_is_measure LM U.
have [w [Lf2 [weak [Lg2 grad_compare]]]] := @mk2_9_22_norm_weak_gradient_ltwo R m l U u Du hU
  mass B C dim0 (ltW mass0) volume B0 C0 measured (fun x _ => bounded x) lip diff energy.
have two1 : (1:R) < 2 by rewrite ltr1n.
have Lf1 := (@menne_6_3_finite_measure_holder R (X m) mu mass 1 2 f measure_mu mass0 volume (lexx _) two1 Lf2).1.
pose g x := N m ([ffun j : 'I_m => w j x] : X m).
have omitted : (Leb (U `\` U) <= (lambda*s^+m)%:E)%E.
  rewrite setDv (measure_empty LM) lee_fin.
  exact: mulr_ge0 (ltW lambda0) (exprn_ge0 _ (ltW s0)).
have scalar_bounded x : `|f x| <= B by rewrite (ger0_norm (inner_norm_nonnegative (IP l) _)); exact: bounded x.
have [_ interp] := @mk2_9_22_menne_scalar_interpolation R m a s lambda B U f g w hU
  dim s0 lambda0 lambda_cap measured (@subset_refl _ U) omitted Lf1 Lg2 B0 scalar_bounded
  (fun x => inner_norm_nonnegative (IP m) _) (fun x _ => lexx (g x)) weak.
have constant0 := @mk2_9_22_interpolation_constant_nonnegative R m.
split=> //; split=> //.
apply: le_trans interp _; apply: ler_wpM2l=> //.
apply: lerD (lexx _).
by apply: ler_wpM2l; [exact: real_power_nonnegative|apply: ler_wpM2l; [exact: real_power_nonnegative|exact: grad_compare]].
Qed.

End DecayComparisonDifferenceInterpolation.
