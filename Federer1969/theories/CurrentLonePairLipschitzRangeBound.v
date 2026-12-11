(** Federer (1969), 4.1.29, p. 387, separability assertion:
    a globally Lipschitz map from the original pair domain into
    compact K sends every actual q(v) into F_(m,K), with one
    bound by its original J cost. The compact source index and
    its sharp F<=J estimate are derived first. This supporting
    law does not assume normality or finite mass of q(v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant LipschitzNeighbourhoodRetractBasic
  SmoothCompactSet
  CurrentSpaces FlatCurrentsUP CurrentFlatNorm CurrentFlatCompactMonotone
  CurrentLipschitzCompactImage CurrentLipschitzFlatCoefficient
  CurrentLipschitzFlatCoefficientMonotone CurrentLonePairImageUP
  CurrentLonePairImageSealed CurrentLonePairCost CurrentLonePairGlobalFlat
  CurrentLonePairCompactBound CurrentFlatLipschitzPushforwardSealed
  CurrentCompactLipschitzPushforwardFlatBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PairLipschitzRange.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables W U : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable r : X -> X.
Hypothesis hImage : forall x, W x -> U (r x).
Hypothesis hLip : @is_metric_lipschitz R XT XT W r.
Local Notation hLocal := (@metric_lipschitz_is_local R XT XT W r hLip).
Variable K : smooth_compact_set hNX U.
Hypothesis hRange : forall x, W x -> smooth_compact_carrier K (r x).
Local Notation P := (@current_lone_pair_space R h2 n m W hW).
Local Notation q := (@CurrentLonePair.map R h2 n m W hW).
Local Notation J := (@current_lone_pair_cost R h2 n m W hW).
Local Notation hFlat := (@current_lone_pair_is_flat R h2 n m W hW).
Local Notation Push := (fun v : P => @CurrentFlatLipschitzPushforward.value
  R h2 n n m W U hW hU r hImage hLocal (q v) (hFlat v)).
Local Notation L := (@metric_lipschitz_constant R XT XT W r hLip).

(** Source for [current_lone_pair_lipschitz_range_bound]:
    the original q followed by the original Lipschitz image takes
    values in the original compact index K and has one global
    J bound, supporting 4.1.29, p. 387. The source may be
    empty and the two coefficient degrees remain m and m+1. *)
Theorem current_lone_pair_lipschitz_range_bound (v : P) :
  @is_flat_current_supported_in R h2 n m U hU K (Push v) /\
  (@current_flat_norm R h2 n m U hU K (Push v)<=
    ((current_lipschitz_flat_coefficient m L)*(J v))%:E)%E.
Proof.
have [A [hA hCost]] := @current_lone_pair_compact_bound R h2 n m W hW v.
pose rA := @current_lipschitz_compact_image R n n W U hW r hImage hLocal A.
have hAK : smooth_compact_carrier rA `<=` smooth_compact_carrier K.
  rewrite current_lipschitz_compact_image_carrier.
  move=> y [x hx <-]; exact: (@hRange x (smooth_compact_in_domain A x hx)).
have hValue := @CurrentFlatLipschitzPushforward.laws R h2 n n m W U hW hU
  r hImage hLocal (q v) (hFlat v).
have hFlatA : @is_flat_current_supported_in R h2 n m U hU rA (Push v) :=
  ((hValue.2 A hA).1).
have hLipA := @metric_lipschitz_on_subset R XT XT W
  (smooth_compact_carrier A) r (smooth_compact_in_domain A) hLip.
pose LA := @metric_lipschitz_constant R XT XT (smooth_compact_carrier A) r hLipA.
have hLeast := @metric_lipschitz_constant_specification R XT XT
  (smooth_compact_carrier A) r hLipA.
have hLNonnegative := @metric_lipschitz_constant_nonnegative R XT XT W r hLip.
have hLANonnegative := @metric_lipschitz_constant_nonnegative R XT XT
  (smooth_compact_carrier A) r hLipA.
have hGlobalBound : @is_metric_lipschitz_bound R XT XT
    (smooth_compact_carrier A) r L.
  split; first exact: hLNonnegative.
  move=> x y hx hy; exact: (@metric_lipschitz_constant_attained R XT XT W r hLip
    x y (smooth_compact_in_domain A x hx) (smooth_compact_in_domain A y hy)).
have hLA : LA<=L := @metric_lipschitz_constant_minimal R XT XT
  (smooth_compact_carrier A) r hLipA L hGlobalBound.
have hCoefficient := @current_lipschitz_flat_coefficient_monotone R m LA L
  hLANonnegative hLNonnegative hLA.
have hBound := @current_flat_lipschitz_pushforward_flat_bound R h2 n n m
  W U hW hU r hImage hLocal A LA hLeast (q v) (hFlat v) hA.
have hCoefficientNonnegative : (0<=(current_lipschitz_flat_coefficient m LA)%:E)%E.
  rewrite lee_fin; exact: current_lipschitz_flat_coefficient_nonnegative hLANonnegative.
have hScaled := lee_wpmul2l hCoefficientNonnegative hCost.
have hCostBound := le_trans hBound hScaled.
rewrite -EFinM in hCostBound.
have hJNonnegative := real_seminorm_nonnegative
  (@current_lone_pair_cost_seminorm R h2 n m W hW) v.
have hProduct := @ler_wpM2r R (J v) hJNonnegative _ _ hCoefficient.
have hTarget := @current_flat_compact_monotone R h2 n m U hU rA K hAK (Push v).
split.
- exact: (@flat_current_compact_monotone R h2 n m U hU rA K hAK (Push v) hFlatA).
- apply: (le_trans (le_trans hTarget hCostBound)); rewrite lee_fin.
  exact: hProduct.
Qed.
End PairLipschitzRange.
