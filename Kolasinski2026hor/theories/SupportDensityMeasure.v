(** Kolasiński, Lemma 10.7, eq:measurecomparison, and Corollary
    10.14, eq:smooth:measures. Compare the weight and the Hausdorff
    measure on the actual positive-integer density carrier. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureRestriction MeasureAbsoluteContinuity MeasureAlmostUP MeasureAlmostBasic
  HausdorffMeasure HausdorffClosedCoverAgreement MetricDensities PartialFunctionUP MeasureDensity MeasureDensityNullSets
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP RegularMeasureContinuity ExtendedRealLimitBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures AllardRectifiableSeries
  AllardRectifiableStructure AllardCompactnessStatement AllardLocalVarifolds AllardLocalIntegralCut AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalVarifoldOpenRestriction AllardLocalWeightRegularity.
From MK2 Require Import SupportDensityCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SupportDensityMeasure.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation H := (@hausdorff_measure R X m).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation A := (@mk2_support_density_carrier R n m U V).

Theorem mk2_10_7_integral_density_measure_comparison :
  open U -> is_local_integral_varifold V ->
  (forall B : set X, (H (A `&` B) <= mu B)%E) /\
  is_absolutely_continuous_measure mu (measure_restrict H A).
Proof.
move=> open_U integral_V.
have is_V := integral_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have measure_H := @hausdorff_measure_is_measure R X m.
have regular_H := borel_regular_is_regular measure_H (@hausdorff_measure_borel_regular R X m).
have [_ carried] := mk2_10_7_integral_density_carrier open_U integral_V.
have [K [O [compact_K open_O increasing exhaust]]] := @open_set_compact_exhaustion R n U open_U.
pose W j := @allard_local_base_cut R n m U V (K j).
pose nu j := varifold_weight (W j).
have integral_W j : is_integral_varifold (W j) := allard_local_integral_cut open_U (compact_K j).1 (compact_K j).2 integral_V.
have finite_nu j : (nu j setT < +oo)%E.
  rewrite /nu /W allard_local_base_cut_weight setTI.
  have local_radon := (allard_3_1 (integral_varifold_rectifiable (integral_W j)).1).2.
  by have h := radon_compact_finite local_radon (compact_K j).1; rewrite /W allard_local_base_cut_weight setIid in h.
have agrees j B : B `<=` O j -> nu j B = mu B.
  move=> sub_B; exact: local_varifold_weight_base_cut (subset_trans sub_B (open_O j).2).
have positive j x : O j x -> A x -> (0 < upper_metric_density m (nu j) x)%E.
  move=> Ox [_ [q [q0 density]]].
  have density_nu := ((@allard_density_local_agreement R X m (nu j) mu (O j) x
    (open_O j).1 Ox (agrees j) (q%:R)%:E).2 density).1.
  by rewrite density_nu lte_fin ltr0n.
split.
- move=> B.
  pose F j := (A `&` B) `&` O j.
  have pieces : A `&` B = \bigcup_j F j.
    apply/seteqP; split=> x.
    + move=> [Ax Bx]; have [j _ Ox] := exhaust x Ax.1.2.
      by exists j; split=> //; split.
    by move=> [j _ [[Ax Bx] _]].
  have increasing_F j k : (j <= k)%N -> F j `<=` F k.
    by move=> jk x [x_AB Ox]; split=> //; exact: increasing j k jk x Ox.
  rewrite pieces; apply: extended_order_limit_upper_bound
    (regular_measure_continuity_below measure_H regular_H increasing_F).2 _=> j.
  have lower := @allard_integral_hausdorff_weight_bound R n m (W j) (F j)
    (integral_W j) (finite_nu j) (fun x hx => positive j x hx.2 hx.1.1).
  change (is_true (H (F j) <= nu j (F j))%E) in lower.
  rewrite (agrees j (F j) (fun x hx => hx.2)) in lower.
  apply: le_trans lower _.
  exact: (@measure_mono R X mu measure_mu (F j) B (fun x hx => hx.1.2)).
move=> B null.
change (H (A `&` B) = 0%E) in null.
have zero_on j : mu (B `&` O j) = 0%E.
  have zero : H (A `&` (B `&` O j)) = 0%E.
    apply: (@measure_null_subset R X H measure_H _ _ _ null)=> x [Ax [Bx _]].
    by split.
  have value : mu (A `&` (B `&` O j)) = 0%E.
    rewrite -(agrees j (A `&` (B `&` O j)) (fun x hx => hx.2.2)).
    rewrite /nu (allard_3_5_1_b_weight (integral_varifold_rectifiable (integral_W j))).
    exact: (measure_density_null_set measure_H (measure_with_density_laws _ _) zero).
  have missed : mu ((B `&` O j) `\` A) = 0%E.
    apply: (measure_null_subset measure_mu _ carried)=> x [[_ Ox] off].
    by split; first exact: (compact_K j).2 x ((open_O j).2 x Ox).
  apply: (measure_null_subset measure_mu _ (measure_null_union measure_mu value missed))=> x Bx.
  by case: (pselect (A x))=> Ax; [left|right]; split.
have outside : mu (B `\` U) = 0%E by apply: local_varifold_weight_outside=> // x [_].
have inside := @measure_null_countable_union R X nat mu measure_mu setT (fun j => B `&` O j)
  (countableP _) (fun j _ => zero_on j).
apply: (measure_null_subset measure_mu _ (measure_null_union measure_mu outside inside))=> x Bx.
case: (pselect (U x))=> Ux; last by left; split.
have [j _ Ox] := exhaust x Ux; right; by exists j; split.
Qed.

End SupportDensityMeasure.
