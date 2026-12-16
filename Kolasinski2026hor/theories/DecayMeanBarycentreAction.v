(** Kolasiński, Lemma 9.23. The weak derivative of the barycentre
    gives the actual distribution L_G(g) on the comparison ball.
    Its (-1,1) norm is finite by testing against unit gradients. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanBallVolume Hom InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormDifferentialUP
  Distributions CurrentMapDifferential FiniteCoordinates EuclideanRankOneInner EllipticSystemForms EllipticTestGradient
  MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP MeasureIntegralUP MeasureIntegralAbsolute MeasureIntegralComparison MeasureFiniteRealScaleIntegral
  RestrictedIntegralIdentity PartialExtendedOrderLoci PartialAbsolutePartsGraph SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarPairing.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EllipticOperators EllipticActionMeasurability
  NegativeNorms ComparisonCovectorGrowth ComparisonTraceEmbedding.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMeanBarycentreAction.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Local Notation U := [set x : X m | N m (x-0) < r].
Local Notation hU := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure LM U).
Local Notation DT := (@distribution_test_space R (E m) (E l) (N m) (N l) (GN m) (GN l) U hU).
Local Notation DD := (@distribution_space R (E m) (E l) (N m) (N l) (GN m) (GN l) U hU).
Local Notation value := (@distribution_value R (E m) (E l) (N m) (N l) (GN m) (GN l) U hU).
Local Notation tv := (@distribution_test_value R (E m) (E l) (N m) (N l) (GN m) (GN l) U hU).
Local Notation D theta := (@current_map_differential R m l U (tv theta)).
Local Notation W := (@mk2_6_2_vector_w1p R m l U hU 2).
Local Notation Act := (@mk2_6_2_L_action R m l U hU U).
Local Notation Neg := (@mk2_6_6_negative_norm R m l U hU 0 +oo).
Local Notation test_norm := (@mk2_6_6_test_norm R m l U hU 0 +oo).
Variables (g : X m -> X l) (F : X m -> H) (dG : H -> Hom H R^o) (M : R).
Local Notation length := (fun x : X m => NH (F x)).
Local Notation omega := (@euclidean_unit_ball_volume R m).

Theorem mk2_9_23_finite_barycentre_action :
  0 < r -> W g F -> 0 <= M -> dG 0=0 ->
  (forall z z' t, `|dG z t-dG z' t| <= M*NH (z-z')*NH t) ->
  exists S : DD, Act dG F S /\ (0 <= Neg S < +oo)%E.
Proof.
move=> r0 sobolev M0 zero Lips.
have measured := @gt_ball_lebesgue_measurable R m 0 r.
have measured_U : measure_measurable Leb (U `&` U) by rewrite setIid.
have volume : mu setT=(omega*r^+m)%:E.
  rewrite /measure_restrict setIT.
  have equal : U=[set x : X m | `|x-0|<r] by apply/seteqP; split=> x; rewrite /mkset inner_norm_topologyE.
  by rewrite equal euclidean_ball_measure.
have mass0 := mulr_ge0 (ltW (@euclidean_unit_ball_volumeE R m).2) (exprn_ge0 m (ltW r0)).
have length0 x : 0 <= length x := inner_norm_nonnegative _ _.
have L1 := (@mk2_6_14_nonnegative_lone_from_ltwo R (X m) mu hm _ mass0 volume length length0 sobolev.2.2.2.1).1.
have [[bound [bound0 growth]] borel] := @mk2_6_14_covector_growth_of_difference_bound R m l dG M M0 Lips.
have [S action] := @mk2_6_2_measurable_L_exists_of_growth R m l U hU U dG F bound
  measured_U bound0 growth (fun j => borel (euclidean_rank_one_hom (@coordinate_basis R m j.1) (@coordinate_basis R l j.2)))
  ltac:(rewrite setIid; exact sobolev.2.1) ltac:(rewrite setIid; exact L1).
exists S; split; first exact action.
apply/andP; split; first exact: (@mk2_6_6_negative_norm_nonnegative R m l U hU 0 +oo S (leey _)).
pose B := M*finite_total_scalar_lp_norm mu (1:R)%:E length.
have cap : (Neg S <= B%:E)%E.
  apply/(@mk2_6_6_negative_norm_le R m l U hU 0 +oo S B)=> theta unit.
  pose f x := dG (F x) (D theta x).
  pose majorant x := M*length x.
  have gradient := @mk2_6_6_unit_test_gradient R m l U hU theta unit.
  have bound_f x : U x -> `|f x| <= majorant x.
    move=> near.
    have growth_at := Lips (F x) 0 (D theta x).
    rewrite zero hom_zeroE !subr0 in growth_at.
    apply: le_trans growth_at _.
    have scaled := @ler_wpM2l R (M*length x) (mulr_ge0 M0 (length0 x)) _ _ (gradient x near).
    by rewrite mulr1 in scaled.
  have full := action theta; rewrite setIid in full.
  have f_integral := (@restricted_integral_zero_extension_iff R (X m) Leb LM U _ _ measured).2 full.
  have [v [absolute integral_bound]] := @measure_integral_absolute_bound R (X m) mu hm _ _ f_integral.
  have majorant_integral : is_measure_integral mu (real_total_integrand majorant) B%:E.
    have I := @total_scalar_lone_absolute_integral R (X m) mu hm length L1.
    have eq : (fun x : X m => `|length x|)=length by apply: funext=> x; rewrite ger0_norm.
    rewrite eq in I.
    exact: (@measure_finite_real_total_scale_integral R (X m) mu hm length _ M I).
  have order : measure_almost_everywhere mu (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand f)) (real_total_integrand majorant)).
    apply: (measure_almost_everywhere_mono hm _ (@measure_restrict_outside_null R (X m) Leb LM U (~` U) (fun _ hx => hx))).
    move=> x near; exists (`|f x|)%:E,(majorant x)%:E; split.
    - exists (f x)%:E; split; first by apply/real_total_integrand_graph.
      by rewrite abse_EFin.
    split; first by apply/real_total_integrand_graph.
    by rewrite lee_fin; exact: bound_f.
  have abs_cap := @measure_integral_monotone R (X m) mu hm _ _ v _ absolute majorant_integral order.
  by have h := le_trans integral_bound abs_cap; move: h; rewrite abse_EFin lee_fin normrN.
exact: le_lt_trans cap (ltry _).
Qed.

End DecayMeanBarycentreAction.
