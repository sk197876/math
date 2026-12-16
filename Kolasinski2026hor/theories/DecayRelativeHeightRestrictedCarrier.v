(** Kolasiński, Lemma 9.21. Apply the density and tilt bounds for
    the original varifold to the weight restricted to Menne's domain. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanBallVolume MetricSubsetBackground
  CoveringFamilyUP MetricClosedBalls MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedAlmostEverywhere.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardFirstVariationFunctional AllardLocalWeightRegularity AllardLocalVarifoldOpenRestriction
  AllardMonotonicityDensity.
From Menne2010 Require Import ApproximationStatement MultilayerStatements.
From Menne2012 Require Import Lemma57Statement.
From MK2 Require Import Section8LemmaSetting DecayRelativeHeightCarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRelativeHeightRestrictedCarrier.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Loc U := (@metric_subset R GB (pi @^-1` U)).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Variables (T : projection_grassmann R n k) (U : set X) (V : set (Loc U) -> \bar R).
Variables (r epsilon gamma delta : R).
Local Notation O x := (@metric_open_ball R X x (2*r)).
Local Notation B x t := (@metric_closed_ball R X x t).
Local Notation C := (menne_cylinder T (0:X) r r%:E).
Local Notation U0 := (mk2_8_2_U0 T r r%:E).
Local Notation V0 := (@allard_local_open_restrict R n k U U0 V).
Local Notation mu := (local_varifold_weight V).
Local Notation mu0 := (local_varifold_weight V0).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation variation0 := (@allard_local_total_first_variation R n k U0 V0).
Local Notation tilt := (menne_local_tilt T V).
Local Notation tilt0 := (menne_local_tilt T V0).
Local Notation H := (@menne_3_15_H R k l mu0 variation0 tilt0 C r gamma delta).

Theorem mk2_9_21_relative_height_restricted_carrier :
  allard_local_varifold V -> U0 `<=` U -> variation U = 0%E ->
  0 <= gamma -> epsilon <= gamma -> delta <= 1 ->
  measure_almost_everywhere mu [set x | C x ->
    (tilt (O x) <= epsilon%:E*mu (O x))%E /\
    forall t, 0 < t < 2*r -> ((omega*t^+k)%:E <= mu (B x t))%E] ->
  mu0 (C `\` H) = 0%E.
Proof.
move=> is_V sub_U stationary gamma0 epsilon_gamma delta1 good.
have measure_mu := allard_local_weight_is_measure is_V.
have [mass_eq variation_eq tilt_eq _ _] := mk2_8_2_restriction_agreement sub_U is_V.
have weight_eq : mu0 = measure_restrict mu U0.
  by apply: funext=> S; rewrite allard_local_open_restrict_weight /measure_restrict setIC.
have measure_mu0 : is_measure mu0 by rewrite weight_eq; exact: measure_restrict_is_measure measure_mu U0.
have in_U0 x : C x -> O x `<=` U0 by move=> Cx z in_ball; exists x.
apply: (@mk2_9_21_relative_height_carrier R k l mu0 variation0 tilt0 C r gamma delta measure_mu0 gamma0 delta1).
- move=> x Cx; have O_U0 := in_U0 x Cx.
  rewrite (variation_eq _ O_U0).
  exact: (allard_stationary_local_zero is_V stationary (subset_trans O_U0 sub_U)).
rewrite weight_eq; apply/(restricted_almost_everywhere_iff mu U0 _).
apply: (@measure_almost_everywhere_mono R X mu measure_mu _ _ _ good).
move=> x at_x _ Cx.
have [tilt_bound mass_bound] := at_x Cx.
have O_U0 := in_U0 x Cx.
split.
- rewrite (tilt_eq _ O_U0) -weight_eq (mass_eq _ O_U0).
  apply: le_trans tilt_bound _.
  have compare : (epsilon%:E <= gamma%:E)%E by rewrite lee_fin.
  exact: (@lee_wpmul2r R (mu (O x)) (measure_nonnegative measure_mu _) _ _ compare).
move=> t range.
have B_U0 := @mk2_8_2_ball_U0 R k l T r r%:E x t Cx (andP range).2.
by rewrite -weight_eq (mass_eq _ B_U0); exact: mass_bound t range.
Qed.

End DecayRelativeHeightRestrictedCarrier.
