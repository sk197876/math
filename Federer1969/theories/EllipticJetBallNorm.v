(** Federer (1969), 5.2.5, pp. 538–539. The norms in
    the first conclusion are the local L² norms of
    the actual higher derivatives, with their normalized
    Hilbert lengths. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  InnerMetric InnerNorm InnerProductUP HilbertFormCompactness CoveringFamilyUP ScalarInnerProduct
  MetricClosedBalls NormMetric NormMetricScaleContinuity RealMetricBackground RealNormUP
  NormClassOneUP NormDifferentialUP NormRegularity NormClassHigherUP NormClassHigherFields
  NormClassZeroTopology NormClassHigherDerivative NormClassHigherRestriction
  NormHigherDifferentialUnique NormOpenDomainLaws
  ContinuousMultilinearSealed ContinuousMultilinearNorm
  BorelFunctionUP BorelFunctionBasic BorelRegularMeasureUP TopologicalBorel
  MeasurableFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralComparison MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci
  MeasureSubsetIntegral RestrictedIntegralIdentity PartialZeroExtension
  RealSubsetIntegralAgreement SummableRealFunctionUP PartialFunctionBasic
  ExtendedPositivePower ExtendedPositivePowerOrder RealPowerNaturalHausdorff
  EllipticL2 EllipticL2SquaredIntegral EllipticJetFields EllipticLocalMeasurability
  SobolevHilbertDifferential SobolevDerivativeLengthOnBall SobolevTaylorMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticJetNorm.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation e := (@coordinate_basis R m).
Local Notation T := (inner_metric_space hX).
Local Notation scalarH := (inner_metric_space (scalar_inner_productP R)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables (U : set X) (f : X -> Y).

(** Source for [elliptic_jet_ball_length]: Federer 5.2.5,
    p. 538, uses the Hilbert norm of (D^q f) from 1.10.6,
    pp. 39–40. *)
Definition elliptic_jet_ball_length (q : nat) (x : X) :=
  sobolev_hilbert_differential_length hY e (ev q) (@elliptic_jet R m k U f q x).

Local Notation cutoff q b r := (@sobolev_derivative_length_on_ball R X Y (Z (q%N))
  (@euclidean_inner_product R m) (@euclidean_inner_product R k)
  hX hY m (q%N) e (ev (q%N)) b r (@elliptic_jet R m k U f (q%N))).

(** Source for [elliptic_jet_ball_l2_norm]: the notation
    for local derivative norms in Federer 5.2.5, p. 538,
    uses the definition of 5.2.1, p. 532. *)
Definition elliptic_jet_ball_l2_norm (q : nat) (b : T) (r : R) :=
  elliptic_ball_l2_norm b r
    (partial_function_total (fun x : T => (cutoff q b r x : scalarH))).

Hypothesis hf : norm_class_all_orders GX GY U f.

(** Source for [elliptic_jet_operator_class_zero]: the
    actual fields of 3.1.11, pp. 219–221, are continuous
    on the original domain in the setting of 5.2.5, p. 538. *)
Lemma elliptic_jet_operator_class_zero q :
  norm_class_zero NX (ZN q) U (@elliptic_jet R m k U f q).
Proof.
have [D [hD hCont]] := @norm_class_higher_fields R X Y NX NY GX GY
  Z ev ZN hZ U f q (hf q).
apply: (norm_class_zero_domain_agreement _ (hCont q (leqnn _))).
move=> x hx.
have h1 := hD q (leqnn _) x hx.
have h2 := @elliptic_jet_actual R m k U f q x hf hx.
exact: (@norm_higher_differential_unique R X Y NX NY GX GY
  Z ev ZN hZ U f q x _ _ h1 h2).
Qed.

(** Source for [elliptic_jet_ball_subset_square_integral]:
    the local norm in Federer 5.2.5, pp. 538–539, gives
    the subset integral of the squared Hilbert length. *)
Lemma elliptic_jet_ball_subset_square_integral q (b : T) r :
  metric_open_ball b r `<=` [set x : T | U x] ->
  (0 <= elliptic_jet_ball_l2_norm q b r)%E /\
  is_measure_subset_integral mu (metric_open_ball b r)
    (real_total_integrand (fun x => (elliptic_jet_ball_length q x)^+2))
    (extended_positive_power (elliptic_jet_ball_l2_norm q b r) 2).
Proof.
move=> hBU.
pose B := metric_open_ball b r.
pose nu := measure_restrict mu B.
pose hn := measure_restrict_is_measure hm B.
pose F := fun x : T => (cutoff q b r x : scalarH).
have hBorel (E : set T) : borel_set E -> measure_measurable mu E.
  exact: (borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R m)).
have hB := hBorel B (open_borel_set (metric_open_ball_open b r)).
have hBC : norm_class_zero NX (ZN q) B (@elliptic_jet R m k U f q).
  apply: (@norm_class_zero_open_restriction R X (Z q) NX (ZN q) U B
    (@elliptic_jet R m k U f q)).
  - exact: hBU.
  - have hBall : B = [set x : X | NX (x-b) < r]%R.
      apply: funext=> x; apply: propext.
      change ((mdist b x < r)%R <-> (NX (x-b) < r)%R).
      by rewrite inner_metric_distanceE -opprB inner_normN.
    rewrite hBall; exact: (@norm_open_ball_domain_interior R X NX GX b r).
  - exact: elliptic_jet_operator_class_zero.
have hG : is_borel_function (cutoff q b r).
  exact: (@sobolev_derivative_length_on_ball_borel R X Y (Z q)
    (@euclidean_inner_product R m) (@euclidean_inner_product R k)
    hX hY m q e (ev q) (ZN q) (hZ q) b r
    (@elliptic_jet R m k U f q) hBC).
have hIdent : continuous (fun t : real_line_metric R => (t : scalarH)).
  apply: (@metric_fixed_lipschitz_continuous R (real_line_metric R) scalarH _ 1 ler01)
    => a d.
  by rewrite real_line_metric_distanceE inner_metric_distanceE scalar_inner_normE mul1r.
have hMeas : is_measure_measurable_function nu (partial_function_total F).
  apply: (@sobolev_borel_total_measurable R T scalarH nu hn _ F).
  - move=> E hE; exact: (@measure_restrict_measurable R T mu B E (hBorel E hE)).
  - exact: (borel_function_composition hG (continuous_borel_function hIdent)).
have hI := @elliptic_total_l2_squared_integral R T nu R^o _
  (scalar_inner_productP R) F hn hMeas.
split; first exact: (elliptic_l2_norm_nonnegative hn hMeas).
have hSub := (@restricted_integral_zero_extension_iff R T mu hm B _ _ hB).1 hI.
apply: (real_subset_integral_agreement _ hSub)=> x hx.
have h0 := @sobolev_derivative_length_on_ball_nonnegative R X Y (Z q)
  (@euclidean_inner_product R m) (@euclidean_inner_product R k)
  hX hY m q e (ev q) b r (@elliptic_jet R m k U f q) x.
rewrite /F scalar_inner_normE (ger0_norm h0).
by rewrite (@sobolev_derivative_length_on_ballE R X Y (Z q)
  (@euclidean_inner_product R m) (@euclidean_inner_product R k)
  hX hY m q e (ev q) b r (@elliptic_jet R m k U f q) x hx).
Qed.

(** Source for [elliptic_jet_ball_finite_square_integral]:
    the finite local squared norm used to integrate the
    coordinate-word estimate in Federer 5.2.5, p. 539. *)
Lemma elliptic_jet_ball_finite_square_integral q (b : T) r a :
  metric_open_ball b r `<=` [set x : T | U x] ->
  elliptic_jet_ball_l2_norm q b r = a%:E ->
  (0 <= a)%R /\
  is_measure_subset_integral mu (metric_open_ball b r)
    (real_total_integrand (fun x => (elliptic_jet_ball_length q x)^+2)) (a^+2)%:E.
Proof.
move=> hBU hEq.
have [h0 hI] := @elliptic_jet_ball_subset_square_integral q b r hBU.
move: h0; rewrite hEq lee_fin=> ha.
split=> //.
by move: hI; rewrite hEq /extended_positive_power (real_power_natural_exponent 2%N ha).
Qed.

(** Source for [elliptic_jet_ball_hilbert_normE]: the scalar
    Hilbert length and the field's Hilbert norm give the
    same local L² value, as used in Federer 5.2.5, p. 539. *)
Lemma elliptic_jet_ball_hilbert_normE q (b : T) r
    (H : Z q -> Z q -> R) (hH : is_inner_product H) :
  metric_open_ball b r `<=` [set x : T | U x] ->
  (forall z, inner_norm hH z = sobolev_hilbert_differential_length hY e (ev q) z) ->
  norm_class_zero NX (inner_norm hH) U (@elliptic_jet R m k U f q) ->
  elliptic_jet_ball_l2_norm q b r = elliptic_ball_l2_norm b r
    (partial_function_total (fun x : T => (@elliptic_jet R m k U f q x : inner_metric_space hH))).
Proof.
move=> hBU hLength hCont.
pose B := metric_open_ball b r.
pose nu := measure_restrict mu B.
pose hn := measure_restrict_is_measure hm B.
pose F := fun x : T => (@elliptic_jet R m k U f q x : inner_metric_space hH).
have hB : measure_measurable mu B :=
  borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R m)
    (open_borel_set (metric_open_ball_open b r)).
have hMeas := @elliptic_restricted_continuous_field_measurable R m (Z q) H hH
  U B (@elliptic_jet R m k U f q) hBU hCont.
have h0 := elliptic_l2_norm_nonnegative hn hMeas.
have hI := @elliptic_total_l2_squared_integral R T nu (Z q) H hH F hn hMeas.
have hSquare : (fun x : T => (inner_norm hH (F x))^+2)%R =
    (fun x : T => (elliptic_jet_ball_length q x)^+2)%R.
  by apply: funext=> x; rewrite /F /elliptic_jet_ball_length hLength.
rewrite hSquare in hI.
have [h0L hL] := @elliptic_jet_ball_subset_square_integral q b r hBU.
have hSub := (@restricted_integral_zero_extension_iff R T mu hm B _ _ hB).1 hI.
have hEq := measure_integral_unique hL hSub.
have hTwo : (0 < (2 : R))%R by rewrite ltr0n.
have hRoot := congr1 (fun t => extended_positive_power t (2%R^-1)%R) hEq.
by rewrite (extended_positive_power_root_cancel h0L hTwo)
  (extended_positive_power_root_cancel h0 hTwo) in hRoot.
Qed.

(** Source for [elliptic_jet_ball_l2_norm_inclusion]: the
    inclusion comparison for the local norms in Federer
    5.2.5, pp. 538–539, from 2.4.4(5), p. 82. *)
Lemma elliptic_jet_ball_l2_norm_inclusion q (b d : T) r s :
  metric_open_ball b r `<=` metric_open_ball d s ->
  metric_open_ball d s `<=` [set x : T | U x] ->
  (elliptic_jet_ball_l2_norm q b r <= elliptic_jet_ball_l2_norm q d s)%E.
Proof.
move=> hBC hs.
pose B := metric_open_ball b r.
pose C := metric_open_ball d s.
have hBr : B `<=` [set x : T | U x] := subset_trans hBC hs.
have [hr0 hr] := @elliptic_jet_ball_subset_square_integral q b r hBr.
have [hs0 hsI] := @elliptic_jet_ball_subset_square_integral q d s hs.
have hSq := measure_integral_monotone hm hr hsI.
have hAe : measure_almost_everywhere mu
  (partial_extended_le_locus
    (partial_function_zero_extension 0 B
      (real_total_integrand (fun x => (elliptic_jet_ball_length q x)^+2)))
    (partial_function_zero_extension 0 C
      (real_total_integrand (fun x => (elliptic_jet_ball_length q x)^+2)))).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  pose a := ((elliptic_jet_ball_length q x)^+2)%:E.
  have ha : (0 <= a)%E by rewrite /a lee_fin sqr_ge0.
  case: (pselect (B x))=> hx.
  - exists a,a; split.
    + by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
    + split; last exact: lexx.
      by rewrite partial_function_zero_extension_on ?real_total_integrand_graph //; exact: hBC x hx.
  case: (pselect (C x))=> hy.
  - exists 0,a; split.
    + by rewrite partial_function_zero_extension_off.
    + split; last exact: ha.
      by rewrite partial_function_zero_extension_on ?real_total_integrand_graph.
  - exists 0,0; split.
    + by rewrite partial_function_zero_extension_off.
    + by split; rewrite ?partial_function_zero_extension_off //.
have hTwo : (0 < (2 : R))%R by rewrite ltr0n.
by rewrite -(extended_positive_power_order_embedding hr0 hs0 hTwo); exact: hSq hAe.
Qed.

(** Source for [elliptic_jet_ball_l2_norm_mono]: the
    equal-order case of Federer 5.2.5, pp. 538–539. *)
Corollary elliptic_jet_ball_l2_norm_mono q (b : T) r s :
  (r <= s)%R -> metric_open_ball b s `<=` [set x : T | U x] ->
  (elliptic_jet_ball_l2_norm q b r <= elliptic_jet_ball_l2_norm q b s)%E.
Proof.
move=> hrs hs; apply: (@elliptic_jet_ball_l2_norm_inclusion q b b r s _ hs).
by move=> x hx; exact: lt_le_trans hx hrs.
Qed.
End EllipticJetNorm.
