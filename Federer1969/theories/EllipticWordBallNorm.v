(** Federer (1969), 5.2.5, p. 539. A finite outer jet
    norm controls the outer norm of each coordinate word. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  InnerMetric InnerNorm HilbertFormCompactness CoveringFamilyUP MetricClosedBalls
  ContinuousMultilinearSealed NormRegularity
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralComparison
  MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere PartialExtendedOrderLoci
  BorelRegularMeasureUP TopologicalBorel RestrictedIntegralIdentity
  SummableRealFunctionUP SummableRealArithmetic PartialFunctionBasic
  ExtendedPositivePower RealPowerNaturalHausdorff
  EllipticL2 EllipticL2SquaredIntegral EllipticLocalMeasurability
  SobolevHilbertDifferential EllipticIteratedHilbertSquares EllipticJetFields
  EllipticJetBallNorm EllipticCoordinateWordHarmonic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WordBallNorm.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation e := (@coordinate_basis R m).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables (U : set X) (f : X -> Y) (i : nat).
Local Notation word s := (@elliptic_coordinate_word R m k U f i s).
Local Notation length := (@elliptic_jet_ball_length R m k U f i).
Local Notation jnorm := (@elliptic_jet_ball_l2_norm R m k U f i).
Variables (b : T) (rho p : R).
Local Notation BR := (metric_open_ball b rho).
Local Notation nu := (measure_restrict mu BR).
Local Notation hn := (measure_restrict_is_measure hm BR).

(** Source for [elliptic_coordinate_word_ball_finite]: the
    finite norms used in the sum in Federer 5.2.5, p. 539.
    Each term of the coordinate sum in 1.10.6, pp. 39–40,
    is bounded by the full nonnegative sum. *)
Lemma elliptic_coordinate_word_ball_finite (s : {ffun 'I_i -> 'I_m}) :
  BR `<=` [set x : T | U x] ->
  norm_class_all_orders GX GY U f ->
  norm_class GX GY U (word s) 0%N ->
  jnorm b rho = p%:E ->
  exists a : R, (0 <= a)%R /\
    elliptic_ball_l2_norm b rho (partial_function_total
      (fun x : T => (word s x : inner_metric_space hY))) = a%:E /\
    is_measure_integral nu (real_total_integrand (fun x => (NY (word s x))^+2)) (a^+2)%:E.
Proof.
move=> hBU hf hs hp.
pose F := fun x : T => (word s x : inner_metric_space hY).
pose a := elliptic_ball_l2_norm b rho (partial_function_total F).
have hM := @elliptic_restricted_continuous_field_measurable R m Y
  (@euclidean_inner_product R k) hY U BR (word s) hBU (norm_class_continuous hs).
have h0 := elliptic_l2_norm_nonnegative hn hM.
have hI := @elliptic_total_l2_squared_integral R T nu Y _ hY F hn hM.
change (is_true (0 <= a)%E) in h0.
change (is_measure_integral nu (real_total_integrand (fun x => (NY (word s x))^+2))
  (extended_positive_power a 2)) in hI.
have [_ hSub] := @elliptic_jet_ball_finite_square_integral R m k U f hf i b rho p hBU hp.
have hB : measure_measurable mu BR :=
  borel_regular_borel_measurable hm (euclidean_lebesgue_borel_regular R m)
    (open_borel_set (metric_open_ball_open b rho)).
have hJ := (@restricted_integral_zero_extension_iff R T mu hm BR _ _ hB).2 hSub.
have hScaled := @real_total_integral_scale R T nu hn
  (fun x => (length x)^+2) (p^+2) (i`!%:R) hJ.
have hAE : measure_almost_everywhere nu (partial_extended_le_locus
    (real_total_integrand (fun x => (NY (word s x))^+2))
    (real_total_integrand (fun x => i`!%:R * (length x)^+2))).
  apply/restricted_almost_everywhere_iff.
  apply: (@measure_almost_everywhere_mono R T mu hm setT _ _
    (measure_almost_everywhere_true hm))=> x _ hx.
  exists ((NY (word s x))^+2)%:E, (i`!%:R * (length x)^+2)%:E.
  rewrite !real_total_integrand_graph lee_fin; split=> //; split=> //.
  rewrite /elliptic_jet_ball_length
    (elliptic_hilbert_differential_length_factorial_square hY e (ev i)).
  rewrite (bigD1 s) //= lerDl; exact: sumr_ge0 (fun j _ => sqr_ge0 (NY (word j x))).
have hBound := @measure_integral_monotone R T nu hn _ _ _ _ hI hScaled hAE.
have hTwo : (0 < (2 : R))%R by rewrite ltr0n.
have hFin : (a < +oo)%E.
  have hP := le_lt_trans hBound (ltry _).
  by move: hP; rewrite (extended_positive_power_finite_iff h0 hTwo).
have hReal : a \is a fin_num by rewrite (ge0_fin_numE h0).
have hEq := esym (fineK hReal).
have ha : (0 <= fine a)%R by move: h0; rewrite hEq lee_fin.
exists (fine a); split=> //; split=> //.
by move: hI; rewrite hEq /extended_positive_power (real_power_natural_exponent 2%N ha).
Qed.
End WordBallNorm.
