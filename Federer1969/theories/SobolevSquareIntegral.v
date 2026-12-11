(** Federer (1969), 5.2.4, p. 538, the use of Schwarz's inequality
    on the finite ball for each of the Taylor terms. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric PartialFunctionUP
  PartialFunctionBasic PartialNormPower PartialNormProduct
  ExtendedRealOrderTopology ExtendedPositivePower RealPower RealPowerHalfNatural
  RealPowerNaturalHausdorff MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableTotalBasic FiniteMeasureBoundedNorm
  MeasureLpNorm MeasureHolderNormProduct SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sobolev_square_root_power]: supporting interpretation
    of the half-power in the Schwarz factor in Federer 5.2.4, p. 538,
    including a vanishing square integral. *)
Lemma sobolev_square_root_power (R : realType) (a : R) :
  0 <= a -> real_power a (2 : R)^-1 = Num.sqrt a.
Proof.
rewrite le_eqVlt => /orP [/eqP <-|ha].
- by rewrite real_power_zero_base ?sqrtr0 // invr_eq0 pnatr_eq0.
- by rewrite -[(_ : R)^-1]div1r real_power_positive_square_root.
Qed.

(** Source for [sobolev_finite_measure_schwarz]: the Schwarz inequality
    for the polynomial terms and the remainder in Federer 5.2.4, p. 538.
    Here the nonnegative factor paired with the constant one is scalar.
    Taking the measure restricted to the ball gives the factor
    consisting of the square root of its volume. *)
Theorem sobolev_finite_measure_schwarz (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (M A : R) (g : X -> R) :
  mu setT = M%:E ->
  0 <= A ->
  (forall x, 0 <= g x) ->
  is_measure_measurable_function mu
    (partial_function_total (g : X -> real_norm_metric_space (scalar_absolute_value_norm R))) ->
  is_measure_integral mu (real_total_integrand (fun x => (g x)^+2)) A%:E ->
  exists J : R, is_measure_integral mu (real_total_integrand g) J%:E /\
    0 <= J <= Num.sqrt M * Num.sqrt A.
Proof.
move=> hmass hA hg0 hg hi.
pose N (x : R^o) := `|x|.
pose hN := scalar_absolute_value_norm R.
pose gP := partial_function_total (g : X -> real_norm_metric_space hN).
pose one := partial_function_total (fun _ : X => (1 : real_norm_metric_space hN)).
have hM : 0 <= M.
  have h := @measure_nonnegative R X mu hm setT.
  by rewrite hmass lee_fin in h.
have hOne : is_measure_measurable_function mu one.
  exact: (@measurable_total_constant R X
    [the topologicalType of real_norm_metric_space hN] mu hm 1).
have hPowG : is_measure_integral mu (partial_norm_power N 2 gP) A%:E.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  rewrite real_total_integrand_graph.
  split.
  - move=> hz; exists (g x); split=> //.
    by rewrite /N (ger0_norm (hg0 x)) real_power_natural_exponent.
  - move=> [y [hy hz]]; change (g x = y) in hy.
    by move: hz; rewrite -hy /N (ger0_norm (hg0 x)) real_power_natural_exponent.
have hPowOne : is_measure_integral mu (partial_norm_power N 2 one) M%:E.
  have h := @finite_measure_constant_integral R X mu hm M 1 hmass.
  rewrite mul1r in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  split.
  - move=> hz; exists 1; split=> //.
    by rewrite /N normr1 real_power_one_base.
  - move=> [y [hy hz]]; change ((1 : R^o) = y) in hy.
    by move: hz; rewrite -hy /N normr1 real_power_one_base.
have h2 : (1 <= (2 : R)) by rewrite ler1n.
have hConjugate : ((2 : R)^-1 + 2^-1 = 1).
  by rewrite [RHS]splitr mul1r.
have hNormG : measure_lp_norm mu N 2 gP = (Num.sqrt A)%:E.
  rewrite (@measure_lp_norm_of_integral R X R^o N hN mu 2 gP A%:E hm h2 hg hPowG)
    /extended_positive_power sobolev_square_root_power //.
have hNormOne : measure_lp_norm mu N 2 one = (Num.sqrt M)%:E.
  rewrite (@measure_lp_norm_of_integral R X R^o N hN mu 2 one M%:E hm h2 hOne hPowOne)
    /extended_positive_power sobolev_square_root_power //.
have [J [hJ0 [hJ hBound]]] := @measure_holder_finite_norms R X R^o R^o N N hN hN mu hm
  2 2 (Num.sqrt M) (Num.sqrt A) one gP h2 h2 hConjugate hOne hg hNormOne hNormG.
exists J; split; last by rewrite hJ0 hBound.
apply: (measure_integral_graph_equivalent _ hJ)=> x z.
rewrite real_total_integrand_graph (@partial_norm_product_graph R X R^o R^o N N hN hN).
split.
- move=> [a [b [ha [hb hz]]]].
  change ((1 : R^o) = a) in ha; change (g x = b) in hb.
  by move: hz; rewrite -ha -hb /N normr1 mul1r ger0_norm.
- move=> hz; exists 1,(g x); split=> //; split=> //.
  by rewrite /N normr1 mul1r ger0_norm.
Qed.
