(** Kolasiński, Lemma 9.24. Take square roots of the hole and
    gradient estimates with their original normalisation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm CoveringFamilyUP MeasureUP MeasureBasic MeasureRestriction
  RestrictedIntegralIdentity MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  SummableRealFunctionUP ExtendedPositivePower TotalScalarLpUP TotalScalarLpFiniteSeminorm
  FiniteLpLowerLimitFiniteness FunctionLatticeSeminormUP RealPower RealPowerContinuity RealPowerHalfNatural
  EllipticSystemForms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma mk2_9_24_normalised_square_root (R : realType) (m : nat) (s a C xi : R) :
  0 < s -> 0 <= a -> 0 <= C -> 0 <= xi -> a <= C*s^+m*xi^+2 ->
  real_power s (- (m%:R/2))*Num.sqrt a <= Num.sqrt C*xi.
Proof.
move=> s0 a0 C0 xi0 estimate.
have power0 : 0 <= s^+m := exprn_ge0 _ (ltW s0).
have root j : Num.sqrt (s^+j) = real_power s (j%:R/2).
  rewrite real_power_half_natural //.
  elim: j=> [|j IH]; first by rewrite !expr0 sqrtr1.
  by rewrite !exprS (@sqrtrM R _ _ (ltW s0)) IH.
have compare : Num.sqrt a <= Num.sqrt (C*s^+m*xi^+2).
  by rewrite ler_sqrt ?a0 ?(le_trans a0 estimate).
rewrite (@sqrtrM R _ _ (mulr_ge0 C0 power0)) (@sqrtrM R _ _ C0) root sqrtr_sqr (ger0_norm xi0) in compare.
have with_scale := ler_wpM2l (real_power_nonnegative s (- (m%:R/2))) compare.
pose t := real_power s (m%:R/2).
have t0 : 0 < t by exact: real_power_strictly_positive.
have cancel : t^-1*(Num.sqrt C*t*xi) = Num.sqrt C*xi.
  have regroup : t^-1*(Num.sqrt C*t*xi) = (t^-1*t)*(Num.sqrt C*xi) by ring.
  by rewrite regroup mulVf ?gt_eqF // mul1r.
by rewrite (real_power_negative_exponent _ s0) -/t cancel in with_scale *.
Qed.

Section DecayHeightNormalisation.
Variables (R : realType) (m l : nat).
Local Notation E d := (R_n R d).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (Hom (E m) (E l)).
Local Notation IP := (@euclidean_hom_inner_productP R m l).
Local Notation N := (inner_norm IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Variables (U : set X) (D : X -> H).
Local Notation mu := (measure_restrict Leb U).
Local Notation len := (finite_total_scalar_lp_norm mu (2:R)%:E (fun x => N (D x))).

Lemma mk2_9_24_gradient_norm_of_energy e :
  measure_measurable Leb U ->
  total_scalar_lp mu (2:R)%:E (fun x => N (D x)) ->
  is_elliptic_gradient_square U D e ->
  0 <= len /\ len^+2=e.
Proof.
move=> measured lp energy.
have hm := measure_restrict_is_measure LM U.
have norm0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm (2:R)%:E) lp.
split; first exact norm0.
have power := @nonnegative_total_lp_power_integral R X mu hm 2 (fun x => N (D x)) lp
  (fun x => inner_norm_nonnegative IP (D x)).
rewrite (real_power_two norm0) in power.
have actual : is_measure_integral mu (real_total_integrand (fun x => (N (D x))^+2)) (len^+2)%:E.
  apply: (measure_integral_graph_equivalent _ power)=> x z.
  rewrite real_total_integrand_graph /extended_positive_power.
  change ((real_power (N (D x)) 2)%:E = z <-> ((N (D x))^+2)%:E = z).
  by rewrite (real_power_two (inner_norm_nonnegative IP (D x))).
have given := (@restricted_integral_zero_extension_iff R X Leb LM U _ _ measured).2 energy.
exact: EFin_inj (measure_integral_unique actual given).
Qed.

End DecayHeightNormalisation.
