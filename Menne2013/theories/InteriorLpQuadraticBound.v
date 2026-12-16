(** Menne (2013), proof of Theorem 3.4, p. 724. Transfer
    the Lp bound of a nonnegative field length to its quadratic
    moment on a finite-volume ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableGraphEquivalence MeasurableFunctionUP MeasurableNormPower PartialNormPower PartialFunctionBasic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP TotalScalarMeasurability
  RealTotalMeasurabilityProjection SummableRealFunctionUP
  FiniteLpLowerLimitFiniteness RadialHolderExtensionPolar
  ExtendedPositivePower RealPower RealPowerContinuity RealPowerNaturalHausdorff RealPowerSuccessor.
From Federer Require Import ConjugateExponents.
From GT2001 Require Import SobolevLonePassage PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorLpQuadraticBound.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation L t := (total_scalar_lp mu t%:E).
Local Notation N t := (finite_total_scalar_lp_norm mu t%:E).
Local Notation I F b := (is_measure_integral mu (real_total_integrand F) b%:E).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).

Theorem menne_3_4_finite_lp_square_moment (p mass : R) (F : X -> R) :
  2 <= p -> 0 < mass -> mu setT=mass%:E ->
  L p F -> (forall x, 0 <= F x) ->
  exists b, I (fun x => (F x)^+2) b /\ 0 <= b /\
    Num.sqrt b <= real_power mass (2^-1-p^-1)*N p F.
Proof.
move=> hp hMass hE hF hF0.
have hTwo : (1:R) < 2 := ltr1n R 2.
have hp0 : 0 < p := lt_le_trans (ltr0n R 2) hp.
have hP := @nonnegative_total_lp_power_integral R X mu hm p F hF hF0.
have hPower : I (fun x => real_power (F x) p) (real_power (N p F) p).
  apply: (measure_integral_graph_equivalent _ hP)=> x z.
  by rewrite real_total_integrand_graph /extended_positive_power.
have hN0 : 0 <= N p F :=
  @function_seminorm_nonnegative R X _ _ (@finite_total_scalar_lp_norm_laws R X mu hm p%:E) _ hF.
case: (eqVneq p 2)=> hP2.
- subst p.
  have hE2 : I (fun x => (F x)^+2) ((N 2 F)^+2).
    rewrite -(@real_power_natural_exponent R (N 2 F) 2%N hN0).
    apply: (measure_integral_graph_equivalent _ hPower)=> x z.
    by rewrite !real_total_integrand_graph real_power_natural_exponent.
  exists ((N 2 F)^+2); split; first exact hE2.
  by rewrite sqr_ge0 sqrtr_sqr (ger0_norm hN0) subrr real_power_zero_exponent mul1r lexx.
have hPgt : 2 < p by rewrite lt_neqAle eq_sym hP2 hp.
pose q := p/2.
have hq : 1 < q by rewrite /q ltr_pdivlMr ?ltr0n // mul1r.
have hqPos : 0 < q := lt_trans ltr01 hq.
pose S x := (F x)^+2.
have hSQ := @measurable_norm_positive_power R X R^o NS hNS mu hm 2 (total_scalar_function F)
  (ltr0n R 2) hF.2.1.
have hSm : is_measure_measurable_function mu (real_total_integrand S).
  apply: (measurable_function_graph_equivalent _ hSQ)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  have e : real_power `|F x| 2 = S x by rewrite ger0_norm ?hF0 // real_power_natural_exponent.
  split.
  - move=> [y [hy hz]]; change (F x=y) in hy.
    by move: hz; rewrite -hy e.
  by move=> hz; exists (F x); rewrite e.
have hSM := @real_total_scalar_measurable R X mu hm S
  (@real_total_measurability_projection R X mu hm S hSm).
have hSq : I (fun x => real_power `|S x| q) (real_power (N p F) p).
  apply: (measure_integral_graph_equivalent _ hPower)=> x z.
  by rewrite !real_total_integrand_graph /q /S ger0_norm ?sqr_ge0 // real_power_square_half.
have [hSlp hSN] := @gt_scalar_lp_of_power R X mu hm q S _ (ltW hq)
  (real_power_nonnegative _ _) hSM hSq.
have hInvQ : 0 < q^-1 by rewrite invr_gt0.
have ePQ : p*q^-1 = 2.
  by rewrite /q invfM invrK mulrA mulfV ?gt_eqF // mul1r.
rewrite real_power_positive_iterate // ePQ (real_power_natural_exponent 2%N hN0) in hSN.
have [b [hb hB]] := @gt_7_5_finite_mass_lone_bound R X mu hm q hq mass S (ltW hMass) hE hSlp.
have eS : (fun x : X => `|S x|) = S by apply: funext=> x; rewrite ger0_norm ?sqr_ge0.
rewrite eS in hb.
have hb0 : 0 <= b.
  have h := @total_integral_nonnegative R X mu _ _ hm (fun x => sqr_ge0 (F x)) hb.
  by move: h; rewrite lee_fin.
exists b; split; first exact hb.
split; first exact hb0.
rewrite hSN (ger0_norm hb0) in hB.
have hR : 0 <= real_power mass (2^-1-p^-1)*N p F :=
  mulr_ge0 (real_power_nonnegative _ _) hN0.
rewrite -(ler_sqr (sqrtr_ge0 _) hR) (sqr_sqrtr hb0) exprMn.
apply: le_trans hB _.
have e : (real_power mass (2^-1-p^-1))^+2 = real_power mass ((finite_conjugate_exponent q)^-1).
  have e2 : (2:R)^-1+2^-1 = 1.
    apply: (mulfI (lt0r_neq0 (ltr0n R 2))).
    by rewrite mulrDr !mulfV ?pnatr_eq0 // mulr1.
  have hE0 : (finite_conjugate_exponent q)^-1 = 1-q^-1.
    rewrite /finite_conjugate_exponent invfM invrK mulrBr mulVf ?gt_eqF // mulr1.
    by [].
  have eQ : q^-1 = 2 * p^-1 by rewrite /q invfM invrK mulrC.
  rewrite expr2 -(@real_power_add_exponents_positive R mass _ _ hMass) hE0 eQ.
  congr (real_power mass _).
  have eh : (2^-1-p^-1)+(2^-1-p^-1)=((2:R)^-1+2^-1)-2 * p^-1 by ring.
  by rewrite eh e2.
by rewrite e lexx.
Qed.
End InteriorLpQuadraticBound.
