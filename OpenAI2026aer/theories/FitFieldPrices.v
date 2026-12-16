(** OpenAI (2026), Lemma 7.1. A uniform bound for the projected data *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitPhase FitAction RealIntegrals FitCurve FitMeasure.
From Federer Require Import ComplexScalarCoordinateBounds MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws.
From Federer Require Import GrassmannAbbreviations RealMetricBackground CompactCarriedContinuousIntegral RadonMeasureUP.
From Federer Require Import EuclideanInnerProduct InnerMetric InnerNorm EuclideanCoordinateTopology
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness.
From OpenAI2026aer Require Import BundleCut FitContinuousAction FitIntegratedSeries FitSmooth
  FitEvaluation FitScalarMode FitIntegratedMeasure.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic StieltjesDistributionFunction.
From OpenAI2026aer Require Import FitDominated FitEnergyDominated FitFields
  FitLaplacian FitAlgebraLaws FitIteration FitAssociative FitLeibniz FitCommuting
  FitSecondOrder FitAbsorb FitLocality FitEqual FitBalance FitIntegratedArithmetic
  FitProjectedFlux FitProjectedModes.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitFieldPrices.
Variables (R : realType) (m l : nat).
Local Notation C := (ComplexScalars.C R).
Local Notation L := {ffun 'I_m -> int}.
Local Notation coeff := (L -> C).
Variables (L0 P0 B0 M : R).
Local Notation ceiling := (Num.max (Num.max 1 (B0+1))
  (Num.max (L0*(B0+1)) (P0*B0))).
Local Notation price := ((2^+m*2)*2:R).


(** Source for [aer_fit_field_price]: blueprint eq:ce:moment.
    The same bound will be used at every physical scale.
    Its four factors inside the maximum correspond to mass,
    metric error, normal component and quadratic error. *)
Definition aer_fit_field_price := price*M*ceiling.
Local Notation cost := aer_fit_field_price.

Variables (mass scale a : R).
Hypotheses (mp : 0 <= mass) (sp : 0 <= scale) (ap : 0 <= a)
  (cap : scale*mass <= M).
Local Notation size c := ((2^+m*2)*(2*c)).

(** Source for [aer_fit_field_price_bound]: blueprint eq:ce:moment.
    Only the normalised mass enters the estimate. *)
Lemma aer_fit_field_price_bound u b :
  0 <= b -> u <= ceiling ->
  size (scale*mass*u*b) <= cost*b.
Proof.
move=> bp cap0.
have pp : 0 <= price := mulr_ge0 (mulr_ge0 (exprn_ge0 m (ler0n R 2))
  (ler0n R 2)) (ler0n R 2).
have pos : 0 <= ceiling by rewrite !le_max ler01.
have le : scale*mass*u <= M*ceiling.
  exact (le_trans (ler_wpM2l (mulr_ge0 sp mp) cap0) (ler_wpM2r pos cap)).
have hi := ler_wpM2l pp (ler_wpM2r bp le).
by rewrite /cost -!mulrA; rewrite -!mulrA in hi.
Qed.

(** Source for [aer_fit_field_prices]: blueprint eq:ce:moment.
    Give the bounds before taking the maximum. The height
    does not enter the mass bound and enters twice in the
    final two bounds. *)
Theorem aer_fit_field_prices :
  [ /\ size (scale*mass) <= cost,
    size (scale*a*mass) <= cost*a,
    size (scale*((B0+1)*a*mass)) <= cost*a,
    size (scale*L0*((B0+1)*a*mass)) <= cost*a &
    size (a*scale*((B0+1)*a*mass)) <= cost*a^+2 /\
    size (scale*P0*(B0*a^+2*mass)) <= cost*a^+2 ].
Proof.
have unit : 1 <= ceiling by rewrite !le_max lexx.
have first : B0+1 <= ceiling by rewrite !le_max lexx orbT.
have second : L0*(B0+1) <= ceiling by rewrite !le_max lexx orbT.
have third : P0*B0 <= ceiling by rewrite !le_max lexx !orbT.
split.
- have le := aer_fit_field_price_bound ler01 unit.
  by rewrite !mulr1 in le.
- have le := aer_fit_field_price_bound ap unit.
  by rewrite mulr1 in le; rewrite [scale*a*_]mulrAC.
- have le := aer_fit_field_price_bound ap first.
  have eq : scale*((B0+1)*a*mass) = scale*mass*(B0+1)*a by ring.
  by rewrite eq.
- have le := aer_fit_field_price_bound ap second.
  have eq : scale*L0*((B0+1)*a*mass) = scale*mass*(L0*(B0+1))*a by ring.
  by rewrite eq.
split.
- have le := aer_fit_field_price_bound (sqr_ge0 a) first.
  have eq : a*scale*((B0+1)*a*mass) = scale*mass*(B0+1)*a^+2 by ring.
  by rewrite eq.
have le := aer_fit_field_price_bound (sqr_ge0 a) third.
have eq : scale*P0*(B0*a^+2*mass) = scale*mass*(P0*B0)*a^+2 by ring.
by rewrite eq.
Qed.
End FitFieldPrices.
