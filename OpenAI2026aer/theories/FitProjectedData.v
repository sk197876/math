(** OpenAI (2026), Lemma 7.1. The two projected equations and their errors *)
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
  FitProjectedFlux FitProjectedModes FitFieldPrices.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitProjectedData.
Variables (R : realType) (m l : nat).
Local Notation C := (ComplexScalars.C R).
Local Notation L := {ffun 'I_m -> int}.
Local Notation coeff := (L -> C).
Local Notation Q := ((m+2)%:Z).
Local Notation W := (@aer_fit_wiener R m).
Local Notation Adm := (@aer_fit_admits R m).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation V := (@aer_fit_function R m).
Local Notation sub a b := (fun k => a k-b k).
Local Notation J := [the finType of 'I_l].
Variable F : @aer_fit_fields R m l.
Local Notation u := (aer_fit_field_mass F).
Local Notation U := (aer_fit_field_height F).
Local Notation D := (aer_fit_field_horizontal F).
Local Notation Y := (aer_fit_field_vertical F).
Local Notation A := (aer_fit_field_normal F).
Local Notation T := (aer_fit_field_tensor F).
Variables (Z : 'I_l -> 'I_l -> 'I_m -> coeff) (G : 'I_l -> 'I_m -> coeff)
  (Y0 : 'I_m -> 'I_m -> coeff) (z : coeff).
Local Notation defect := (@aer_fit_flux_defect R m J Z G D A).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation div u := (fun k => \sum_(i<m) d i (u i) k).
Local Notation eqn := (@aer_fit_equal R m).
Local Notation bal := (@aer_fit_balance R m J Z).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation t := (-Q-1).


(** Source for [aer_fit_projected_data]: blueprint eq:ce:moment.
    The mass and the first moment satisfy two equations
    at the same negative order. Their errors have different
    orders in the amplitude. *)
Record aer_fit_projected_data (a C0 : R) : Prop := {
  aer_fit_mass_bound : W (-Q) u C0;
  aer_fit_height_bound : forall r, W (-Q) (U r) (C0*a);
  aer_fit_metric_bound : forall i j,
    W (-Q) (sub (mul (Y0 i j) u) (D i j)) (C0*a);
  aer_fit_normal_component : forall r i, W t (A r i) (C0*a);
  aer_fit_moment_error : forall r i j,
    W (-Q) (sub (mul (Y0 i j) (U r)) (T r i j)) (C0*a^+2);
  aer_fit_quadratic_error : forall r, W (-Q-2) (defect r) (C0*a^+2);
  aer_fit_mass_flux : forall i, eqn t z (div (D i)) zero;
  aer_fit_tensor_flux_local : forall r i, eqn t z (div (T r i)) (A r i);
  aer_fit_normal_divergence : forall r, eqn (-Q-2) z (bal A r) (defect r)
}.

Variables (L0 P0 B0 M mass scale a : R).
Local Notation size c := ((2^+m*2)*(2*c)).
Local Notation price := (@aer_fit_field_price R m L0 P0 B0 M).
Local Notation first := ((B0+1)*a*mass).
Local Notation second := (B0*a^+2*mass).

(** Source for [aer_fit_projected_data_bound]: blueprint eq:ce:moment.
    Normalise the bounds on the restricted bundle by the
    mass of a base ball at the working scale. *)
Theorem aer_fit_projected_data_bound :
  0 <= mass -> 0 <= scale -> 0 <= a -> scale*mass <= M ->
  W (-Q) u (size (scale*mass)) ->
  (forall r, W (-Q) (U r) (size (scale*a*mass))) ->
  (forall i j, W (-Q) (sub (mul (Y0 i j) u) (D i j)) (size (scale*first))) ->
  (forall r i, W (-Q) (A r i) (size (scale*L0*first))) ->
  (forall r i j, W (-Q) (sub (mul (Y0 i j) (U r)) (T r i j))
    (size (a*scale*first))) ->
  (forall r, W (-Q) (defect r) (size (scale*P0*second))) ->
  (forall i, eqn t z (div (D i)) zero) ->
  (forall r i, eqn t z (div (T r i)) (A r i)) ->
  (forall r, eqn (-Q-2) z (bal A r) (defect r)) ->
  aer_fit_projected_data a price.
Proof.
move=> mp sp ap cap mass0 height metric normal tensor quad hor moment eq0.
have [base dis inv nr [ten qq]] :=
  @aer_fit_field_prices R m L0 P0 B0 M mass scale a mp sp ap cap.
have one : t <= -Q by rewrite lerBlDr lerDl ler01.
have two : -Q-2 <= -Q by rewrite lerBlDr lerDl ler0n.
constructor=> //.
- exact (aer_fit_wiener_order (le_refl _) base mass0).
- by move=> r; exact (aer_fit_wiener_order (le_refl _) dis (height r)).
- by move=> i j; exact (aer_fit_wiener_order (le_refl _) inv (metric i j)).
- by move=> r i; exact (aer_fit_wiener_order one nr (normal r i)).
- by move=> r i j; exact (aer_fit_wiener_order (le_refl _) ten (tensor r i j)).
by move=> r; exact (aer_fit_wiener_order two qq (quad r)).
Qed.
End FitProjectedData.
