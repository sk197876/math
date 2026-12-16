(** OpenAI (2026), Lemma 7.1. The projected data from the stationary equations *)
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
  FitProjectedFlux FitProjectedModes FitFieldPrices FitFieldBounds FitFieldDefect FitProjectedData.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRawProjected.
Variables (R : realType) (m l : nat).
Local Notation C := (ComplexScalars.C R).
Local Notation L := {ffun 'I_m -> int}.
Local Notation coeff := (L -> C).
Variable X : metricType R.
Variables (mu : set X -> \bar R) (h : X -> inner_metric_space (@euclidean_inner_productP R m)).
Variables (w : X -> C) (v : 'I_l -> X -> C) (H : 'I_m -> 'I_m -> X -> C)
  (B S : 'I_l -> 'I_m -> X -> C).
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation integrated := (@aer_fit_integrated R m X action h).
Local Notation ct := (@aer_fit_complex_field R X).
Local Notation N := (@complex_modulus R).
Local Notation Q := ((m+2)%:Z).
Local Notation W := (@aer_fit_wiener R m).
Local Notation Adm := (@aer_fit_admits R m).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation V := (@aer_fit_function R m).
Local Notation sub a b := (fun k => a k-b k).
Local Notation J := [the finType of 'I_l].
Local Notation modes := (@aer_fit_frequencies R m X action h).
Local Notation fields := (@aer_fit_fields R m l).
Variable F : fields.
Hypothesis integ : @aer_fit_integrated_fields R m l X mu h w v H B S F.
Local Notation u := (aer_fit_field_mass F).
Local Notation U := (aer_fit_field_height F).
Local Notation D := (aer_fit_field_horizontal F).
Local Notation Y := (aer_fit_field_vertical F).
Local Notation A := (aer_fit_field_normal F).
Local Notation T := (aer_fit_field_tensor F).
Variable carrier : set X.
Variable mass : R.
Hypotheses (hm : is_measure mu) (total : mu setT = mass%:E)
  (full : measure_almost_everywhere mu carrier).
Local Notation dom := (@aer_fit_dominated R X mu carrier).
Local Notation cost c := ((2^+m*2)*(2*c)).
Local Notation lin := (@aer_fit_measure_linear R X mu hm).
Local Notation bound := (@aer_fit_dominated_modes R X mu carrier hm m h full).
Local Notation norm c := (fun x => N (c x)).
Variables (Z : 'I_l -> 'I_l -> 'I_m -> coeff) (G : 'I_l -> 'I_m -> coeff).
Local Notation defect := (@aer_fit_flux_defect R m J Z G D A).
Local Notation weight := (@aer_fit_defect_weight R m X h J Z G H S).
Local Notation H0 := (fun i j x => w x*H i j x).
Local Notation B0 := (fun r j x => w x*B r j x).
Local Notation S0 := (fun r j x => w x*S r j x).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation div u := (fun k => \sum_(i<m) d i (u i) k).
Local Notation eqn := (@aer_fit_equal R m).
Local Notation bal := (@aer_fit_balance R m J Z).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation t := (-Q-1).
Hypothesis gc : forall r j, Adm (Q+1+1) (G r j).
Variables (Y0 : 'I_m -> 'I_m -> coeff) (z : coeff).
Hypotheses (smooth : forall r b i, Adm Q (Z r b i))
  (metric : forall i j, Adm Q (Y0 i j)) (cut : Adm (Q+1) z).
Variables (f : X -> R) (L0 P0 B0 M scale a : R).
Local Notation price := (@aer_fit_field_price R m L0 P0 B0 M).
Local Notation first := ((B0+1)*a*mass).
Local Notation second := (B0*a^+2*mass).


(** Source for [aer_fit_raw_projected]: blueprint eq:ce:moment.
    The two divergence identities use the same local tests.
    The two error estimates use the same energy bound. *)
Theorem aer_fit_raw_projected :
  0 <= mass -> 0 <= scale -> 0 <= a -> scale*mass <= M -> 0 <= L0 -> 0 <= P0 ->
  (forall x, carrier x -> N (w x) <= scale) ->
  (forall r x, carrier x -> N (v r x) <= a) ->
  dom f first -> dom (fun x => (f x)^+2) second ->
  (forall i j x, carrier x -> N (w x)*N (V (Y0 i j) (h x)-H i j x) <= scale*f x) ->
  (forall r i x, carrier x -> N (w x)*N (S r i x) <= scale*L0*f x) ->
  (forall r x, carrier x -> N (w x)*N (weight r x) <= scale*P0*(f x)^+2) ->
  (forall r j x, S r j x = B r j x-(\sum_(i<m) V (G r i) (h x)*H i j x)) ->
  (forall i, eqn t z (div (D i)) zero) ->
  (forall r, eqn t z (div (Y r)) zero) ->
  (forall r i, eqn t z (div (T r i)) (A r i)) ->
  @aer_fit_projected_data R m l F Z G Y0 z a price.
Proof.
move=> mp sp ap cap lp pp wc vc e1 e2 gap normal quad expr hor ver moment.
have [base dis] := @aer_fit_field_sizes R m l X mu h w v H B S F integ
  carrier mass hm total full scale a wc vc.
have inv := @aer_fit_field_metric_error R m l X mu h w v H B S F integ
  carrier hm full f scale first sp e1 Y0 metric gap.
have nr := @aer_fit_field_normal_size R m l X mu h w v H B S F integ
  carrier hm full f scale first sp e1 L0 lp normal.
have tensor := @aer_fit_field_tensor_error R m l X mu h w v H B S F integ
  carrier hm full f scale a first sp ap vc e1 Y0 metric gap.
have qq r := @aer_fit_field_quadratic R m l X mu h w v H B S F integ
  carrier hm full Z G gc r f (scale*P0) second (smooth r) (mulr_ge0 sp pp) e2 (quad r).
have dc r : Adm (-Q) (defect r) by eexists; exact (qq r).
have local := @aer_fit_field_identity R m l X mu h w v H B S F integ
  hm Z G gc z expr cut dc hor ver.
exact (@aer_fit_projected_data_bound R m l F Z G Y0 z L0 P0 B0 M mass scale a
  mp sp ap cap base dis inv nr tensor qq hor moment local).
Qed.
End FitRawProjected.
