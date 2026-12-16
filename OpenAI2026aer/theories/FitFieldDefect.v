(** OpenAI (2026), Lemma 7.1. The normal divergence of the projected fields *)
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

Section FitFieldDefect.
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
Hypotheses (hm : is_measure mu)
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


(** Source for [aer_fit_field_slope]: blueprint eq:ce:moment.
    One derivative is needed for the product rule and one
    for the divergence of a row. *)
Lemma aer_fit_field_slope r j : Adm (Q+1) (G r j).
Proof.
have [M mc] := gc r j; exists M.
have le : Q+1 <= Q+1+1 by rewrite lerDl ler01.
exact (aer_fit_wiener_order le (le_refl _) mc).
Qed.

(** Source for [aer_fit_field_defect_modes]: blueprint eq:ce:moment.
    The scalar cut-off factors out of the two contractions. *)
Lemma aer_fit_field_defect_modes r :
  (forall l i, Adm Q (Z r l i)) ->
  modes (fun x => w x*weight r x) (defect r).
Proof.
move=> zc.
have fg := @aer_fit_defect_modes R m X action h lin J Z G D A H0 S0
  (aer_fit_horizontal_integrated integ) (aer_fit_normal_integrated integ)
  aer_fit_field_slope r zc.
move: fg; congr (modes _ _).
apply: funext=> x; rewrite /weight /aer_fit_defect_weight mulrBr.
congr (_-_).
- rewrite mulr_sumr; apply: eq_bigr=> b _; rewrite mulr_sumr.
  by apply: eq_bigr=> i _; rewrite mulrCA.
rewrite mulr_sumr; apply: eq_bigr=> i _; rewrite mulr_sumr.
by apply: eq_bigr=> j _; rewrite mulrCA.
Qed.

(** Source for [aer_fit_field_quadratic]: blueprint eq:ce:moment.
    A pointwise quadratic estimate therefore gives a
    quadratic bound at negative order. *)
Theorem aer_fit_field_quadratic r (f : X -> R) b M :
  (forall l i, Adm Q (Z r l i)) -> 0 <= b -> dom (fun x => (f x)^+2) M ->
  (forall x, carrier x -> N (w x)*N (weight r x) <= b*(f x)^+2) ->
  W (-Q) (defect r) (cost (b*M)).
Proof.
move=> zc bp energy point.
apply: (@bound _ _ _ (aer_fit_field_defect_modes zc)).
apply: (aer_fit_dominated_product hm bp energy)=> x cx.
by rewrite complex_modulus_mul; exact (point x cx).
Qed.

(** Source for [aer_fit_field_identity]: blueprint eq:ce:moment.
    Subtract the slope times the horizontal equations from
    the vertical equations. The remaining term is precisely
    the contraction estimated above. *)
Theorem aer_fit_field_identity z :
  (forall r j x, S r j x = B r j x-(\sum_(i<m) V (G r i) (h x)*H i j x)) ->
  Adm (Q+1) z -> (forall r, Adm (-Q) (defect r)) ->
  (forall i, eqn t z (div (D i)) zero) ->
  (forall r, eqn t z (div (Y r)) zero) ->
  forall r, eqn (-Q-2) z (bal A r) (defect r).
Proof.
move=> expr zc dc hor ver r.
have raw b j x : S0 b j x = B0 b j x-(\sum_(i<m) V (G b i) (h x)*H0 i j x).
  rewrite expr mulrBr mulr_sumr; congr (_-_).
  by apply: eq_bigr=> i _; rewrite mulrCA.
have normal := @aer_fit_projected_normal R m X action h lin
  (@aer_fit_measure_unique R X mu) J G D Y A H0 B0 S0
  (aer_fit_horizontal_integrated integ) (aer_fit_vertical_integrated integ)
  (aer_fit_normal_integrated integ) aer_fit_field_slope raw.
have step : `|t| = Q+1.
  by rewrite -opprD normrN ger0_norm //.
have ac b i : Adm (`|t|+1) (G b i) by rewrite step; exact: gc.
have hc i j : Adm (t+1) (D i j).
  rewrite subrK; exact (aer_fit_horizontal_integrated integ i j).1.
have zc1 : Adm `|t| z by rewrite step.
have low b : Adm t (defect b).
  have [M mb] := dc b; exists M.
  have le : t <= -Q by rewrite lerBlDr lerDl ler01.
  exact (aer_fit_wiener_order le (le_refl _) mb).
have le : -Q-2 <= t by rewrite lerD2l lerN2.
apply: (aer_fit_equal_order le).
exact (@aer_fit_flux_equation R m J Z G D Y A t ac hc normal z zc1 low hor ver r).
Qed.
End FitFieldDefect.
