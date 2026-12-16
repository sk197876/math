(** OpenAI (2026), Lemma 7.1. Estimates for the projections using the first power of the tilt *)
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
  FitSecondOrder FitAbsorb FitLocality FitEqual FitBalance FitIntegratedArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitFieldBounds.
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
Variables (f : X -> R) (M a E : R).
Hypotheses (mp : 0 <= M) (ap : 0 <= a)
  (wc : forall x, carrier x -> N (w x) <= M)
  (vc : forall r x, carrier x -> N (v r x) <= a)
  (energy : dom f E).


(** Source for [aer_fit_field_sizes]: blueprint eq:ce:moment.
    The displacement contributes a factor equal to the
    amplitude of the height bound. *)
Lemma aer_fit_field_sizes :
  W (-Q) u (cost (M*mass)) /\ forall r, W (-Q) (U r) (cost (M*a*mass)).
Proof.
have each c : dom (fun _ => c) (c*mass)
  := @aer_fit_dominated_constant R X mu carrier hm mass total c.
split.
- apply: (@bound w u _ (aer_fit_integrated_frequencies (aer_fit_mass_integrated integ))).
  exact (aer_fit_dominated_order (each M) wc).
move=> r.
apply: (@bound _ _ _ (aer_fit_integrated_frequencies (aer_fit_height_integrated integ r))).
apply: (aer_fit_dominated_order (each (M*a)))=> x cx.
rewrite complex_modulus_mul.
exact (ler_pM (complex_modulus_ge0 _) (complex_modulus_ge0 _) (@wc x cx) (@vc r x cx)).
Qed.

(** Source for [aer_fit_field_normal_size]: blueprint eq:ce:moment.
    Integrate the gap between the moving plane and the
    tangent plane of the comparison graph. *)
Lemma aer_fit_field_normal_size L0 :
  0 <= L0 -> (forall r i x, carrier x -> N (w x)*N (S r i x) <= M*L0*f x) ->
  forall r i, W (-Q) (A r i) (cost (M*L0*E)).
Proof.
move=> lp point r i.
apply: (@bound _ _ _ (aer_fit_integrated_frequencies (aer_fit_normal_integrated integ r i))).
apply: (aer_fit_dominated_product hm (mulr_ge0 mp lp) energy)=> x cx.
by rewrite complex_modulus_mul; exact (point r i x cx).
Qed.

Variable G : 'I_m -> 'I_m -> coeff.
Hypotheses (gc : forall i j, Adm Q (G i j))
  (gap : forall i j x, carrier x -> N (w x)*N (V (G i j) (h x)-H i j x) <= M*f x).

(** Source for [aer_fit_field_metric_error]: blueprint eq:ce:moment.
    Replace the horizontal block by the inverse graph metric
    inside the integral. *)
Lemma aer_fit_field_metric_error i j :
  W (-Q) (sub (mul (G i j) u) (D i j)) (cost (M*E)).
Proof.
have fg := aer_fit_frequency_integrand (aer_fit_mass_integrated integ) (gc i j).
have fh := aer_fit_integrated_frequencies (aer_fit_horizontal_integrated integ i j).
apply: (@bound _ _ _ (aer_fit_frequency_subtract lin fg fh)).
apply: (aer_fit_dominated_product hm mp energy)=> x cx.
by rewrite mulrC -mulrBr complex_modulus_mul; exact (@gap i j x cx).
Qed.

(** Source for [aer_fit_field_tensor_error]: blueprint eq:ce:moment.
    For the first moment the same replacement has a
    quadratic error in the height amplitude. *)
Theorem aer_fit_field_tensor_error r i j :
  W (-Q) (sub (mul (G i j) (U r)) (T r i j)) (cost (a*M*E)).
Proof.
have fg := aer_fit_frequency_integrand (aer_fit_height_integrated integ r) (gc i j).
have fh := aer_fit_integrated_frequencies (aer_fit_tensor_integrated integ r i j).
apply: (@bound _ _ _ (aer_fit_frequency_subtract lin fg fh)).
apply: (aer_fit_dominated_product hm (mulr_ge0 ap mp) energy)=> x cx.
have same (g u0 w0 h0 : C) : g*(w0*u0)-w0*(u0*h0) = u0*(w0*(g-h0)) by ring.
rewrite same !complex_modulus_mul -mulrA.
exact (ler_pM (complex_modulus_ge0 _) (mulr_ge0 (complex_modulus_ge0 _)
  (complex_modulus_ge0 _)) (@vc r x cx) (@gap i j x cx)).
Qed.
End FitFieldBounds.
