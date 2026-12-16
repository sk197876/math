(** OpenAI (2026), Lemma 7.1. The projections and the first moments of the restricted measure *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitFields.
Variables (R : realType) (m l : nat).
Local Notation C := (ComplexScalars.C R).
Local Notation L := {ffun 'I_m -> int}.
Local Notation coeff := (L -> C).


(** Source for [aer_fit_fields]: blueprint eq:ce:moment.
    The two blocks of the projection have a horizontal column.
    The normal block is the vertical block less the slope
    applied to the horizontal block. *)
Record aer_fit_fields := AerFitFields {
  aer_fit_field_mass : coeff;
  aer_fit_field_height : 'I_l -> coeff;
  aer_fit_field_horizontal : 'I_m -> 'I_m -> coeff;
  aer_fit_field_vertical : 'I_l -> 'I_m -> coeff;
  aer_fit_field_normal : 'I_l -> 'I_m -> coeff;
  aer_fit_field_tensor : 'I_l -> 'I_m -> 'I_m -> coeff
}.

Variable X : metricType R.
Variables (mu : set X -> \bar R) (h : X -> inner_metric_space (@euclidean_inner_productP R m)).
Variables (w : X -> C) (v : 'I_l -> X -> C) (H : 'I_m -> 'I_m -> X -> C)
  (B S : 'I_l -> 'I_m -> X -> C).
Local Notation action := (@aer_fit_measure_action R X mu).
Local Notation integrated := (@aer_fit_integrated R m X action h).
Local Notation ct := (@aer_fit_complex_field R X).

(** Source for [aer_fit_integrated_fields]: blueprint eq:ce:moment.
    Use one cut-off for all the weights. This allows one
    to subtract the projections before estimating the error. *)
Record aer_fit_integrated_fields (F : aer_fit_fields) : Prop := {
  aer_fit_mass_integrated : integrated w (aer_fit_field_mass F);
  aer_fit_height_integrated : forall r,
    integrated (fun x => w x*v r x) (aer_fit_field_height F r);
  aer_fit_horizontal_integrated : forall i j,
    integrated (fun x => w x*H i j x) (aer_fit_field_horizontal F i j);
  aer_fit_vertical_integrated : forall r j,
    integrated (fun x => w x*B r j x) (aer_fit_field_vertical F r j);
  aer_fit_normal_integrated : forall r j,
    integrated (fun x => w x*S r j x) (aer_fit_field_normal F r j);
  aer_fit_tensor_integrated : forall r i j,
    integrated (fun x => w x*(v r x*H i j x)) (aer_fit_field_tensor F r i j)
}.

(** Source for [aer_fit_select_fields]: blueprint eq:ce:moment.
    On a compact carrier every continuous weight has finite
    variation and hence gives the requisite sequence. *)
Theorem aer_fit_select_fields mass K :
  continuous h -> is_measure mu -> is_radon_measure mu -> mu setT = mass%:E ->
  compact K -> mu (~` K) = 0%E -> ct w -> (forall r, ct (v r)) ->
  (forall i j, ct (H i j)) -> (forall r j, ct (B r j)) ->
  (forall r j, ct (S r j)) -> exists F, aer_fit_integrated_fields F.
Proof.
move=> ch hm hr total ck carried cw cv cH cB cS.
have available (f : X -> C) : exists a, ct f -> integrated f a.
  case: (pselect (ct f))=> cf; last by exists (fun _ => 0)=> contra; exfalso; exact (cf contra).
  have [a [_ af]] := @aer_fit_integrated_measure R X m h ch mu mass K
    hm hr total ck carried f cf.
  by exists a.
have [pick ok] := choice available.
exists (AerFitFields (pick w)
  (fun r => pick (fun x => w x*v r x))
  (fun i j => pick (fun x => w x*H i j x))
  (fun r j => pick (fun x => w x*B r j x))
  (fun r j => pick (fun x => w x*S r j x))
  (fun r i j => pick (fun x => w x*(v r x*H i j x)))).
constructor.
- exact (ok _ cw).
- by move=> r; apply: ok; exact (aer_fit_field_product cw (cv r)).
- by move=> i j; apply: ok; exact (aer_fit_field_product cw (cH i j)).
- by move=> r j; apply: ok; exact (aer_fit_field_product cw (cB r j)).
- by move=> r j; apply: ok; exact (aer_fit_field_product cw (cS r j)).
move=> r i j; apply: ok.
exact (aer_fit_field_product cw (aer_fit_field_product (cv r) (cH i j))).
Qed.
End FitFields.
