(** Calderón–Zygmund (1952), Chapter I. Integration by parts
    and commutation of derivatives in the square integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PartialProducts.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Variables (f g u v : V -> R) (i j : 'I_m) (s : R).

(** Source for [cz_smooth_derivative]: blueprint eq:weak:L2.
    Extract the differential field of a smooth scalar function. *)
Lemma cz_smooth_derivative (k : V -> R) :
  smooth k -> exists D, forall x, diff k x (D x).
Proof.
move=> sk.
have [D cd] := (@norm_class_firstP R V R^o N abs hN hR (fun _ => True) k).1 (sk 1%N).
exists D=> x; exact (@norm_class_one_differential R V R^o N abs _ _ _ cd x I).
Qed.

(** Source for [cz_partial_product]: blueprint eq:weak:L2.
    Differentiate a product of scalar functions. *)
Lemma cz_partial_product :
  smooth f -> smooth g -> cz_partial i f u -> cz_partial i g v ->
  cz_partial i (fun x => f x*g x) (fun x => u x*g x+f x*v x).
Proof.
move=> sf sg du dv.
have [D df] := cz_smooth_derivative sf.
have [F dg] := cz_smooth_derivative sg.
rewrite -(cz_partial_value df du) -(cz_partial_value dg dv)=> x.
have d := norm_differential_scalar_product hN hR (df x) (dg x).
exact (norm_differential_partial hN hR d i).
Qed.

(** Source for [cz_partial_parts]: blueprint eq:weak:L2.
    The product vanishes outside the support of the first factor. *)
Lemma cz_partial_parts :
  smooth f -> smooth g -> cz_supported s f ->
  cz_partial i f u -> cz_partial i g v ->
  int (fun x => u x*g x+f x*v x) 0.
Proof.
move=> sf sg off du dv.
have cls := @norm_class_scalar_product R V R^o N abs hN hR (fun _ => True)
  f g 1%N (sf 1%N) (sg 1%N).
have zero : cz_supported s (fun x => f x*g x).
  by move=> x far; rewrite (off x far) mul0r.
exact (cz_partial_integral_zero cls zero (cz_partial_product sf sg du dv)).
Qed.

(** Source for [cz_partial_commute]: blueprint eq:weak:L2.
    Apply symmetry of the second differential, Federer 3.1.11,
    to the two coordinate directions. *)
Lemma cz_partial_commute (a b : V -> R) :
  smooth f -> smooth u -> smooth v ->
  cz_partial i f u -> cz_partial j f v ->
  cz_partial j u a -> cz_partial i v b -> a = b.
Proof.
move=> sf su sv du dv da db.
have [D df] := cz_smooth_derivative sf.
have [U gu] := cz_smooth_derivative su.
have [W gv] := cz_smooth_derivative sv.
rewrite -(cz_partial_value gu da) -(cz_partial_value gv db).
rewrite -(cz_partial_value df du) in gu.
rewrite -(cz_partial_value df dv) in gv.
apply: funext=> x.
exact (@elliptic_mixed_directionals_commute R V R^o N abs hN hR f D df (sf 2%N)
  x (e i) (e j) (U x) (W x) (gu x) (gv x)).
Qed.

End PartialProducts.
