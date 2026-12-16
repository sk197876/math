(** OpenAI (2026), Proposition 4.3. The volume
    constants for comparing two majorities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RadonCompactScalarIntegral CompactSupportFunctionUP.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities RealNormUP NormMetric InnerNormTopologyAdapters
  NormClassZeroTopology NormDifferentialUP NormClassOneUP NormRegularity
  HilbertFormCompactness MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP
  MeasureScaleIntegral MeasureRestriction MeasurePushforward RestrictedIntegralIdentity
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  NormCoordinateSystemUP TensorUP Hom MeasureSubsetIntegral RealMetricBackground
  RealSubsetIntegralGraph.
From OpenAI2026aer Require Import BaseDilation DilationBall CoordinateGradient MassVariation
  VariationOpen ScalarSelection ScalarScale RealIntegrals CompactCoordinates.
From OpenAI2026aer Require Import TotalVariation VariationTest.

From Federer Require Import NormMetricScaleContinuity.
From OpenAI2026aer Require Import InwardSignedWeight SeparationDilation SelectionBounds DilationMetric DilationChart.

From Federer Require Import EuclideanHomOperator HausdorffMeasure EuclideanBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationPatchVolume.
Variables (R : realType) (n m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation N := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variables (a : T) (s : R).
Hypothesis sp : 0 < s.
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Local Notation NB := (inner_norm hB).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation vol := (@euclidean_unit_ball_volume R m).
Variables (S W : set X) (A Z K : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T) (A0 L0 : R).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential NB N W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential N NB A psi z (M0 z))
  (ow : open W) (ka : K `<=` A) (inside : F @` Z `<=` K)
  (bounds : aer_base_metric_bounds A M0 K s A0 L0)
  (sl : s <= L0) (ap : 0 < A0).
Local Notation patch x v := ((fun y => psi (F y)) @` (B x v)).
Local Notation h := (s^+m*(A0^-1*vol)).
Local Notation H := (s^+m*(A0*vol)).

(** Source for [aer_separation_patch_volume]: blueprint
    eq:ct:majority-overlap. Volume is measured on the
    physical surface even when the centre and the radius
    are specified in the rescaled parameters. *)
Lemma aer_separation_patch_volume (x : Y) (v : R) :
  0 < v -> v <= 1 -> C x (4*v) `<=` Z ->
  ((h*v^+m)%:E <= Ha (patch x v) <= (H*v^+m)%:E)%E.
Proof.
move=> vp v1 sub.
have room : C (F x) (4*(s*v)) `<=` K.
  rewrite mulrCA -(@aer_separation_dilation_closed R m a s sp x (4*v)).
  by move=> _ [y hy <-]; apply: inside; exists y=> //; exact (sub _ hy).
have small : s*v <= s by rewrite -[s in _ <= s]mulr1 (ler_pM2l sp).
have sys := aer_dilation_selection_chart (mulr_gt0 sp vp) chart cm dc dm ow ka bounds
  small sl room.
have area := aer_patch_volume_bounds sys ap.
rewrite -image_comp (@aer_separation_dilation_open R m a s sp x v).
rewrite exprMn [(_*vol)*(_*_)]mulrA [(_*vol)*(_*_)]mulrA in area.
by rewrite [s^+m*(A0^-1*vol)]mulrC [s^+m*(A0*vol)]mulrC.
Qed.

(** Source for [aer_separation_patch_overlap]: blueprint
    eq:ct:majority-overlap. In comparing the two constants
    the volume factor cancels. *)
Lemma aer_separation_patch_overlap delta :
  2*(A0*vol)*4^+m*delta < A0^-1*vol ->
  2*H*4^+m*delta < h.
Proof.
move=> le.
have cmp := ltr_pM2l (exprn_gt0 m sp).
have eqn : 2*H*4^+m*delta = s^+m*(2*(A0*vol)*4^+m*delta) by ring.
by rewrite eqn cmp.
Qed.
End SeparationPatchVolume.
