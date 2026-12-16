(** OpenAI (2026), Lemma 8.1. The signed integrals for the two frequency multipliers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor InwardCompactBounds InwardChartTrace InwardChartBounds
  InwardPoint InwardChartRadius InwardMultiplier InwardGradient InwardRank InwardDecomposition
  InwardCollarDepth InwardCutoffProfile MeanCutoff RadialKernel RadialWeights
  ScalarHorizontal BaseDistance VariationContinuity ChartLocal InwardDual BundleCut ScalarWeight InwardThinSource
  InwardScales InwardContinuous MassExcess MassLinear.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP.
From Federer Require Import RealMetricBackground NormHigherCurveDerivativeUP.
From Federer Require Import HomOperatorNorm HomNormBound.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext EuclideanClosedSupportTubeNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPartition.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho).
Variable r : R.
Hypotheses (rp : 0 < r) (far : forall y, S y -> ~ W y -> r^+2 <= s y).
Local Notation line := (real_line_metric R).
Local Notation ball := [set x : E | N x^+2 < r^+2].
Local Notation test := (@aer_inward_continuous R Y S s r).
Variables (f df : R -> R) (M0 : R).
Hypothesis profile : aer_inward_profile f df M0.
Variables (p : nat) (h a : R).
Hypotheses (p3 : (3 <= p)%N) (an : 0 <= a).
Variables (nu Ha : set Y -> \bar R) (q : R).
Local Notation mass := (aer_mass_excess S nu Ha q).
Local Notation dual := (@aer_inward_bulk_bound R Y S s r nu Ha q).
Local Notation unit g := (aer_inward_unit r (fun x => g (psi x))).
Local Notation thin y := (aer_inward_thin p r h f (s y)).
Local Notation bulk := (fun y => a*r^+2*aer_inward_bulk p r h f (s y)).
Local Notation full y := (r^+2*(a*aer_phi p r (s y))).


(** Source for [aer_inward_bulk_unit]: blueprint eq:in:bulkvariation.
    Apply the weighted variation to a multiplier bounded by one
    on the open ball. On the complement the bulk weight vanishes. *)
Theorem aer_inward_bulk_unit (B1 : R) :
  dual bulk B1 -> forall g : Y -> R, unit g ->
  exists A1, mass (fun y => bulk y*g y) A1 /\ `|A1| <= B1.
Proof.
move=> var g admissible.
have cg := @aer_inward_multiplier_continuous R m n S W A phi psi chart U s rho u dist
  normal r far g admissible.
have cb := @aer_inward_bulk_continuous R m n S W A phi psi chart U s rho u dist
  normal r rp far f df M0 profile p h p3.
have cw := aer_inward_continuous_scale (c:=a*r^+2) cb.
have wn y (sy : S y) : 0 <= bulk y.
  have sn := aer_inward_base_nonnegative dist far sy.
  have span := aer_mean_range (aer_inward_profile_cut profile).
  have bn := (andP (@aer_inward_split_bounds R p r h f span _ sn).2).1.
  exact (mulr_ge0 (mulr_ge0 an (sqr_ge0 _)) bn).
have cap y (sy : S y) (nz : bulk y <> 0) : `|g y| <= 1.
  have inside : s y < r^+2.
    rewrite ltNge; apply/negP=> hi; apply: nz.
    have pp := leq_trans (erefl true : (1 <= 3)%N) p3.
    by rewrite /aer_inward_bulk /aer_inward_thin (aer_phi_outside pp rp hi)
      mulr0 subrr mulr0.
  exact (@aer_inward_multiplier_size R m n S W A phi psi chart U s rho u dist normal r
    far g admissible y sy inside).
have [A1 [ai le]] := aer_inward_bulk_multiplier var ler01 cw cg wn cap.
by rewrite mul1r in le; exists A1.
Qed.

Variables B1 B2 : R.
Hypotheses (bulk0 : dual bulk B1)
  (thin0 : forall g : Y -> R, unit g ->
    exists A1, mass (fun y => a*r^+2*(g y*thin y)) A1 /\ `|A1| <= B2).

(** Source for [aer_inward_unit_parts]: blueprint eq:in:collarestimates.
    The two signed integrals use the same radial partition and
    constants for the whole unit class. *)
Theorem aer_inward_unit_parts (g : Y -> R) :
  unit g -> exists u0 v0,
    [ /\ mass (fun y => bulk y*g y) u0, `|u0| <= B1,
      mass (fun y => (full y-bulk y)*g y) v0 & `|v0| <= B2 ].
Proof.
move=> test0.
have [u0 [ui ul]] := aer_inward_bulk_unit bulk0 test0.
have [v0 [vi vl]] := @thin0 g test0.
exists u0,v0; split=> //.
by rewrite (@aer_inward_mass_partition R Y p r h a f g s).
Qed.

Hypotheses (mn : is_measure nu) (mh : is_measure Ha).

(** Source for [aer_inward_frequency_parts]: blueprint eq:in:collarestimates.
    In both pieces recover a second multiplier from the bound
    on its normalisation. *)
Theorem aer_inward_frequency_parts (g : Y -> R) (D : R) :
  0 < D -> unit (fun y => g y/D) ->
  exists a0 b0 a1 b1,
    [ /\ mass bulk a0 /\ `|a0| <= B1,
      mass (fun y => full y-bulk y) b0 /\ `|b0| <= B2,
      mass (fun y => bulk y*g y) a1 /\ `|a1| <= D*B1 &
      mass (fun y => (full y-bulk y)*g y) b1 /\ `|b1| <= D*B2 ].
Proof.
move=> dp normalised.
have [a2 [b2 [ai al bi bl]]] := @aer_inward_unit_parts (fun _ => 1)
  (@aer_inward_unit_one R m r rp).
have [a3 [b3 [au av bu bv]]] := @aer_inward_unit_parts (fun y => g y/D) normalised.
have [a0 [a1 [a0i a0l a1i a1l]]] := @aer_inward_mass_pair R Y S nu Ha q mn mh
  bulk g D B1 dp (ex_intro _ a2 (conj ai al)) (ex_intro _ a3 (conj au av)).
have [b0 [b1 [b0i b0l b1i b1l]]] := @aer_inward_mass_pair R Y S nu Ha q mn mh
  (fun y => full y-bulk y) g D B2 dp (ex_intro _ b2 (conj bi bl)) (ex_intro _ b3 (conj bu bv)).
by exists a0,b0,a1,b1.
Qed.
End InwardPartition.
