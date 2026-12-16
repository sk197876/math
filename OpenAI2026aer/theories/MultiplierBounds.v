(** OpenAI (2026), Lemma 2.7. Estimate the field and the
    horizontal derivative separately in physical units. *)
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
From OpenAI2026aer Require Import ChartCoordinates ChartTrace.

From OpenAI2026aer Require Import CoordinateTest.

From Federer Require Import InnerNormInequalities NormDifferentialLocal NormDifferentialDirectional.
From CalderonZygmund1952 Require Import CompactPartial.
From OpenAI2026aer Require Import PotentialProfile ScalarFrame TestDirection.

From Federer Require Import HomSpaceTopology.
From Allard Require Import AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import TangentTensor VariationContinuity ScalarColumnBound.

From Federer Require Import EuclideanClosedBallCompact MetricClosedBalls.
From CalderonZygmund1952 Require Import PartialProducts.
From OpenAI2026aer Require Import ScalarHorizontal CoordinateGradient FieldLocalisation ChartLocal.

From OpenAI2026aer Require Import ScalarField ChartPullback ScalarTrace
  ScalarMetric ScalarFactors MultiplierField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultiplierBounds.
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
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation a := (fun x => J (M x)).
Local Notation outer := [set x : X | N x < 4].
Local Notation e := (@coordinate_basis R m).
Variables (s H0 : R) (p : E -> R) (u : 'I_m -> E -> R).
Hypothesis test : aer_bounded_test p u s H0.
Variable i : 'I_m.
Local Notation col := (aer_scalar_column M i).
Local Notation Y0 := (fun x => p x *: e i).
Local Notation g := (@aer_coordinate_test R m n phi M Y0).

Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Local Notation opV := (@euclidean_operator_norm R n n).
Local Notation G0 := (@aer_horizontal_test R n m S).
Hypotheses (ow : open W) (oa : outer `<=` A) (small : s < 4).
Local Notation K := (@metric_closed_ball R X 0 s).
Local Notation K0 := (psi @` K).
Local Notation Tan y := (norm_tangent_cone NV S y).
Variable Q : set X.
Hypotheses (qa : Q `<=` A) (oq : outer `<=` Q).
Local Notation D0 := (psi @` Q).
Local Notation b := (fun x => u i x / a x).
Local Notation lifted := (aer_chart_lift phi psi Q (fun x => b x)).
Variables (c r L A0 : R).
Hypotheses (cp : 0 < c) (rp : 0 < r) (rl : r <= L) (ap : 0 < A0)
  (metric : aer_scalar_chart_bounds A M c r L)
  (density : forall x, outer x -> A0^-1 <= c * a x <= A0)
  (inv : forall x, outer x -> `|(a x)^-1| <= c*A0).
Local Notation factor := (aer_scalar_column_factor A0 L).
Local Notation big := (((m%:R+1)*(c*factor)+c*A0)*H0).
Local Notation len := (c*r*(A0*L)*H0).

(** Source for [aer_multiplier_bounds]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The bound for the coordinate
    field contains r whereas the bounds for its tangential
    derivative and its divergence do not. *)
Theorem aer_multiplier_bounds :
  exists (v : V -> V) (D : V -> Hom V V),
    [ /\ is_norm_class_one_field NV NV setT v D,
      forall y, S y -> ~ K0 y -> v y = 0,
      forall y, S y -> Tan y (v y),
      forall y, K0 y ->
        [ /\ NV (v y) <= big, opV (G0 D y) <= big, NV (v y) <= len &
          `|IP (D y) (tau y)| <= big ] &
      forall y, S y -> IP (D y) (tau y) = lifted y ].
Proof.
have size := aer_scalar_frame_estimate chart cm dc dm cp rp rl ap metric density.
have ln := le_trans (ltW rp) rl.
have fn := mulr_ge0 (ltW cp) (aer_scalar_column_factor_bound ap ln).2.2.
have data := aer_multiplier_field chart cm dc dm fn size test i surface ow oa small qa oq.
destruct data as [v [D [dv off tang bd [val trc]]]].
exists v,D; split=> //.
move=> y ky; have [v0 d0] := bd y ky.
have hn := aer_test_constant test.
have le : (m%:R+1)*(c*factor)*H0 <= big.
  by apply: (ler_wpM2r hn); rewrite lerDl (mulr_ge0 (ltW cp) (ltW ap)).
split; [exact (le_trans v0 le) | exact (le_trans d0 le) | | ].
- move: ky=> [x kx <-].
  have ux := @aer_scalar_test_inside R m s small x kx.
  have hi := (aer_scalar_column_length chart dc dm cp rp rl ap metric density
    i (@oa x ux) ux).1.
  rewrite (val x kx) (inner_normZ hB _ (col x)) mulrC.
  exact (ler_pM (inner_norm_nonnegative hB _) (normr_ge0 _) hi (aer_test_bound test x)).
move: ky=> [x kx <-].
have ux := @aer_scalar_test_inside R m s small x kx.
have sy := (norm_coordinate_backward_membership chart (@oa x ux)).1.
have dy : D0 (psi x) by exists x=> //; exact (@oq x ux).
rewrite (trc _ sy) (aer_chart_lift_on phi _ dy)
  (norm_coordinate_cancel chart (@oa x ux)) normrM mulrC.
apply: (le_trans (ler_pM (normr_ge0 _) (normr_ge0 _) (@inv x ux) (aer_partial_bound test i x))).
apply: (ler_wpM2r hn); rewrite lerDr.
exact (mulr_ge0 (addr_ge0 (ler0n R m) ler01) fn).
Qed.
End MultiplierBounds.
