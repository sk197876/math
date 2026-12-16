(** OpenAI (2026), Lemma 7.1. Testing a weak displacement estimate in the physical coordinates *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormOperatorNormUP.
From OpenAI2026aer Require Import OperatorCalculus GluedJet GluedJetEvaluation FitLayer FitLayerTaylor FitLayerSupport.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric
  FiniteCoordinates GrassmannAbbreviations HilbertFormCompactness.
From Federer Require Import InnerConvex InnerNormDifferential NormConvexHullDiameter
  NormDifferentialSubtraction NormDifferentialConvexBound.
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitCircleWeight FitGrid.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric FiniteCoordinates RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitPhase FitSumExistence FitSum FitSynthesis
  FitTensor FitProductLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitCycle FitCycleSum FitPhaseRemainder FitAverage FitAverageAction FitCycleDerivative FitAverageDerivative FitAverageMode FitLaplacian FitPeak FitAveragePowers FitTestLayers FitTangent FitAverageUnique FitTestSeries FitTestRescale FitPatchData FitAction FitTestAction.

Section FitTestPhysical.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation G := (@aer_fit_grid m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation W1 := (@aer_fit_circle_weight R).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_phase R).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation abs := (@aer_fit_absolute R _ CR N).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mode := (fun (k : int) (x : R) => P (k%:~R*x)).
Local Notation circle a := (@aer_fit_synthesis R _ R a mode).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation phase := (@aer_fit_character R m).
Local Notation sample := (@aer_fit_sample R).
Local Notation F0 n := {ffun 'I_m -> 'I_n}.

Local Notation len := (pi+pi).
Local Notation node := (@aer_fit_node R m).
Local Notation cube := (@aer_fit_cube R m).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation pp := (real_trigonometry_pi_positive basic).

Local Notation refine := (@aer_fit_refine m).
Local Notation mass n := ((n%:R:C)^+m).
Local Notation vol n := ((n%:R:R)^+m).
Local Notation avg := (@aer_fit_mesh R m).
Local Notation basis := (@coordinate_basis R m).
Local Notation step n := (len/n%:R).
Local Notation cycle := (@aer_fit_cycle m).
Local Notation shifted n i x := (x+step n *: basis i).
Local Notation moment f k := (fun x => f x*phase (-k) x).
Local Notation frequency i k := (ii*emb (nu k i)).
Local Notation scale n := (emb (step n)).
Local Notation limit := (@aer_fit_average R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation Q := ((m+2)%:Z).
Local Notation ab := (fun z : R^o => `|z|).
Local Notation ga := (scalar_absolute_value_norm R).
Local Notation gE := (inner_norm_real_norm ip).
Local Notation jet := (@aer_glued_jet R E R^o NO ab gE ga).
Local Notation V := (@aer_fit_function R m).
Local Notation series f := (fun x => emb (f x)).
Local Notation q := ((m+2)%N).
Local Notation d := ((q+q)%N).
Local Notation test := (@aer_fit_test R m d.+1).
Variable D : R.
Local Notation price := ((2^+m*2)*((m%:R+1)^+d*D^+d.+1)).


(** Source for [aer_fit_physical_test]: blueprint eq:ce:moment.
    Place the ball of the test in the interior half of the period
    cube. The resulting coefficient bound is uniform over the tests. *)
Theorem aer_fit_physical_test u :
  1 <= D -> 74/D < pi/2 -> test u ->
  exists a, W Q a price /\
    forall x, cube x -> V a x = emb (u (D *: x)).
Proof.
move=> large room [uc support].
have dp := lt_le_trans ltr01 large.
have reg := @aer_fit_test_rescale R E R^o NO ab gE ga u d.+1 D large uc.
have off x (far : 74/D < NO x) : u (D *: x) = 0.
  apply: support; rewrite inner_normZ (ger0_norm (ltW dp)) mulrC -ler_pdivrMr //.
  exact (ltW far).
have high : (m+4 <= d)%N.
  rewrite -addnA leq_add2l.
  exact (leq_add (leqnn 2) (leq_addl m 2)).
have [a [ac val]] := @aer_fit_test_series R m (fun x => u (D *: x))
  d (D^+d.+1) (74/D) high (ltW (exprn_gt0 _ dp)) room reg off.
rewrite (PoszD q q) addKr in ac.
by exists a.
Qed.

(** Source for [aer_fit_physical_estimate]: blueprint eq:ce:moment.
    Apply the negative order bound to the Fourier coefficients
    of the weighted displacement, then undo the horizontal scaling. *)
Theorem aer_fit_physical_estimate (X : Type) (A : (X -> C) -> C -> Prop)
    (h : X -> E) f a M B u y :
  1 <= D -> 74/D < pi/2 -> test u ->
  aer_fit_linear_action A -> 0 <= M -> aer_fit_control A f M ->
  aer_fit_frequencies A h f a -> W (-Q) a B ->
  (forall z, f z != 0 -> cube (h z)) ->
  A (fun z => emb (u (D *: h z))*f z) y -> N y <= price*B.
Proof.
move=> large room uc lin mp bound freq ac off test0.
have [b [bc val]] := aer_fit_physical_test large room uc.
have high : `|-Q| <= Q by rewrite normrN ger0_norm.
exact (@aer_fit_action_real R m X A h lin (fun x => u (D *: x))
  f a b M price (-Q) Q B y mp bound freq (le_refl _) high bc ac val off test0).
Qed.
End FitTestPhysical.
