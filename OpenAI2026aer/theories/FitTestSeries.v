(** OpenAI (2026), Lemma 7.1. Fourier representation of the test after rescaling *)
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
From OpenAI2026aer Require Import FitCharacter FitFejer FitSamples FitRecovery FitRefinement FitMesh FitCycle FitCycleSum FitPhaseRemainder FitAverage FitAverageAction FitCycleDerivative FitAverageDerivative FitAverageMode FitLaplacian FitPeak FitAveragePowers FitTestLayers FitTangent FitAverageUnique.

Section FitTestSeries.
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


(** Source for [aer_fit_test_modes]: blueprint eq:ce:inverse.
    Take the Fourier coefficients of a real test, with enough
    derivatives to pay for summation over the full lattice. *)
Lemma aer_fit_test_modes f d A s :
  0 <= A -> s < pi/2 -> jet setT f d.+1 1 A ->
  (forall x, s < NO x -> f x = 0) ->
  exists a, W (-Q+d%:Z) a ((2^+m*2)*((m%:R+1)^+d*A)) /\
    forall k, limit (moment (series f) k) (a k).
Proof.
move=> ap room fc off.
have [u [zero caps lips cut rem]] := @aer_fit_test_layers R m f d A s ap fc off.
pose g i j x := emb (u i j x).
apply: (@aer_fit_test_coefficients R m (series f) g d A ap).
- move=> x; rewrite complex_modulus_real; exact (aer_glued_jet_value fc I).
- move=> x y; rewrite -rmorphB complex_modulus_real.
  exact (@aer_fit_test_distance R m f d A ap fc x y).
- by move=> i; apply: funext=> x; rewrite /g zero.
- move=> i j jd x; by rewrite /g complex_modulus_real; exact (caps i j jd x).
- move=> i j jd x y; by rewrite /g -rmorphB complex_modulus_real; exact (lips i j jd x y).
- move=> i j jd x far.
  have sx := lt_le_trans room (le_trans far (@euclidean_coordinate_norm_bound R m i x)).
  by rewrite /g (cut i _ (ltnW jd) _ sx) rmorph0.
move=> i j jd x h _ hp _.
rewrite /g -rmorphM -!rmorphB complex_modulus_real.
exact (rem i j jd x h (ltW hp)).
Qed.

(** Source for [aer_fit_test_series]: blueprint eq:ce:inverse.
    A test supported in the interior is represented by a series
    whose Wiener norm depends only on the jet bound and the orders.
    The equality holds throughout the open period cube. *)
Theorem aer_fit_test_series f d A s :
  (m+4 <= d)%N -> 0 <= A -> s < pi/2 -> jet setT f d.+1 1 A ->
  (forall x, s < NO x -> f x = 0) ->
  exists a, W (-Q+d%:Z) a ((2^+m*2)*((m%:R+1)^+d*A)) /\
    forall x, cube x -> V a x = emb (f x).
Proof.
move=> high ap room reg off.
have [a [ac coef]] := aer_fit_test_modes ap room reg off.
have low : 2 <= -Q+d%:Z by rewrite -lerBlDl opprK addrC -PoszD lez_nat -addnA.
have tp := le_trans (ler0n _ _) low.
have two := aer_fit_wiener_order low (le_refl _) ac.
pose B := (2^+m*2)*((m%:R+1)^+d*A).
have bp : 0 <= B := aer_fit_wiener_nonnegative ac.
exists a; split=> // x cx.
have bound y (_ : cube y) : N (emb (f y)) <= A.
  rewrite complex_modulus_real; exact (aer_glued_jet_value reg I).
apply: (@aer_fit_average_reconstruction R m (series f) A a _ _ x
  cx ap bound tp ac coef)=> e ep.
have step0 : 0 < A+5*B+1 by lra.
pose r := Num.min 1 (e/(A+5*B+1)).
have rp : 0 < r by rewrite /r lt_min ltr01 divr_gt0.
have [b [bpos near]] := @aer_fit_coordinate_step R m r rp.
exists b; split=> // y cy close.
have close0 := near _ _ close.
rewrite /r le_min in close0; have [one small] := andP close0.
have small0 : NO (x-y) <= 1 by rewrite -[(x-y)]opprB inner_normN.
have left := @aer_fit_test_distance R m f d A ap reg x y.
have right := @aer_fit_value_lipschitz R m a B y (x-y) two small0.
rewrite [y+_]addrC subrK in right.
rewrite -rmorphB complex_modulus_real.
apply: le_trans (lerD left right) _.
rewrite -[x-y]opprB inner_normN.
rewrite ler_pdivlMr // in small.
have size := inner_norm_nonnegative ip (y-x).
apply: le_trans _ small.
rewrite mulrDr mulr1 mulrDr [NO _*A]mulrC [NO _*(5*B)]mulrCA mulrA.
by rewrite lerDl.
Qed.
End FitTestSeries.
