(** OpenAI (2026), Lemma 7.1. The projected equations on the restricted bundle *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import MeanCutoff MeanPrimitive RadiusSquare.
From Federer Require Import InnerNormTopologyAdapters.

From Federer Require Import MetricSubsetBackground FiniteCoordinates HomInner
  HomInnerCoordinates SmoothCompactSet EuclideanClosedSupportTubeNorm NormRegularityBilinear
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits LatticeL1ApproximationLaws.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialTranslation
  AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import HeightClassOneStationarity.
From OpenAI2026aer Require Import StationaryTests WeightedStationarity ProjectionMass MassLinear.
From Federer Require Import MeasureIntegralAlmostEquality MeasureRestriction RestrictedIntegralIdentity
  MeasureSubsetIntegral MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  NormRegularityLocal NormClassOneRestriction NormLinearDomainLaws NormOpenDomainLaws.
From Allard Require Import AllardRadialSmoothLocalisation.

From OpenAI2026aer Require Import FitStationaryCut.
From Federer Require Import NormFiniteLinearBound.
From OpenAI2026aer Require Import FitStationaryScalar.
From OpenAI2026aer Require Import FitStationaryCoordinates.
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitSmooth FitEvaluation FitLeibniz.
From OpenAI2026aer Require Import FitScalarMode FitMeasure FitStationaryBase.
From OpenAI2026aer Require Import FitStationaryComplex FitMonomial FitModulationDerivative
  FitAction FitIntegratedSeries FitWeakDivergence FitEqual.
From OpenAI2026aer Require Import FitStationaryFlux FitWeightLocal.
From Federer Require Import EuclideanRectangularAdjoint EuclideanHomOperator.
From OpenAI2026aer Require Import FitFields FitGraphDisplacement FitStationaryWeight
  FitBlockCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitBundleBalance.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation e d := (@coordinate_basis R d).
Local Notation HN d s := (inner_metric_space (hom_inner_productP (IP d) (IP s)
  (@coordinate_basisP R d))).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set (X n).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation proj z := (set_val (inc z).2 : Hom (E n) (E n)).
Variables (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation u d := (j (e m d)).
Variables (a : E n) (y : E m) (b : E l) (s : R).
Variables (f : E m -> E l) (F : E m -> Hom (E m) (E l)).
Local Notation h := (fun z : L => (s^-1 *: (p (pos z-a)-y) : X m)).
Local Notation delta := (@aer_fit_displacement R n m p a y s l q b f).
Local Notation row := (@aer_fit_normal_row R n m p a y s l q F).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation line := (real_line_metric R).
Local Notation v := (fun r (z : L) => emb (delta (pos z) r)).
Local Notation H := (fun i j (z : L) => emb (p (proj z (u j)) i)).
Local Notation B := (fun r j (z : L) => emb (q (proj z (u j)) r)).
Local Notation S := (fun r j (z : L) => emb (row (pos z) (proj z (u j)) r)).
Variables (V : set L -> \bar R) (O D K : set (X n)).
Local Notation cut := (pos @^-1` D).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Hypotheses (ou : open U) (var : allard_local_varifold V) (stationary : var0)
  (ow : open O) (wg : O `<=` D) (gu : D `<=` U)
  (mg : measure_measurable V cut) (ck : compact K) (kw : K `<=` O).
Local Notation arg x := (s^-1 *: (p (x-a)-y)).
Hypothesis sp : 0 < s.
Local Notation Q := ((m+2)%:Z).
Local Notation Z := (@aer_fit_function R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation norm := (@aer_fit_wiener R m).
Local Notation eqn := (@aer_fit_equal R m (-Q-1)).
Local Notation div u := (fun k => \sum_(t<m) d t (u t) k).
Variables (z : {ffun 'I_m -> int} -> C) (B0 : R).
Hypotheses (zc : norm (Q+1+1) z B0)
  (off : forall x, measure_support mu x -> D x -> ~ K x ->
    Z z (arg x) = 0 /\ forall t, Z (d t z) (arg x) = 0).
Variables (scale : C) (weight : L -> C).
Hypothesis plateau : forall x, weight x != scale ->
  Z z (h x) = 0 /\ forall t, Z (d t z) (h x) = 0.
Local Notation bundle := (measure_restrict V cut).
Variable data : @aer_fit_fields R m l.
Hypothesis integ : @aer_fit_integrated_fields R m l L bundle h weight v H B S data.
Local Notation D0 := (aer_fit_field_horizontal data).
Local Notation Y0 := (aer_fit_field_vertical data).
Local Notation A0 := (aer_fit_field_normal data).
Local Notation T0 := (aer_fit_field_tensor data).


(** Source for [aer_fit_bundle_horizontal]: blueprint eq:ce:moment.
    Symmetry turns the column from the horizontal variation
    into a row. *)
Lemma aer_fit_bundle_horizontal t k x :
  emb (p (proj x (u t)) k) = H t k x.
Proof.
have eqn := congr1 (fun M : 'M[R]_m => M t k)
  (@aer_fit_horizontal_symmetry R m l p (inc x).2).
by rewrite /= !mxE in eqn; rewrite eqn.
Qed.

(** Source for [aer_fit_bundle_flux]: blueprint eq:ce:moment.
    Both blocks have zero divergence where the cut-off is
    constant. *)
Theorem aer_fit_bundle_flux :
  (forall t, eqn z (div (D0 t)) (fun _ => 0)) /\
  (forall r, eqn z (div (Y0 r)) (fun _ => 0)).
Proof.
have flux := @aer_fit_weighted_flux R n m U V O D K ou var stationary
  ow wg gu mg ck kw p a y s sp z B0 zc off scale weight plateau.
split.
- move=> t; apply: (flux (u t) (D0 t))=> k.
  have same : (fun x : L => weight x*emb (p (proj x (u t)) k)) =
      (fun x => weight x*H t k x) by apply: funext=> x; rewrite aer_fit_bundle_horizontal.
  by rewrite same; exact (aer_fit_horizontal_integrated integ t k).
move=> r; apply: (flux (i (e l r)) (Y0 r))=> k.
have same x : emb (p (proj x (i (e l r))) k) = B r k x
  by rewrite (@aer_fit_mixed_symmetry R m l p q (inc x).2 r k) mxE.
have val : (fun x : L => weight x*emb (p (proj x (i (e l r))) k)) =
    (fun x => weight x*B r k x) by apply: funext=> x; rewrite same.
by rewrite val; exact (aer_fit_vertical_integrated integ r k).
Qed.

(** Source for [aer_fit_bundle_moment]: blueprint eq:ce:moment.
    The displacement in each horizontal variation yields
    the weak divergence of the corresponding first moment. *)
Theorem aer_fit_bundle_moment :
  norm_class (GN m) (GN l) setT f 1%N ->
  (forall x, has_norm_differential (N m) (N l) setT f x (F x)) ->
  forall r t, eqn z (div (T0 r t)) (A0 r t).
Proof.
move=> cf df r t.
have [cv dv] := @aer_fit_displacement_coordinate R n m p a y s O ow l q b f F cf df r.
apply: (@aer_fit_weighted_moment R n m U V O D K ou var stationary
  ow wg gu mg ck kw p a y s sp z B0 zc off scale weight plateau (u t)
  (fun x => delta x r) (fun x => hom_comp (@aer_fit_row R l r) (row x))
  (T0 r t) (A0 r t) cv dv).
- move=> k.
  have same : (fun x : L => weight x*(v r x*emb (p (proj x (u t)) k))) =
      (fun x => weight x*(v r x*H t k x))
    by apply: funext=> x; rewrite aer_fit_bundle_horizontal.
  by rewrite same; exact (aer_fit_tensor_integrated integ r t k).
exact (aer_fit_normal_integrated integ r t).
Qed.
End FitBundleBalance.
