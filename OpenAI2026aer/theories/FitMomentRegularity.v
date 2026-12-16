(** OpenAI (2026), Lemma 7.1. Continuity of the corrected weights on the bundle *)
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
From Federer Require Import TensorUP Hom Bilinear InnerNormTopologyAdapters InnerNormedTopology
  HomInner HomSpaceTopology NormClassZeroTopology FiniteNormEquivalence EuclideanHomOperator
  FiniteCoordinates MetricSubsetBackground InnerCartesianContinuousMaps CurrentEuclideanLinearSmooth
  TopologicalProductMaps BorelProductMaps EuclideanRectangularAdjoint.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardProjectionContinuity AllardImageVarifoldMaps.
From OpenAI2026aer Require Import ProjectionMass FrameContinuity FitStationaryCoordinates
  FitGraphDisplacement FitFields.
From OpenAI2026aer Require Import FitBundleFields.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Local Lemma fit_moment_weight_continuous (R : realType) (X : metricType R)
    (u v : R) (f g : X -> real_line_metric R) :
  continuous f -> continuous g ->
  continuous ((fun z => u*f z*(v*g z)) : X -> real_line_metric R).
Proof.
move=> cf cg x.
have ck (a : R) : {for x, continuous ((fun _ => a) : X -> real_line_metric R)}
  by exact: cvg_cst.
have left := @continuousM R X (fun _ => u) f x (ck u) (cf x).
have right := @continuousM R X (fun _ => v) g x (ck v) (cg x).
exact (@continuousM R X (fun z => u*f z) (fun z => v*g z) x left right).
Qed.

Section FitMomentRegularity.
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
Local Notation ct := (@aer_fit_complex_field R L).
Local Notation line := (real_line_metric R).

Local Notation re := (@ComplexScalars.re R).
Local Notation val0 := (@aer_fit_function R m).
Local Notation Q := ((m+2)%:Z).
Local Notation W := (@aer_fit_wiener R m).
Local Notation diff x := (q (x-a)-f (p (x-a))).
Variables (z0 : {ffun 'I_m -> int} -> C) (A scale : R).
Hypotheses (cf : norm_class (GN m) (GN l) setT f 1%N) (zc : W Q z0 A).


(** Source for [aer_fit_moment_regular]: blueprint eq:ce:moment.
    Continuity on the original bundle permits changing
    the modulation after the restriction has been made. *)
Theorem aer_fit_moment_regular r :
  ct (fun x => emb (scale*re (val0 z0 (h x))*(s^-1 *: diff (pos x)) r)).
Proof.
have cv := @aer_fit_displacement_class R n m p a 0 1 setT openT l q 0 f cf.
have cv0 := @aer_fit_bundle_value R m l U l _ (norm_class_continuous cv).
have cv1 : continuous (fun x : L => (diff (pos x) : X l)).
  have same0 : (fun x : L => @aer_fit_displacement R n m p a 0 1 l q 0 f (pos x)) =
      (fun x : L => diff (pos x)).
    by apply: funext=> z; rewrite /aer_fit_displacement invr1 !scale1r !subr0.
  by rewrite same0 in cv0.
have ch := @aer_fit_bundle_base R m l U p a y s.
have cm := (@aer_fit_complex_mode_continuous R L m h ch z0 A zc).1.
have same : (fun z : L => scale*re (val0 z0 (h z))*(s^-1 *: diff (pos z)) r) =
    (fun z : L => scale*re (val0 z0 (h z))*(s^-1*diff (pos z) r)).
  by apply: funext=> z; rewrite ffunE.
apply: aer_fit_field_scalar; rewrite same.
have coord : continuous ((fun z : L => diff (pos z) r) : L -> line).
  exact (fun x => continuous_comp (cv1 x) (@euclidean_coordinate_continuous R l r _)).
exact (@fit_moment_weight_continuous R L scale s^-1 (fun z => re (val0 z0 (h z)))
  (fun z => diff (pos z) r) cm coord).
Qed.
End FitMomentRegularity.
