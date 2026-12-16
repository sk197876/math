(** OpenAI (2026), Lemma 7.1. Continuity of the weights on the Grassmann bundle *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitBundleFields.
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
Local Notation v := (fun r (z : L) => emb (delta (pos z) r)).
Local Notation H := (fun i j (z : L) => emb (p (proj z (u j)) i)).
Local Notation B := (fun r j (z : L) => emb (q (proj z (u j)) r)).
Local Notation S := (fun r j (z : L) => emb (row (pos z) (proj z (u j)) r)).


(** Source for [aer_fit_bundle_value]: blueprint eq:ce:moment.
    A field of class zero is continuous for the inner metrics. *)
Lemma aer_fit_bundle_value d (g : E n -> E d) :
  norm_class_zero (N n) (N d) setT g ->
  continuous (fun z : L => (g (pos z) : X d)).
Proof.
move=> cg z A ha.
have val := (@inner_real_norm_same_nbhs R (E d) _ (IP d) (g (pos z)) A).1 ha.
have pre := @norm_class_zero_continuous_at R (E n) (E d) (N n) (N d)
  (GN n) (GN d) setT g (pos z) cg I _ val.
exact (@aer_position_continuous R n m U z _
  ((@inner_real_norm_same_nbhs R (E n) _ (IP n) (pos z) _).2 pre)).
Qed.

(** Source for [aer_fit_bundle_base]: blueprint eq:ce:moment.
    The rescaled base coordinate is defined on the whole
    ambient space. *)
Lemma aer_fit_bundle_base : continuous h.
Proof.
have [cg _] := @aer_fit_coordinates_class R n m p a y s setT openT.
exact (aer_fit_bundle_value (norm_class_continuous cg)).
Qed.

(** Source for [aer_fit_bundle_project]: blueprint eq:ce:moment.
    Evaluation of a linear map is continuous in the
    Hilbert–Schmidt norm. *)
Lemma aer_fit_bundle_project d (P : Hom (E n) (E d)) k :
  continuous (fun z : L => (P (proj z (u k)) : X d)).
Proof.
have ct0 : continuous (fun z : L => (proj z : HN n n)).
  have ce : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
  move=> z A ha.
  have pj := @metric_subset_inclusion_continuous R (HN n n) _ (inc z).2 A ha.
  have pl := @grassmann_bundle_plane_continuous R n m (inc z) _ pj.
  exact (ce z _ pl).
have c0 : continuous (fun _ : L => (u k : X n)) :=
  @cst_continuous L (X n) (u k).
have point := @continuous_function_composition L ((HN n n)*(X n))%type (X n)
  (fun z => ((proj z : HN n n), (u k : X n)))
  (fun t => (t.1 : Hom (E n) (E n)) t.2)
  (topological_pair_continuous ct0 c0)
  (@hom_evaluation_continuous R (E n) (E n) _ _ (IP n) (IP n) n _ (@coordinate_basisP R n)).
have cp := @inner_bounded_linear_continuous R (E n) (E d) _ _ (IP n) (IP d) P
  (@current_euclidean_linear_bounded R n d P).
by move=> z; exact (continuous_comp (point z) (cp _)).
Qed.

Hypotheses (cf : norm_class (GN m) (GN l) setT f 1%N)
  (cF : norm_class_zero (N m) (ON m l) setT F).

(** Source for [aer_fit_bundle_row]: blueprint eq:ce:moment.
    The normal component uses the slope at the rescaled
    base point. *)
Lemma aer_fit_bundle_row k :
  continuous (fun z : L => (row (pos z) (proj z (u k)) : X l)).
Proof.
have cc : continuous (fun z : L => (F (h z) : HN m l)).
  move=> z.
  exact (continuous_comp (@aer_fit_bundle_base z)
    (@aer_frame_continuous_at R m m l setT F (h z) cF I)).
have slope := @continuous_function_composition L ((HN m l)*(X m))%type (X l)
  (fun z => ((F (h z) : HN m l), (p (proj z (u k)) : X m)))
  (fun t => (t.1 : Hom (E m) (E l)) t.2)
  (topological_pair_continuous cc (@aer_fit_bundle_project m p k))
  (@hom_evaluation_continuous R (E m) (E l) _ _ (IP m) (IP l) m _ (@coordinate_basisP R m)).
exact (inner_metric_continuousB (@aer_fit_bundle_project l q k) slope).
Qed.

(** Source for [aer_fit_bundle_fields]: blueprint eq:ce:moment.
    Take coordinates of all four vector fields and integrate
    with a common scalar weight. *)
Theorem aer_fit_bundle_fields (mu : set L -> \bar R) w mass K :
  is_measure mu -> is_radon_measure mu -> mu setT = mass%:E ->
  compact K -> mu (~` K) = 0%E -> ct w ->
  exists data, @aer_fit_integrated_fields R m l L mu h w v H B S data.
Proof.
move=> hm hr total ck carried cw.
have coord d (g : L -> X d) (cg : continuous g) r : ct (fun z => emb (g z r)).
  apply: aer_fit_field_scalar=> z.
  exact (continuous_comp (cg z) (@euclidean_coordinate_continuous R d r _)).
have cv := @aer_fit_displacement_class R n m p a y s setT openT l q b f cf.
have cv0 := aer_fit_bundle_value (norm_class_continuous cv).
apply: (@aer_fit_select_fields R m l L mu h w v H B S mass K aer_fit_bundle_base
  hm hr total ck carried cw).
- by move=> r; exact (coord _ _ cv0 r).
- by move=> t k; exact (coord _ _ (@aer_fit_bundle_project m p k) t).
- by move=> r k; exact (coord _ _ (@aer_fit_bundle_project l q k) r).
by move=> r k; exact (coord _ _ (@aer_fit_bundle_row k) r).
Qed.
End FitBundleFields.
