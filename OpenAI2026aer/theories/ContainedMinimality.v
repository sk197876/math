(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Vanishing of the mean curvature on the support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormMetric TangentConeUP EuclideanSubmanifoldUP
  ModuleQuotient GrassmannSubspaces GrassmannHomogeneousSpace GrassmannDimensionInclusion FiniteCoordinates
  HausdorffMeasure HausdorffClosedCoverAgreement SummableRealFunctionUP
  MeasureIntegralUP MeasureIntegralAlmostEquality HomInner NormRegularity NormDifferentialUP
  PartialFunctionUP PartialFunctionBasic MetricDensities MetricDensityZeroUnions
  MeasureApproximateTangentUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelFunctionUP MetricSubsetBackground MeasureSupport MeasureSupportLaws RadonSupport.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds AllardLocalVarifolds
  AllardRectifiableVarifolds AllardSetVarifold AllardRectifiableStructure AllardIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalIntegralCut AllardCompactnessStatement
  AllardFiniteTangentProjector AllardLocalWeightRegularity AllardRectifiableSeries
  AllardBesicovitchMeasures AllardLocalVarifoldOpenRestriction AllardHomInnerProduct
  AllardLocalFirstVariation.
From OpenAI2026aer Require Import RealIntegrals WeightedStationarity ContainedTangent.

From Federer Require Import NormClassOneUP NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations InnerNormTopologyAdapters
  EuclideanClosedSupportTubeNorm HomInnerTrace.
From Allard Require Import AllardRadialSmoothLocalisation AllardOrthogonalProjectors.
From OpenAI2026aer Require Import ShapeTrace TangentTensor TensorDerivative.

From Federer Require Import TensorUP Bilinear InnerProductUP InnerProductLaws
  MeasureNonnegativeZero RealTotalCharacteristicBounds SummableRealArithmetic MeasureSupportUP
  MeasureIntegralBounds MeasureNonnegativeLowerIntegral NormClassZeroTopology
  NormOpenDomainLaws NormDifferentialLocal NormBoundedLinearTopology.
From Allard Require Import AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import MeanField.
From OpenAI2026aer Require Import ContainedWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContainedMinimality.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V).
Variable W : set X.
Hypotheses (ow : open W) (wu : W `<=` U) (sub : W `&` measure_support mu `<=` S).
Local Notation H := (@hausdorff_measure R X m).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation B := (@euclidean_inner_product R n).
Local Notation Tan := (norm_tangent_cone N S).
Local Notation mean := (@allard_is_finite_mean_curvature R n m S).
Local Notation XN := (real_norm_metric_space GN).
Hypothesis stationary : @allard_local_total_first_variation R n m U V U = 0%E.

(** Source for [aer_normal_divergence]: blueprint ce:constancy,
    normal test after the first display. Apply Allard (1972),
    2.5(2), p. 424, in the form for normal fields. *)
Lemma aer_normal_divergence (g : E -> E) (D : Hom E E) (x h : E) :
  S x -> mean x h ->
  (forall y u, S y -> W y -> Tan y u -> B u (g y) = 0) ->
  has_norm_differential N N W g x D ->
  IP D (tau x) = - B (g x) h.
Proof.
move=> sx [_ identity] normal dg.
have formula := identity W g D normal dg.
have proj := @allard_finite_tangent_projector_rank R n m S 2%N x isT surface sx.
have idem : hom_comp (hom_comp D (tau x)) (tau x) = hom_comp D (tau x).
  by apply: hom_ext=> v; rewrite !hom_compE (orthogonal_projector_idempotent proj).
by rewrite (allard_2_3_5 proj (hom_comp D (tau x))).2 idem
  -(allard_2_3_5 proj D).2 in formula.
Qed.

(** Source for [aer_mean_on_support]: blueprint ce:constancy.
    Test with the negative of a nonnegative cut-off times a local
    extension of the mean curvature. *)
Theorem aer_mean_on_support (h : E -> E) :
  norm_class GN GN W h 1%N -> (forall y, S y -> W y -> mean y (h y)) ->
  forall x, W x -> measure_support mu x -> h x = 0.
Proof.
move=> ch value x wx sx.
have cx : @compact [the topologicalType of X] [set x] := @compact_set1 _ x.
have xw : [set x] `<=` W by move=> y ->.
have [chi [dchi [O [K [M [[oo [xo one]] [ck [kw off]] [_ bounds] [smo _] _]]]]]] :=
  @allard_radial_smooth_localisation R n W [set x] ow cx xw.
pose g y := (-1:R) *: (chi y *: h y).
pose f y := chi y * (N (h y))^+2.
have cs := norm_class_open_restriction (fun y (_ : W y) => I)
  (fun y wy => (norm_class_continuous ch wy).1) (smo 1%N).
have cg := @norm_class_scale R E E N N GN GN W _ (-1) 1
  (@norm_class_scalar_product R E E N N GN GN W chi h 1 cs ch).
have [F dg] := (@norm_class_firstP R E E N N GN GN W g).1 cg.
have normal y u (sy : S y) (wy : W y) (tu : Tan y u) : B u (g y) = 0.
  by rewrite /g !(bilZr (inner_bilinear hB)) ((value y sy wy).1 u tu) !scaler0.
have trace y (sy : S y) (wy : W y) : f y = IP (F y) (tau y).
  rewrite (aer_normal_divergence sy (value y sy wy) normal (norm_class_one_differential dg wy)).
  by rewrite /g !(bilZl (inner_bilinear hB)) scaleN1r opprK /f inner_norm_sqr.
have gv y (_ : S y) (_ : W y) (out : ~ K y) : g y = 0.
  by rewrite /g (off y out).1 scale0r scaler0.
have fv y (out : ~ W y) : f y = 0.
  by rewrite /f (off y (fun ky => out (kw _ ky))).1 mul0r.
have zero := aer_contained_stationarity surface mn ou integral ow wu sub stationary ck kw
  dg gv trace fv.
have mm := allard_local_weight_is_measure integral.1.
have nn y : 0 <= f y := mulr_ge0 (andP (bounds y)).1 (sqr_ge0 _).
have null := nonnegative_integral_zero_almost_equal mm zero
  (@real_total_nonnegative_almost R X mu mm f nn).
pose D := [set y : X | O y /\ W y /\ h y <> 0].
have od : open D.
  apply/(inner_norm_openP hB D).2; rewrite openE=> y [oy [wy nz]].
  have hi := @norm_class_zero_continuous_at R E E N N GN GN W h y (norm_class_continuous ch) wy.
  have oc : @open [the topologicalType of XN] (~` [set (0 : XN)]).
    exact: (closed_openC (compact_closed (@metric_hausdorff R XN) (@compact_set1 _ (0 : XN)))).
  exact: (filterI ((inner_norm_openP hB O).1 oo y oy)
    (filterI ((inner_norm_openP hB W).1 ow y wy) (hi _ (oc _ nz)))).
have mass : mu D = 0%E.
  apply: (measure_null_subset mm _ null)=> y [oy [_ nz]] [a [/real_total_integrand_graph eqn vanishes]].
  have a0 : (0 : \bar R)%E = a by exact: vanishes.
  have z := EFin_inj (etrans eqn (esym a0)).
  rewrite /f (one _ oy) mul1r inner_norm_sqr in z.
  by apply: nz; apply/eqP; rewrite -(inner_self_eq0 hB) z eqxx.
apply: contrapT=> nz.
exact: ((measure_support_neighborhood_law (measure_support_specification mu) x).1
  sx D od (conj (xo x erefl) (conj wx nz)) mass).
Qed.
End ContainedMinimality.
Section SurfaceMinimality.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V).
Variable W : set X.
Hypotheses (ow : open W) (wu : W `<=` U) (sub : W `&` measure_support mu `<=` S).
Local Notation H := (@hausdorff_measure R X m).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation B := (@euclidean_inner_product R n).
Local Notation Tan := (norm_tangent_cone N S).
Local Notation mean := (@allard_is_finite_mean_curvature R n m S).
Local Notation XN := (real_norm_metric_space GN).
Hypothesis stationary : @allard_local_total_first_variation R n m U V U = 0%E.

(** Source for [aer_contained_minimality]: blueprint ce:constancy,
    normal test after the first display. A surface of class three
    admits a local extension of its mean curvature of class one. *)
Theorem aer_contained_minimality :
  @is_euclidean_submanifold R n m 3 S ->
  forall x, W x -> measure_support mu x -> mean x 0.
Proof.
move=> high x wx sx.
have sy := @sub x (conj wx sx).
have [Xi tensor] := aer_reference_tensor_exists surface.
have [A [h [ax [ch agree]]]] := aer_mean_field_class surface tensor high sy.
have value y (s : S y) (a : A y) : mean y (h y).
  by rewrite -(agree y s a).2; exact: (aer_mean_field_value mn surface tensor s).
have openA : open (A : set X).
  apply/(inner_norm_openP hB A).2; rewrite openE=> y ay.
  exact: (norm_domain_interior_neighbourhood GN A y).1 (norm_class_continuous ch ay).1.
pose P := W `&` A.
have op : open P := openI ow openA.
have cp := norm_class_open_restriction (@subIsetr X W A)
  (fun y py => (norm_domain_interior_neighbourhood GN P y).2
    ((inner_norm_openP hB P).1 op y py)) ch.
have pu := subset_trans (@subIsetl X W A) wu.
have ps : P `&` measure_support mu `<=` S.
  by move=> y [[wy _] my]; apply: sub.
have zero := aer_mean_on_support surface mn ou integral op pu ps stationary cp
  (fun y s a => value y s a.2) (conj wx ax) sx.
by rewrite -zero; exact: value.
Qed.
End SurfaceMinimality.
