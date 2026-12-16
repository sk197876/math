(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    The area equation on the graph of constant multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear InnerProductUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates
  EuclideanSubmanifoldUP EuclideanRectangularAdjoint NormCoordinateSystemUP
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  InnerNormTopologyAdapters NormBoundedLinearTopology EuclideanHomInnerCharts
  MetricSubsetBackground MetricClosedBalls RealMetricBackground HomInner
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureSupport
  BorelRegularMeasureUP TopologicalBorel HausdorffMeasure HausdorffClosedCoverAgreement
  EuclideanLebesgueDimensions EuclideanLinearJacobian CurrentMapDifferential
  EllipticSystemForms HolderConstant SummableRealFunctionUP MeasureSubsetIntegral.
From Allard Require Import AllardHomInnerProduct AllardFiniteTangentProjector
  AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity
  AllardCompactnessStatement AllardLocalFirstVariation AllardBesicovitchMeasures.
From MK2 Require Import Section8LemmaSetting AreaIntegrand.
From OpenAI2026aer Require Import ContainedWeight ChartCoordinates CoordinateGradient
  GraphIntegral GraphVariation VerticalTest AreaSmoothness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphEquation.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation RN d := (real_norm_metric_space (GN d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation hH := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm hH).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m l).
Local Notation GA := (projection_grassmann R n m).
Local Notation adj := euclidean_rectangular_adjoint.
Variables (S W : set (X n)) (A : set (X m)) (T : GA)
  (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (psi : E m -> E n).
Hypotheses (frame : mk2_8_2_projections T p q)
  (chart : is_norm_coordinate_system (GN n) (GN m) S W A p psi 2%N).
Local Notation j := (adj p).
Local Notation i := (adj q).
Local Notation f := (fun x : X m => q (psi x)).
Variable U : set (X n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation Ha := (@hausdorff_measure R (X n) m).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : @allard_local_total_first_variation R n m U V U = 0%E).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation ip := (hom_inner (IP n) (IP n) (@coordinate_basisP R n)).
(** Source for [aer_graph_equation]: blueprint ce:constancy,
    last paragraph. Test stationarity with vertical variations,
    remove the constant multiplicity and use the area formula. *)
Theorem aer_graph_equation (c : R) :
  @is_euclidean_submanifold R n m 2 S -> open W -> W `<=` U ->
  W `&` measure_support mu `<=` S -> 0 < c ->
  (forall Z, Z `<=` S `&` W -> mu Z = (c%:E * Ha Z)%E) ->
  aer_area_equation A f.
Proof.
move=> surface ow wu carried cp mass F df theta [smooth [K [ck [ka off]]]].
have vanish := aer_vertical_derivative_support smooth ck off.
have [g [Dg [dg zero test]]] := aer_vertical_test q chart smooth off.
have [C [M [_ _ _ dm]]] := aer_chart_derivatives chart.
pose b y := ip (Dg y) (tau y).
pose Z := psi @` K.
pose h y := if `[<Z y>] then b y else 0.
have cover : Z `<=` S `&` W.
  by move=> _ [x kx <-]; exact: (norm_coordinate_backward_membership chart (ka x kx)).
have zw := subset_trans cover (@subIsetr _ _ _).
have cz := aer_chart_compact_image chart ck ka.
have onZ y (zy : Z y) : h y = b y by rewrite /h (asboolT zy).
have offZ y (zy : ~ Z y) : h y = 0 by rewrite /h (asboolF zy).
have trace y (sy : S y) (wy : W y) : h y = b y.
  case: (pselect (Z y))=> zy; first exact: onZ.
  have out : ~ K (p y).
    move=> ky; apply: zy; exists (p y)=> //; exact: (norm_coordinate_base_inverse chart sy wy).
  have dy : Dg y = 0.
    rewrite (test y wy) (vanish _ (norm_coordinate_forward_range chart wy) out).
    by apply: hom_ext=> v; rewrite !hom_compE !hom_zeroE (lin0 (hom_linear (adj q))).
  rewrite (offZ _ zy) /b dy; symmetry.
  exact: (bil0l (inner_bilinear (hom_inner_productP (IP n) (IP n) (@coordinate_basisP R n)))).
have outside y (out : ~ W y) : h y = 0 by apply: offZ=> zy; exact: out (zw _ zy).
have stat := aer_contained_stationarity surface (leq_addr l m) ou integral ow wu carried
  stationary cz zw dg zero trace outside.
have mm := allard_local_weight_is_measure integral.1.
have mh := @hausdorff_measure_is_measure R (X n) m.
have bz := closed_borel_set (compact_closed (@metric_hausdorff R (X n)) cz).
have mz := allard_local_weight_borel_measurable integral.1 bz.
have hz := borel_regular_borel_measurable mh (@hausdorff_measure_borel_regular R (X n) m) bz.
have value := aer_patch_integral mm mh mz hz cp
  (fun B sub => mass B (subset_trans sub cover)) onZ offZ stat.
apply: (aer_graph_integral chart ck ka dm _ _ value).
- move=> x ax.
  have wy := (norm_coordinate_backward_membership chart ax).2.
  have derivative := test _ wy.
  rewrite (norm_coordinate_cancel chart ax) in derivative.
  exact: (aer_graph_variation frame chart surface ax (dm x ax) (df x ax) derivative).
by move=> x ax out; rewrite (vanish x ax out) (lin0 (hom_linear (F x))).
Qed.
End GraphEquation.
