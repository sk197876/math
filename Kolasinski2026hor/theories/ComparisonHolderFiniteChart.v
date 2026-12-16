(** Santilli (2019), proof of Theorem 5.6. Convert the
    Hölder agreements on the base to actual class-(k,alpha)
    graphs and retain the Hausdorff-null remainder. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions LipschitzUP.
From Allard Require Import AllardGrassmann.
From Santilli2019d Require Import ApproximateSetDifferentiability.
From MK2 Require Import ComparisonHolderChart ComparisonHolderGraph HolderJetNormBridge Section8LemmaSetting DecayComparisonFrame ComparisonChartTransverse
  SupportRectifiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHolderFiniteChart.
Variables (R : realType) (m l k : nat) (alpha : R).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variables (S : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation chart g := (fun x : X m => (j x+i (g x):X n)).
Local Notation graph g := (chart g @` setT).

Theorem mk2_10_8_finite_holder_chart_cover (A : set (X n)) (D : set (X m))
    (g : X m -> X l) (Lip : R) :
  (0 < m)%N -> (0 < l)%N -> mk2_8_2_projections S p q ->
  0 < alpha < 1 -> measure_measurable H A -> (H A < +oo)%E -> measure_measurable L D ->
  is_metric_lipschitz_bound setT g Lip -> chart g @` D `<=` A ->
  measure_almost_everywhere_on H A [set z | @santilli_3_8_at_dimension R n m k alpha A z] ->
  @mk2_has_countable_manifold_cover R n m (fun B => @mk2_is_holder_submanifold R n m B k alpha) (chart g @` D).
Proof.
move=> m0 l0 frame alpha_range measured_A finite_A measured_D lip_g included approx_A.
have measure_H := @hausdorff_measure_is_measure R (X n) m.
have transverse := @mk2_10_13_chart_tangent_transversality R m l S p q A D g Lip
  frame lip_g measured_D measured_A finite_A included.
have approx_C : measure_almost_everywhere_on H (chart g @` D)
    [set z | @santilli_3_8_at_dimension R n m k alpha A z].
  apply: (@measure_null_subset R (X n) H measure_H _ _ _ approx_A).
  by move=> z [Cz bad]; split=> //; exact: included z Cz.
have [u [J [regular [actual [holder cover]]]]] := @mk2_10_8_holder_cover_in_chart R m l k alpha S p q A D g Lip
  m0 l0 frame alpha_range measured_A finite_A measured_D lip_g included transverse approx_C.
have [alpha0 alpha1] := andP alpha_range.
exists ((fun b => graph (u b)) @` [set: nat]); split.
- exact: sub_countable (card_image_le _ _) (countableP _).
split.
- move=> B [b _ <-].
  apply: (@mk2_10_8_holder_graph_is_submanifold R m l S p q (u b) k alpha frame
    (andb_true_intro (conj alpha0 (ltW alpha1)))).
  exact: (@mk2_10_8_holder_class_from_top_field R m l k (u b) (J b) alpha
    alpha0 (regular b) (actual b) (holder b)).
apply: (measure_null_subset measure_H _ cover)=> z [Cz no_cover]; split; first exact Cz.
move=> [b _ Gz]; apply: no_cover; exists (graph (u b)); last exact Gz.
by exists b.
Qed.

End ComparisonHolderFiniteChart.
