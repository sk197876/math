(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    A vertical variation is compactly supported along the graph. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.
From Federer Require Import NormLinearDomainLaws NormDifferentialChain NormDifferentialDirectional EllipticSystemForms
  MetricClosedBalls RealMetricBackground.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VerticalTest.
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
Variables (S W : set (X n)) (A : set (X m)) (p : Hom (E n) (E m))
  (q : Hom (E n) (E l)) (psi : E m -> E n).
Hypothesis chart : is_norm_coordinate_system (GN n) (GN m) S W A p psi 2%N.
Variables (theta : E m -> E l) (K : set (X m)).
Hypotheses (smooth : norm_class_all_orders (GN m) (GN l) A theta)
  (ck : compact K) (off : forall x, ~ K x -> theta x = 0).

(** Source for [aer_vertical_derivative_support]: blueprint
    ce:constancy, the support of the test in the area equation. *)
Lemma aer_vertical_derivative_support x :
  A x -> ~ K x -> D A theta x = 0.
Proof.
move=> ax out.
have d := current_map_differential_actual smooth ax.
have ok := (inner_norm_openP (IP m) (~` K)%classic).1
  (closed_openC (compact_closed (@metric_hausdorff R (X m)) ck)).
have inside := (norm_domain_interior_neighbourhood (GN m) (~` K)%classic x).2 (ok x out).
have intA := norm_differential_interior d.
have both : norm_domain_interior (N m) (A `&` ~` K) x :=
  norm_domain_intersection_interior intA inside.
have dz := @norm_differential_constant R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (A `&` ~` K) x 0 both.
have dt := norm_differential_restrict (@subIsetl _ _ _) both d.
apply: (norm_differential_unique (GN m) (GN l) dt).
apply: (@norm_differential_domain_agreement R (E m) (E l) (N m) (N l) (GN m)
  (A `&` ~` K) (fun _ => 0) theta x 0 _ dz).
by move=> y [_ ky]; rewrite off.
Qed.

(** Source for [aer_vertical_test]: blueprint ce:constancy,
    last paragraph. Extend the variation by horizontal projection. *)
Theorem aer_vertical_test :
  exists (g : E n -> E n) (F : E n -> Hom (E n) (E n)),
    [ /\ is_norm_class_one_field (N n) (N n) W g F,
      forall y, S y -> W y -> ~ (psi @` K) y -> g y = 0 &
      forall y, W y -> F y = hom_comp (adj q) (hom_comp (D A theta (p y)) p) ].
Proof.
have bp := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (GN n) (GN m)
  n _ (@coordinate_basisP R n) p.
have bi := @norm_finite_linear_bounded R (E l) (E n) (N l) (N n) (GN l) (GN n)
  l _ (@coordinate_basisP R l) (adj q).
have cp := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have into := @norm_coordinate_forward_range R (E n) (E m) (N n) (N m) (GN n) (GN m)
  S W A p psi 2 chart.
have ct := @norm_class_compose_on R (E n) (E m) (E l) (N n) (N m) (N l)
  (GN n) (GN m) (GN l) W A p theta 1 into cp (smooth 1%N).
pose g y := adj q (theta (p y)).
have cg := @norm_class_postcompose_linear R (E n) (E l) (E n) (N n) (N l) (N n)
  (GN n) (GN l) (GN n) W (fun y => theta (p y)) (adj q) 1 bi ct.
have [F dg] := (norm_class_firstP (GN n) (GN n) W g).1 cg.
exists g,F; split=> //.
- move=> y sy wy out.
  have nk : ~ K (p y).
    move=> ky; apply: out; exists (p y)=> //; exact: (norm_coordinate_base_inverse chart sy wy).
  by rewrite /g (off nk) (lin0 (hom_linear (adj q))).
move=> y wy.
have near := (norm_class_continuous cp wy).1.
have dp := @norm_differential_linear R (E n) (E m) (N n) (N m) (GN n) (GN m) W y p near bp.
have dt := current_map_differential_actual smooth (into y wy).
have du := norm_differential_chain (GN n) (GN m) (GN l) dp dt.
have dr := norm_differential_restrict (fun z wz => conj wz (into z wz)) near du.
exact: (norm_differential_unique (GN n) (GN n) (norm_class_one_differential dg wy)
  (@norm_differential_postcompose R (E n) (E l) (E n) (N n) (N l) (N n)
    (GN n) W _ y _ (adj q) dr bi)).
Qed.
End VerticalTest.
