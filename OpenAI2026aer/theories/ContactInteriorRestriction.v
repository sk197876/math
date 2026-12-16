(** OpenAI (2026), Theorem 3.1 and proof of Proposition 4.3.
    Restriction of the derivatives and the normal gauge. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex.

From OpenAI2026aer Require Import InwardSignedCentre.
From Federer Require Import RealNormUP NormClassOneLaws NormDifferentialDirectional
  NormDifferentialLocal InnerNormInequalities NormOpenDomainLaws.
From OpenAI2026aer Require Import ContactSignedCentre ContactSlope.
From Federer Require Import NormClassOneRestriction NormHigherDifferentialLocal
  NormHigherDifferentialUnique NormRegularityLocal ContinuousMultilinearSealed
  NormMetric InnerNormTopologyAdapters NormBoundedLinearTopology
  NormRegularityOperations.
From OpenAI2026aer Require Import ContactInterior InwardOpenSurface.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorRestriction.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).

Variables (S W : set X) (A D : set Y) (psi : T -> E) (j : nat) (k : R).
Local Notation base := (S `&` W).
Local Notation Z := (fun i => @ContinuousMultilinear.space R i T E NT N GT GN).
Local Notation ev := (fun i => @ContinuousMultilinear.evaluation R i T E NT N GT GN).
Local Notation ZN := (fun i => @ContinuousMultilinear.norm R i T E NT N GT GN).
Local Notation law := (fun i => @ContinuousMultilinear.laws R i T E NT N GT GN).
Local Notation metric A := (@aer_contact_interior_metric R n m A psi k).
Hypotheses (ow : open W) (od : open D) (da : D `<=` A)
  (eqn : psi @` D = base).
Local Lemma inside x (dx : D x) : norm_domain_interior NT D x.
Proof.
exact ((norm_domain_interior_neighbourhood GT D x).2 (open_nbhs_nbhs (conj od dx))).
Qed.

(** Source for [aer_contact_interior_reference_restrict]: blueprint
    eq:st:centre. Keep the original isometry. *)
Lemma aer_contact_interior_reference_restrict :
    aer_contact_interior_reference A psi k ->
    aer_contact_interior_reference D psi k.
Proof.
move=> [I [iso bound]]; exists I; split=> // z dz.
have [M [dm near]] := bound _ (@da _ dz).
exists M; split=> //.
exact (norm_differential_restrict da (@inside z dz) dm).
Qed.

(** Source for [aer_contact_interior_derivatives]: blueprint
    eq:sx:signed:derivatives. Restriction leaves each actual
    differential unchanged, including the first one. *)
Theorem aer_contact_interior_derivatives :
    cls A psi j k -> metric A -> cls D psi j k /\ metric D.
Proof.
move=> high bound; split.
- move=> i ij x d hd; apply: (high i ij x d).
  have dx : D x := norm_higher_differential_domain GT hd.
  exact ((@norm_higher_differential_open_restriction R T E NT N GT GN Z ev ZN law
    i A D psi da inside x dx d).2 hd).
move=> z dz.
have [M [dm near]] := bound z (@da _ dz).
exists M; split=> //.
exact (norm_differential_restrict da (@inside z dz) dm).
Qed.

(** Source for [aer_contact_interior_gauge]: blueprint
    eq:st:gauge and eq:st:gauge-bound. Restrict both the
    normal frame and its differential to the new domain. *)
Theorem aer_contact_interior_gauge :
    aer_inward_normal_gauge S A psi j k ->
    aer_inward_normal_gauge base D psi j k.
Proof.
move=> [F [DF [reg field span orth cap]]].
exists F,DF; split.
- exact (norm_class_open_restriction da inside reg).
- exact (norm_class_one_field_open_restriction da inside field).
- move=> x dx.
  have hit : base (psi x) by rewrite -eqn; exists x.
  have same := @aer_inward_open_tangent R n S W ow _ hit.2.
  by rewrite (span _ (@da _ dx)) /inner_normal_cone same.
- by move=> x dx; exact (orth _ (@da _ dx)).
by move=> x dx; exact (cap _ (@da _ dx)).
Qed.
End InteriorRestriction.
