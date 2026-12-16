(** OpenAI (2026), Proposition 4.3. First and
    second differentials on the physical chart. *)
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
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex CoveringFamilyUP.

From OpenAI2026aer Require Import InwardSignedCentre ContactInterior
  ContactCombination ContactFarHeight InwardSignedWeight NearHitRates
  SeparationGroups SeparationScale HeightCoordinates ConfigurationFibre.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealPower.
From mathcomp Require Import finmap cardinality.

From Federer Require Import NormDifferentialLocal NormDifferentialDirectional
  NormOperatorNormUP ContinuousOperatorUP InnerNormInequalities.
From OpenAI2026aer Require Import ContactMetric ContactSelection ChartCoordinates
  ContactDual.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationGeometry.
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
Local Notation Z0 := (R_n R (n-m)%N).
Local Notation hZ := (@euclidean_inner_productP R (n-m)%N).
Local Notation BZ := (@euclidean_inner_product R (n-m)%N).
Local Notation NZ := (inner_norm hZ).
Local Notation ZV := (Hom Z0 E).
Local Notation oz := (@euclidean_operator_norm R (n-m)%N n).
Local Notation gz := (@euclidean_operator_norm_is_norm R (n-m)%N n).
Local Notation adj := (@euclidean_rectangular_adjoint R (n-m)%N n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).



Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation c := (@aer_far_coefficient R).


Variables (S W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
  (C : E -> Hom E T) (M : T -> Hom T E) (j : nat) (k p0 : R).
Local Notation om := (@euclidean_operator_norm R m n).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M z))
  (jp : (2 <= j)%N) (kn : 0 <= k) (convex : is_inner_convex A)
  (reg : norm_class GT GN A psi j) (high : cls A psi j k)
  (reference : aer_contact_interior_reference A psi k)
  (narrow : forall z, A z -> k*NT z <= 1/6)
  (ka : K `<=` A) (outer : K `<=` cb 0 (4* p0)).

(** Source for [aer_separation_horizontal_bounds]: blueprint
    eq:st:chart-bound, eq:st:centre and eq:lt:gaussian-curved.
    The reference differential is fixed before the
    ball in the descent is chosen. *)
Theorem aer_separation_horizontal_bounds :
  exists I : Hom T E,
    [ /\ forall v, N (I v) = NT v,
         forall z, K z -> forall v, NT v/2 <= N (M z v) /\ N (M z v) <= 2*NT v,
         forall z, K z -> forall v, N (M z v-I v) <= k*(4* p0)*NT v &
         forall z D, has_norm_differential NT om A M z D ->
           forall v, om (D v) <= k*NT v ].
Proof.
have metric := aer_contact_interior_reference_metric reference.
have [I [iso near]] := reference.
exists I; split=> //.
- move=> z kz; have az := @ka z kz.
  exact (@aer_contact_metric_point R m n A psi k z (M z)
    metric az (@narrow z az) (@dm z az)).
- move=> z kz v; have az := @ka z kz.
  have [L [dl close]] := near z az.
  rewrite (norm_differential_unique GT GN dl (@dm z az)) in close.
  have le : mdist (0:Y) z <= 4* p0 := @outer z kz.
  rewrite (metric_sym (0:Y)) inner_metric_distanceE subr0 in le.
  exact (le_trans (close v) (ler_wpM2r (inner_norm_nonnegative hA v) (ler_wpM2l kn le))).
exact (@aer_contact_metric_slope R m n A psi M j k jp kn convex reg high dm).
Qed.

Variables (G : T -> ZV) (DG : T -> Hom T ZV) (curved : bool).
Local Notation Z := (fun x : E => adj (G (phi x))).

(** Source for [aer_separation_normal_bounds]: blueprint
    st:scaling and eq:st:frame-class. The same frame
    can be used on all the working balls. *)
Theorem aer_separation_normal_bounds :
  (curved = false -> k = 0) -> psi @` A = S ->
  is_norm_class_one_field NT oz A G DG ->
  (forall z, A z -> range (G z) = inner_normal_cone N B S (psi z)) ->
  (forall y, A y -> forall v w, B (G y v) (G y w) = BZ v w) ->
  (forall y, A y -> forall u v, N (DG y u v) <= k*NT u*NZ v) ->
  exists DZ, aer_selection_frame S curved W Z DZ (2*k) S.
Proof.
move=> flat image dg normal iso der.
have big : 2*k <= (if curved then 2*k else 0).
  by case: curved flat=> // lf; rewrite (lf erefl) mulr0.
have metric := aer_contact_interior_reference_metric reference.
eexists; exact (@aer_contact_selection_frame R m n (n-m)%N S W A phi psi C M G DG
  chart dc dm dg k (2*k) curved kn big image metric narrow normal iso der).
Qed.
End SeparationGeometry.
