(** OpenAI (2026), Lemma 7.2. Moments above a compact part of the graph. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric InnerNormInequalities MetricSubsetBackground
  InnerNormedTopology RealMetricBackground MeasureUP MeasureBasic MeasureSupport
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  SummableRealArithmetic MeasurePushforward HausdorffMeasure HomSpaceTopology.
From Allard Require Import AllardFiniteSecondFundamentalForm
  AllardFiniteTangentProjector AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardProjectionContinuity AllardImageVarifoldMaps.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube NearestDifferential
  ShapeTrace TiltBlock RadialWeights TubeTilt RadialField RadialProjection ShapeBound
  ProjectedRadius HeightVectorBounds.
From Federer Require Import MetricClosedBalls MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction PartialZeroExtension RestrictedIntegralIdentity
  MetricSubsetBackground InnerNormTopologyAdapters BorelFunctionUP BorelFunctionBasic
  TopologicalBorel TopologicalProductMaps RealTotalMeasurabilityProjection.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation RadialIntegrability
  ProjectionMass CountIntegral IntegralCauchy MassLinear TubeMoments WeightedImage
  BundleCut BundleRestriction.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialMoments.
Variable R : realType.
Variables n m : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation IP := (hom_inner hB hB basis).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Local Notation mu := (@local_varifold_weight R n m U V).
Variables (S K : set X) (k : R).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation disp := (fun x : X => x-P x).
Local Notation dz := (fun z : L => disp (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Local Notation surface := (aer_tube_manifold tube).
Local Notation tilt := (aer_tube_tilt tube).
Variables (c : X) (F : E -> Hom E E).
Local Notation chord := (fun x : X => P x-c).
Local Notation rho := (fun x : X => N (chord x)).
Local Notation t := (fun x : X => (rho x)^+2).
Local Notation u := (fun y : X => (N (y-c))^-1 *: tau y (y-c)).
Local Notation v := (fun x : X => F x (u (P x))).
Local Notation Z := (fun x : X => rho x *: v x).
Local Notation W := (fun x : X => tau (P x) (chord x)).
Hypothesis dp : is_norm_class_one_field N N U P F.

Local Notation line := (real_line_metric R).
Hypotheses (var : allard_local_varifold V)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S)
  (radial : @aer_squared_radius R n U t rho v).
Local Notation base := (fun z : L => P (pos z)).

Local Notation pre := (aer_restricted_real (base @^-1` K)).
Local Notation T0 := (fun z : L => t (pos z)).
Local Notation w := (fun z => (N (dz z))^+2).
Local Notation height := (fun z => 8*pre w z).

(** Source for [aer_failure_radial_integrals]: blueprint eq:ce:limitidentities.
    Cut the weight to the inverse image of the compact part of the
    graph. This makes its integral finite independently of the
    radius. *)
Theorem aer_failure_radial_integrals (f : L -> line) (b : R) (i : nat) :
  continuous f -> (forall z, 0 <= f z) -> 0 <= b -> (2 <= i)%N ->
  exists I J, aer_radial_integrals V i T0 (fun z => b*pre f z) I J.
Proof.
move=> cf posf bp i2.
have ct : continuous (T0 : L -> line).
  have [_ [Dt [st _]]] := radial.
  move=> z.
  exact (@continuous_comp L X line pos t z (@aer_position_continuous R n m U z)
    (@aer_scalar_continuous_at R n U t (pos z) (norm_class_one_zero st) (set_valP z))).
have me := @aer_borel_real_integrand R L V var.1 var.2 T0 (continuous_borel_function ct).
have mt := @real_total_measurability_projection R L V var.1 T0 me.
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have mk := @aer_projected_measurable R n m U V var P F dp K bk.
have [d id] := aer_bundle_cut_summable var proper ck ks mk cf.
have total : summable_real_functions V (fun z => b*pre f z).
  exists (b*d); exact (real_total_integral_scale var.1 b id).
apply: (aer_radial_integrals_exist var.1 i2 (fun z => sqr_ge0 (rho (pos z))) mt _ total).
move=> z; apply: (mulr_ge0 bp).
by rewrite /aer_restricted_real; case: asboolP=> //; exact: posf.
Qed.

(** Source for [aer_failure_radial_moments]: blueprint eq:ce:limitidentities.
    The weight is the full square of the height. The factor
    eight comes from differentiating the fourth power kernel. *)
Theorem aer_failure_radial_moments :
  exists I J, aer_radial_integrals V 3 T0 height I J.
Proof.
exact (@aer_failure_radial_integrals w 8 3 (aer_tube_height_continuous dp)
  (fun z => sqr_ge0 _) (ler0n R 8) isT).
Qed.

Variables (a r : R).
Hypotheses (rp : 0 < r)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).
Local Notation beta := ((r^+2)^-1).
Local Notation g z := (a*aer_psi 4 r (t (pos z))).
Local Notation H z := (g z*w z).
Local Notation ann z :=
  (a*(2*4)*aer_psi 3 r (t (pos z))*(t (pos z)/r^+2)*w z).

(** Source for [aer_failure_radial_values]: blueprint eq:ce:limitidentities.
    The derivative of the radial kernel has the opposite sign
    in the inverse squared radius. *)
Theorem aer_failure_radial_values (I J : R -> R) :
  aer_radial_integrals V 3 T0 height I J ->
  int (fun z => H z) (a*I beta) /\
  int (fun z => ann z) (2*a*beta*J beta).
Proof.
move=> moments.
have bp : 0 < beta by rewrite invr_gt0 exprn_gt0.
have hi := real_total_integral_scale var.1 a (aer_radial_moment moments bp).
have ji := real_total_integral_scale var.1 (2*a*beta) (aer_radial_derivative_moment moments bp).
split.
- move: hi; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> z; rewrite /aer_restricted_real; case: asboolP=> onK.
  + by rewrite /aer_psi /aer_phi; ring.
  have hi := @outside (pos z) (set_valP z) onK.
  by rewrite (@aer_psi_outside R 4 _ _ isT rp hi) !mulr0 !mul0r.
move: ji; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z; rewrite /aer_restricted_real; case: asboolP=> onK.
- by rewrite /aer_psi /aer_phi /aer_radial_rate; ring.
have tr := @outside (pos z) (set_valP z) onK.
by rewrite (@aer_psi_outside R 3 _ _ isT rp tr) !mulr0 !mul0r.
Qed.

(** Source for [aer_failure_radial_fourth]: blueprint eq:ce:limitidentities.
    This supplies the tilt and reference weight integrals on
    the same compact part of the graph. *)
Lemma aer_failure_radial_fourth (f : L -> line) :
  continuous f -> (forall z, 0 <= f z) ->
  exists D : R, int (fun z => r^+2*(a*aer_phi 4 r (t (pos z))*f z)) D.
Proof.
move=> cf posf.
have [I [J moments]] := @aer_failure_radial_integrals f 1 4 cf posf ler01 isT.
have bp : 0 < beta by rewrite invr_gt0 exprn_gt0.
have di := real_total_integral_scale var.1 (r^+2*a) (aer_radial_moment moments bp).
exists (r^+2*a*I beta).
move: di; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z; rewrite /aer_restricted_real; case: asboolP=> onK.
- by rewrite /aer_phi; ring.
have tr := @outside (pos z) (set_valP z) onK.
by rewrite (@aer_phi_outside R 4 _ _ isT rp tr); ring.
Qed.
End FailureRadialMoments.
