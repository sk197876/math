(** OpenAI (2026), Lemma 7.2. The radial direction of the chord. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric InnerNormDifferential InnerNormInequalities MetricSubsetBackground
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
From OpenAI2026aer Require Import FailureRadialHeightCost.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialHeightField.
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
Variables (S : set X) (k : R).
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

(** Source for [aer_failure_radial_vector]: blueprint eq:ce:limitidentities.
    The half gradient is defined on the central fibre, where its
    value is zero. *)
Lemma aer_failure_radial_vector x : U x -> Z x = F x (W x).
Proof.
move=> ux; rewrite /= -(linZ (hom_linear (F x))) scalerA.
case: (eqVneq (chord x) 0)=> [eqn|ne].
- by rewrite eqn (lin0 (hom_linear _)) scaler0.
have nz : rho x != 0 by rewrite inner_norm_eq0.
by rewrite mulfV // scale1r.
Qed.

(** Source for [aer_failure_radial_nearest]: blueprint eq:ce:limitidentities.
    The shape operator evaluates the difference between the
    projected half gradient and its value along the graph. *)
Lemma aer_failure_radial_nearest x : U x ->
  N (W x)-N (Z x) <= k*N (disp x)*N (Z x).
Proof.
move=> ux; have sy := aer_tube_range tube ux.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S
  (P x) surface sy.
have [A [M [_ _ _ _ [curvature _ _ inv formula]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (F x)
    (norm_class_one_differential dp ux) b form.
have [/andP[_ ck] _] := aer_tube_form_norm tube ux form.
have bound := le_trans curvature (ler_wpM2r (inner_norm_nonnegative hB _) ck).
have id : (Id-A) (Z x) = W x.
  have pr := projection_grassmannP (aer_tangent_plane surface sy).
  rewrite (aer_failure_radial_vector ux) formula hom_compE inv.
  exact: (orthogonal_projector_idempotent pr).
have diff : Z x-W x = A (Z x).
  have eqn : Z x-A (Z x) = W x.
    by move: id; rewrite (linB (hom_eval_linear _)) hom_of_linearE.
  have flip (u0 v0 w0 : E) : u0-v0=w0 -> u0-w0=v0 by move=> <-; rewrite subKr.
  exact (flip _ _ _ eqn).
apply: (le_trans (ler_norm _)).
rewrite -opprB normrN.
apply: (le_trans (inner_norm_reverse_triangle hB _ _)).
rewrite diff.
exact (le_trans (hom_operator_norm_bound hB hB basis _ _)
  (ler_wpM2r (inner_norm_nonnegative hB _) bound)).
Qed.

(** Source for [aer_failure_radial_plane]: blueprint eq:ce:limitidentities.
    Both projection losses are squared lengths. *)
Theorem aer_failure_radial_plane z (d r : R) :
  let x := pos z in
  N (disp x) <= d*r ->
  N (chord x-W x) <= k*r*rho x ->
  t x-B (Z x) (T z (Z x)) <=
    (6*k*d*r+(k*r)^+2)*t x + 4*tilt z*t x.
Proof.
move=> x thin near0.
have ux : U x := set_valP z.
pose Q := aer_tangent_plane surface (aer_tube_range tube ux).
have wr : N (W x) <= rho x := aer_projected_length Q (chord x).
have qr : N (Z x) <= 2*rho x.
  rewrite (aer_failure_radial_vector ux).
  exact (le_trans (aer_nearest_lengths tube dp _ ux).1
    (ler_wpM2l (ler0n R 2) wr)).
have first : t x-(N (W x))^+2 <= (k*r*rho x)^+2.
  have low := inner_norm_nonnegative hB (chord x-W x).
  apply: le_trans _ (lerXn2r 2 low (le_trans low near0) near0).
  have eqn : B (W x) (chord x) = (N (W x))^+2.
    exact (esym (allard_2_3_2 (projection_grassmannP Q) (chord x))).
  rewrite [in leRHS]inner_norm_sqr.
  change (t x-(N (W x))^+2 <= aer_radial_defect Q (chord x)).
  rewrite /aer_radial_defect aer_tilt_formE -(inner_norm_sqr hB) /Q
    aer_tangent_planeE eqn.
  exact: lexx.
have tang : (set_val Q : Hom E E) (Z x) = Z x.
  by rewrite /Q aer_tangent_planeE (linZ (hom_linear _))
    (aer_projected_horizontal tube dp u ux).
have last := (aer_radial_defect_tilt (inc z).2 tang).1.
rewrite /aer_radial_defect aer_tilt_formE -(inner_norm_sqr hB)
  (inner_symmetric hB _ (Z x)) in last.
exact (aer_failure_radial_defect (inner_norm_nonnegative hB _)
  (inner_norm_nonnegative hB _) (inner_norm_nonnegative hB _)
  (inner_norm_nonnegative hB _) (aer_tube_curvature tube)
  (aer_tube_tilt_nonnegative tube z) thin wr qr first
  (aer_failure_radial_nearest ux) last).
Qed.
End FailureRadialHeightField.
