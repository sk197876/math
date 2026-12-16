(** OpenAI (2026), Lemma 7.2. Stationarity of the radial height test. *)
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
From Federer Require Import RadonSupport.
From OpenAI2026aer Require Import ProjectionMass IntegralCauchy
  TubeRadialIntegral HeightProduct HeightDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialHeightTrace.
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
Variable Y : E -> Hom E E.
Hypotheses (da : is_norm_class_one_field N N U Z Y)
  (var : allard_local_varifold V) (stationary : var0)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Variables (a r d C : R).
Hypotheses (ap : 0 <= a) (rp : 0 < r)
  (radial : @aer_squared_radius R n U t rho v)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).
Local Notation g z := (a*aer_psi 4 r (t (pos z))).
Local Notation h z := (a*(2*4)/r^+2*aer_psi 3 r (t (pos z))).
Local Notation H z := (g z*(N (dz z))^+2).
Local Notation flux z := (g z*rho (pos z)*B (dz z) (T z (v (pos z)))).
Local Notation J z :=
  (a*(2*4)*aer_psi 3 r (t (pos z))*(t (pos z)/r^+2)*(N (dz z))^+2).
Local Notation exactJ z :=
  (h z*B (Z (pos z)) (T z (Z (pos z)))*(N (dz z))^+2).
Hypothesis small : forall x, U x -> measure_support mu x -> t x < r^+2 ->
  [ /\ N (disp x) <= d*r, ON (Y x-tau (P x)) <= C*r &
    N (chord x-W x) <= k*r*rho x ].

(** Source for [aer_failure_radial_trace]: blueprint eq:ce:limitidentities.
    Test stationarity with the displacement squared times the
    half gradient. The derivative of the displacement contributes
    the same flux as in the normal test. *)
Theorem aer_failure_radial_trace :
  exists I : R, int (fun z => exactJ z) I /\
    exists D : L -> R, int D I /\
      forall z, measure_support V z ->
        D z <= (m%:R+m%:R*(C*r))*H z+2*flux z.
Proof.
have [Y0 [dy square]] := aer_displacement_square tube.
have [L0 [dl tr]] := @aer_product_trace R n U m _ _ _ _ dy da.
have [I [first second]] := aer_radial_integral_identity (aer_tube_open tube) var
  stationary proper (aer_nearest_class_one tube).1 ck ks (leqnn 3) rp radial
  outside (a*(2*4)/r^+2) dl.
exists I; split.
- move: second; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> z.
  by rewrite (linZ (hom_linear (T z))) !(inner_scalel hB) (inner_scaler hB); ring.
exists (fun z => g z * IP (L0 (pos z)) (T z)); split.
- move: first; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> z.
  rewrite /aer_psi mulrA mulrA [r^+2 * (_ / _)]mulrC divfK ?gt_eqF ?exprn_gt0 //.
  by rewrite !mulrA.
move=> z sz.
have [uz supp] := @aer_bundle_support R n m U V var z sz.
case: (ltP (t (pos z)) (r^+2))=> inside; last first.
  by rewrite (@aer_psi_outside R 4 _ _ isT rp inside) ?mulr0 ?mul0r ?mulr0 ?add0r.
have [_ upper _] := small uz supp inside.
pose Q := aer_tangent_plane surface (aer_tube_range tube uz).
have bound := @aer_plane_trace_upper R n m Q (inc z).2 (Y (pos z)) (C*r) upper.
have gp := mulr_ge0 ap (andP (aer_psi_bounds 4 r (sqr_ge0 (rho (pos z))))).1.
have price := ler_wpM2l (sqr_ge0 (N (dz z))) bound.
have cost := lerD price (lexx (2*B (dz z) (T z (Z (pos z))))).
rewrite (tr _ (inc z).2 uz) (square _ _ uz).
apply: (le_trans (ler_wpM2l gp cost)).
rewrite (linZ (hom_linear (T z))) (inner_scaler hB).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FailureRadialHeightTrace.
