(** OpenAI (2026), Lemma 7.2. The radial stress integral. *)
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
From Federer Require Import NormRegularityOperations.
From OpenAI2026aer Require Import TangentTensor ShapeTrace LiftField LiftNormal
  LiftCurvature VariationContinuity ShapeInverse ShapeTube RadialShape
  RadialInverse RadialComparison RadialLift.
From OpenAI2026aer Require Import TiltSpectrum FailureRadialShape FailureRadialGradient.
From Federer Require Import InnerNormTopologyAdapters NormClassZeroTopology
  TopologicalProductMaps MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import ProjectionMass BundleIntegrals BorelJacobian
  BundleCut TubeRadialIntegral CountIntegral IntegralCauchy StressReplacement
  FailureRadialLift.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialStress.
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
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation J := (Hom E (Hom E E)).
Variables (Xi : E -> J) (W0 : set X) (Y0 : E -> E).
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (into : forall x, U x -> W0 (P x))
  (agree : forall y, S y -> W0 y -> Y0 y = tau y (y-c)).
Local Notation lift := (@aer_lift R n S Xi Y0).
Local Notation j := (@aer_lift R n S Xi u).
Local Notation line := (real_line_metric R).
Local Notation base := (fun z : L => P (pos z)).
Hypotheses (var : allard_local_varifold V)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Variables (a r : R).
Hypotheses (rp : 0 < r)
  (radial : @aer_squared_radius R n U t rho v)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).
Local Notation f z := (a*aer_phi 4 r (t (pos z))).
Local Notation g z := (a*aer_psi 4 r (t (pos z))).
Local Notation H z := (g z*(N (dz z))^+2).
Local Notation rad z := (g z*t (pos z)).
Local Notation item z := (g z*(N (Y0 (base z)))^+2).
Local Notation stress z := (aer_tilt_form (inc z).2 (v (pos z)) (j (pos z))).
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation cost := (3*k * Num.sqrt (m%:R:R)).
Variable DY : E -> Hom E E.
Hypothesis field : is_norm_class_one_field N N setT Y0 DY.

(** Source for [aer_failure_radial_moment]: blueprint
    eq:ce:limitidentities. The cutoff restricts each continuous
    moment to a compact part of the support. *)
Lemma aer_failure_radial_moment (i : nat) (b0 : R) (w : L -> line) :
  (3 <= i)%N -> continuous w ->
  summable_real_functions V (fun z => b0*aer_phi i r (t (pos z))*w z).
Proof.
move=> p3 cw.
have [Dw [sw _]] := aer_phi_field r p3 radial.
apply: (@aer_bundle_summable R n m U S P V var proper K _ ck ks); last first.
  move=> z out.
  have ip := leq_trans (erefl true : (1 <= 3)%N) p3.
  by rewrite (aer_phi_outside ip rp (@outside (pos z) (set_valP z) out)) mulr0 mul0r.
have point := @aer_position_continuous R n m U.
move=> z.
have uz : U (pos z) := set_valP z.
have c1 := continuous_comp (point z) (@aer_scalar_continuous_at R n U
  (fun x => aer_phi i r (t x)) (pos z) (norm_class_one_zero sw) uz).
change ((fun q : L => b0*aer_phi i r (t (pos q))*w q)
  @ z --> (b0*aer_phi i r (t (pos z))*w z : R^o)).
exact: (cvgM (cvgM (@cvg_cst _ b0 L (nbhs z) _) c1) (cw z)).
Qed.

(** Source for [aer_failure_radial_divergence]: blueprint
    eq:ce:limitidentities. The trace of the derivative of
    the chord field is continuous along the graph. *)
Lemma aer_failure_radial_divergence :
  summable_real_functions V (fun z => r^+2*(f z * IP (DY (base z)) (tau (base z)))).
Proof.
have cb := @aer_projected_continuous R n m U P F dp.
have onS z : S (base z) := @aer_tube_range R n m S U k tube (pos z) (set_valP z).
have cd := @aer_divergence_continuous R n m S Y0 DY surface field
  [the topologicalType of L] base cb onS.
have [I0 ii] := @aer_failure_radial_moment 4 a _ (erefl true : (3 <= 4)%N) cd.
exists (r^+2*I0); exact: (real_total_integral_scale var.1 (r^+2) ii).
Qed.

(** Source for [aer_failure_radial_mass]: blueprint eq:ce:limitidentities.
    The radial mass is weighted by the length squared of the
    chord projected onto the tangent plane. *)
Lemma aer_failure_radial_mass :
  summable_real_functions V (fun z => item z).
Proof.
have eqn : (fun z => item z) = (fun z => a*(2*4)*aer_phi 3 r (t (pos z)) *
    (N (Y0 (base z)))^+2).
  by apply: funext=> z; rewrite /aer_psi; ring.
rewrite eqn.
have cf := @aer_projected_continuous R n m U P F dp.
have cy : continuous (Y0 : X -> X) by move=> y; exact (@aer_class_one_continuous_at
  R n setT Y0 DY field y I).
have norm : continuous (fun q : X => (N q : line)) := norm_continuous.
have sq : continuous (fun t0 : line => (t0^+2 : line)).
  change (continuous (fun t0 : R^o => t0^+2)).
  rewrite (funext (fun x : R^o => expr2 x))=> t0.
  by apply: cvgM; exact: cvg_id.
have cw : continuous (fun z : L => ((N (Y0 (base z)))^+2 : line)).
  exact: (continuous_function_composition
    (continuous_function_composition (continuous_function_composition cf cy) norm) sq).
exact: (@aer_failure_radial_moment 3 (a*(2*4)) _ (leqnn 3) cw).
Qed.

(** Source for [aer_failure_radial_stress_integral]: blueprint
    eq:ce:limitidentities. Subtract the lift flux from the
    projected radial mass, keeping the stress as a finite
    signed integral even on the central fibre. *)
Theorem aer_failure_radial_stress_integral :
  var0 -> @is_euclidean_submanifold R n m 3 S ->
  exists (Y : E -> Hom E E) (M0 I0 : R),
    [ /\ is_norm_class_one_field N N U lift Y,
      int (fun z => item z) M0,
      int (fun z => rad z * stress z) I0 &
      int (fun z => r^+2*(f z * IP (Y (pos z)) (T z))) (M0-I0) ].
Proof.
move=> stationary high.
have cz := (@norm_class_firstP R E E N N GN GN setT Y0).2 (ex_intro _ _ field).
have cl := aer_lift_class tube high tensor cz.
have [Y dy] := (@norm_class_firstP R E E N N GN GN U _).1 cl.
have [M0 mi] := aer_failure_radial_mass.
have [A [ai fi]] := aer_radial_integral_identity (aer_tube_open tube) var stationary
  proper (aer_nearest_class_one tube).1 ck ks (erefl true : (3 <= 4)%N)
  rp radial outside a dy.
exists Y,M0,(M0-A); split=> //; last by rewrite subKr.
have diff := real_total_integral_subtract var.1 mi fi.
move: diff; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z.
have uz : U (pos z) := set_valP z.
rewrite -[g z * _ * B _ _]mulrA
  (@aer_failure_radial_lift R n m U S k tube c F dp Xi W0 Y0 tensor into agree
    (pos z) uz (inc z).2).
by ring.
Qed.

(** Source for [aer_failure_radial_stress_bound]: blueprint
    eq:ce:limitidentities. The height is uncorrected here, so
    the integral Cauchy inequality gives the error directly. *)
Theorem aer_failure_radial_stress_bound (H0 R0 I0 : R) :
  0 <= a -> 0 <= H0 ->
  int (fun z => H z) H0 ->
  int (fun z => rad z * b z) R0 ->
  int (fun z => rad z * stress z) I0 ->
  0 <= R0 /\ `|I0-R0| <= cost*r*Num.sqrt (R0*H0).
Proof.
move=> ap hp hi ri ii.
have upper : 0 <= R0 /\ (I0-R0)^+2 <= R0*((cost*r)^+2*H0).
  apply: (@aer_stress_integral R L V var.1 (fun z => g z) (fun z => t (pos z))
    (fun z => b z) (fun z => (N (dz z))^+2) (fun z => stress z) r cost R0 H0 I0 _ ri hi ii).
  apply: (measure_almost_everywhere_mono var.1 _
    (measure_almost_everywhere_true var.1))=> z _.
  have uz : U (pos z) := set_valP z.
  have tx : 0 <= t (pos z) := sqr_ge0 _.
  split; first exact (mulr_ge0 ap (andP (aer_psi_bounds 4 r tx)).1).
  split; first exact: sqr_ge0.
  split; first exact (andP (aer_radial_defect_bounds _ _)).1.
  split; first exact: sqr_ge0.
  split.
  - move=> nz; case: (leP (t (pos z)) (r^+2))=> // high.
    exfalso; apply: nz.
    by rewrite (@aer_psi_outside R 4 _ _ isT rp (ltW high)) mulr0.
  rewrite [cost^+2]exprMn sqr_sqrtr ?ler0n //.
  exact (@aer_failure_radial_stress R n m U S k tube c F dp Xi tensor
    (pos z) uz (inc z).2).
have [nonneg sq] := upper.
have cp := mulr_ge0 (mulr_ge0 (ler0n R 3) (aer_tube_curvature tube))
  (sqrtr_ge0 (m%:R:R)).
have price := mulr_ge0 (mulr_ge0 cp (ltW rp)) (sqrtr_ge0 (R0*H0)).
split=> //.
rewrite -(ler_sqr (normr_ge0 _) price) -normrX (ger0_norm (sqr_ge0 _)).
apply: (le_trans sq).
by rewrite [leRHS]exprMn sqr_sqrtr ?(mulr_ge0 nonneg hp) // mulrCA.
Qed.
End FailureRadialStress.
