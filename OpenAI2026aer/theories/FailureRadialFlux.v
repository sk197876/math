(** OpenAI (2026), Lemma 7.2. The flux and the uncorrected moment. *)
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
From Federer Require Import RadonSupport MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import ProjectionMass IntegralCauchy
  TubeRadialIntegral HeightProduct HeightDerivative.
From OpenAI2026aer Require Import TubeRadialFactor NormalTest FailureRadialStress.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialFlux.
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

Local Notation rad z := (g z*t (pos z)).
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation line := (real_line_metric R).

(** Source for [aer_failure_radial_energy]: blueprint eq:ce:limitidentities.
    The half gradient of the squared chord is continuous at the
    centre. Its radial defect contains both powers of the radius. *)
Theorem aer_failure_radial_energy :
  exists R0 : R, 0 <= R0 /\ int (fun z => rad z * b z) R0.
Proof.
have cont := @aer_tube_radial_defect_continuous R n m U S
  (fun y : X => N (y-c)) u F Y da.
have [e ei] := @aer_failure_radial_moment R n m U V S K c F var proper ck ks r
  rp radial outside 3 (a*(2*4)) _ (leqnn 3) cont.
have same : (fun z => a*(2*4)*aer_phi 3 r (t (pos z))*(t (pos z)*b z)) =
    (fun z => rad z * b z).
  by apply: funext=> z; rewrite /aer_psi; ring.
rewrite same in ei.
exists e; split=> //.
apply: (aer_real_integral_nonnegative var.1 ei).
apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> z _.
have tx : 0 <= t (pos z) := sqr_ge0 _.
exact (mulr_ge0 (mulr_ge0 (mulr_ge0 ap (andP (aer_psi_bounds 4 r tx)).1) tx)
  (andP (aer_radial_defect_bounds _ _)).1).
Qed.

(** Source for [aer_failure_radial_flux]: blueprint eq:ce:limitidentities.
    Retain the full height on the right of the Schwarz inequality.
    This needs no lower bound for the length of the direction. *)
Theorem aer_failure_radial_flux (R0 H0 F0 : R) :
  int (fun z => rad z * b z) R0 ->
  int (fun z => H z) H0 -> int (fun z => flux z) F0 ->
  [ /\ 0 <= R0, 0 <= H0, F0^+2 <= R0*H0 & `|F0| <= Num.sqrt (R0*H0) ].
Proof.
move=> ri hi fi.
apply: (aer_integral_cauchy var.1 ri fi hi).
apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> z _.
have uz : U (pos z) := set_valP z.
have tx : 0 <= t (pos z) := sqr_ge0 _.
have gp := mulr_ge0 ap (andP (aer_psi_bounds 4 r tx)).1.
have bp := (andP (aer_radial_defect_bounds (inc z).2 (v (pos z)))).1.
split; first exact (mulr_ge0 (mulr_ge0 gp tx) bp).
split; first exact (mulr_ge0 gp (sqr_ge0 _)).
have orth := @aer_tube_normal_pair R n m U S k tube v
  (@aer_projected_horizontal R n U m S k tube F dp u) (pos z) uz.
have pt := aer_normal_flux_square (inc z).2 orth.
have up := (andP (aer_radial_factor_bounds (inc z).2 (v (pos z)))).2.
have bound := le_trans pt (ler_wpM2l bp (ler_wpM2l (sqr_ge0 (N (dz z))) up)).
rewrite exprMn.
apply: (le_trans (ler_wpM2l (sqr_ge0 (g z*rho (pos z))) bound)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FailureRadialFlux.
