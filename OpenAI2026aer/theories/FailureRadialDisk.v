(** OpenAI (2026), Lemma 7.2. Comparison on closed discs. *)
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
  MeasureRestriction PartialZeroExtension RestrictedIntegralIdentity.
From OpenAI2026aer Require Import ProjectionMass IntegralCauchy
  HeightLower MassLinear FailureRadialGradient FailureRadialHeightCost.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialDisk.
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

Hypothesis var : allard_local_varifold V.
Local Notation base := (fun z : L => P (pos z)).
Local Notation disk s := (base @^-1` @metric_closed_ball R X c s).
Local Notation raw s f b :=
  (is_measure_integral (measure_restrict V (disk s)) (real_total_integrand f) b%:E).
Variables (a r : R).
Hypotheses (ap : 0 <= a) (rp : 0 < r).
Local Notation g z := (a*aer_psi 4 r (t (pos z))).
Local Notation w := (fun z => (N (dz z))^+2).
Local Notation H z := (g z*w z).
Local Notation D z := (r^+2*(a*aer_phi 4 r (t (pos z))*tilt z)).
Local Notation J z :=
  (a*(2*4)*aer_psi 3 r (t (pos z))*(t (pos z)/r^+2)*w z).
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation rad z := (g z*t (pos z)*b z).

(** Source for [aer_failure_radial_disk]: blueprint eq:ce:limitidentities.
    The condition is on the footpoint and includes the boundary. *)
Lemma aer_failure_radial_disk s z : disk s z <-> rho (pos z) <= s.
Proof. by rewrite /preimage /metric_closed_ball /= metric_sym inner_metric_distanceE. Qed.

(** Source for [aer_failure_radial_off]: blueprint eq:ce:limitidentities.
    Both kernels vanish off the disc of their common radius. *)
Lemma aer_failure_radial_off z : ~ disk r z -> r^+2 <= t (pos z).
Proof.
move=> out.
rewrite (ler_sqr (ltW rp) (inner_norm_nonnegative hB _)).
case: (leP r (rho (pos z)))=> // lo.
by exfalso; apply: out; apply/aer_failure_radial_disk; exact: ltW.
Qed.

(** Source for [aer_failure_radial_lower]: blueprint eq:ce:limitidentities.
    Compare with any concentric closed disc of radius at most
    three quarters of the cutoff radius. *)
Lemma aer_failure_radial_lower (s I H0 : R) :
  s <= 3*r/4 -> measure_measurable V (disk s) ->
  raw s w I -> int (fun z => H z) H0 -> a/2*I <= H0.
Proof.
move=> wide meas plain weighted.
have part := real_total_integral_scale (measure_restrict_is_measure var.1 (disk s))
  (a/2) plain.
apply: (aer_restricted_minorant var.1 meas part weighted).
- move=> z near0; apply: (ler_wpM2r (sqr_ge0 _)).
  have sm := le_trans ((aer_failure_radial_disk _ _).1 near0) wide.
  have lo := inner_norm_nonnegative hB (chord (pos z)).
  have bound := aer_phi_inner 3 rp (lerXn2r 2 lo (le_trans lo sm) sm).
  have k0 : (1/2:R) <= 2*4*(7/16)^+3.
    by rewrite !exprS expr0; lra.
  have half : a/2 = a*(1/2) by ring.
  rewrite half /aer_psi.
  exact (ler_wpM2l ap (le_trans k0 (ler_wpM2l (mulr_ge0 (ler0n R 2) (ler0n R 4)) bound))).
move=> z _.
exact (mulr_ge0 (mulr_ge0 ap (andP (aer_psi_bounds 4 r (sqr_ge0 _))).1) (sqr_ge0 _)).
Qed.

Hypothesis meas : measure_measurable V (disk r).

(** Source for [aer_failure_radial_upper]: blueprint eq:ce:limitidentities.
    Both height integrals are bounded by the same moment on
    the closed disc, with absolute coefficients. *)
Theorem aer_failure_radial_upper (I H0 J0 : R) :
  raw r w I -> int (fun z => H z) H0 -> int (fun z => J z) J0 ->
  H0 <= 8*a*I /\ J0 <= 48*a*I.
Proof.
move=> plain hi ji; split.
- have part := real_total_integral_scale (measure_restrict_is_measure var.1 (disk r))
    (8*a) plain.
  apply: (aer_restricted_majorant var.1 meas hi part).
  + move=> z _; apply: (ler_wpM2r (sqr_ge0 _)).
    have bd := (andP (aer_psi_bounds 4 r (sqr_ge0 (rho (pos z))))).2.
    apply: (le_trans (ler_wpM2l ap bd)).
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
  move=> z nz.
  by rewrite (@aer_psi_outside R 4 _ _ isT rp (@aer_failure_radial_off z nz)) mulr0 mul0r.
have part := real_total_integral_scale (measure_restrict_is_measure var.1 (disk r))
  (48*a) plain.
apply: (aer_restricted_majorant var.1 meas ji part).
- move=> z near0; apply: (ler_wpM2r (sqr_ge0 _)).
  have sm := (aer_failure_radial_disk _ _).1 near0.
  have tr := lerXn2r 2 (inner_norm_nonnegative hB _) (ltW rp) sm.
  exact (andP (aer_failure_radial_kernel ap rp (sqr_ge0 _) tr)).2.
move=> z nz.
by rewrite (@aer_psi_outside R 3 _ _ isT rp (@aer_failure_radial_off z nz)) mulr0 !mul0r.
Qed.

(** Source for [aer_failure_radial_tilt]: blueprint eq:ce:limitidentities.
    Extend the tilt by zero to use it as an integrable
    majorant in the height test. *)
Lemma aer_failure_radial_tilt (U0 : R) :
  raw r tilt U0 ->
  exists cost : L -> R, int cost U0 /\
    forall z, measure_support V z ->
      0 <= cost z /\ (t (pos z) < r^+2 -> tilt z <= cost z).
Proof.
move=> ui.
exists (aer_restricted_real (disk r) tilt); split.
- exact ((@aer_restricted_integral R L (disk r) V tilt U0).1
    ((@restricted_integral_zero_extension_iff R L V var.1 (disk r) _ _ meas).1 ui)).
move=> z _; rewrite /aer_restricted_real; case: asboolP=> dz0.
- by split=> //; exact: aer_tube_tilt_nonnegative.
by split=> //; rewrite ltNge (@aer_failure_radial_off z dz0).
Qed.

(** Source for [aer_failure_radial_tilt_upper]: blueprint eq:ce:limitidentities.
    Both energies use the same local tilt integral. The
    derivative of the nearest point map has norm at most two. *)
Theorem aer_failure_radial_tilt_upper (U0 D0 R0 : R) :
  raw r tilt U0 -> int (fun z => D z) D0 -> int (fun z => rad z) R0 ->
  D0 <= a*r^+2*U0 /\ R0 <= 32*a*r^+2*U0.
Proof.
move=> ui di ri; split.
- have part := real_total_integral_scale (measure_restrict_is_measure var.1 (disk r))
    (a*r^+2) ui.
  apply: (aer_restricted_majorant var.1 meas di part).
  + move=> z _.
    have hi := (andP (aer_phi_bounds 4 r (sqr_ge0 (rho (pos z))))).2.
    have le := ler_wpM2l ap hi; rewrite mulr1 in le.
    rewrite [a*r^+2]mulrC -[(r^+2*a)*_]mulrA.
    exact (ler_wpM2l (sqr_ge0 _) (ler_wpM2r (aer_tube_tilt_nonnegative tube z) le)).
  move=> z nz.
  by rewrite (@aer_phi_outside R 4 _ _ isT rp (@aer_failure_radial_off z nz))
    mulr0 mul0r mulr0.
have part := real_total_integral_scale (measure_restrict_is_measure var.1 (disk r))
  (32*a*r^+2) ui.
apply: (aer_restricted_majorant var.1 meas ri part); last first.
  move=> z nz.
  by rewrite (@aer_psi_outside R 4 _ _ isT rp (@aer_failure_radial_off z nz)) mulr0 !mul0r.
move=> z near0; have uz : U (pos z) := set_valP z.
have sy := aer_tube_range tube uz.
have unit := (@aer_failure_radial_unit R n m U S k tube c _ sy).2.
have bound := le_trans (aer_nearest_lengths tube dp _ uz).1 (ler_wpM2l (ler0n R 2) unit).
rewrite mulr1 in bound.
have square := lerXn2r 2 (inner_norm_nonnegative hB _) (ler0n R 2) bound.
have tang := aer_projected_horizontal tube dp u uz.
have diff := (@aer_radial_defect_tilt R n m (aer_tangent_plane surface sy)
  (inc z).2 _ tang).1.
have high := le_trans diff (ler_wpM2l (aer_tube_tilt_nonnegative tube z) square).
have sm := (aer_failure_radial_disk _ _).1 near0.
have tr := lerXn2r 2 (inner_norm_nonnegative hB _) (ltW rp) sm.
have /andP[lo hi] := aer_psi_bounds 4 r (sqr_ge0 (rho (pos z))).
have price := ler_pM (mulr_ge0 ap lo) (sqr_ge0 _) (ler_wpM2l ap hi) tr.
apply: (le_trans (ler_pM (mulr_ge0 (mulr_ge0 ap lo) (sqr_ge0 _))
  (andP (aer_radial_defect_bounds _ _)).1 price high)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FailureRadialDisk.
