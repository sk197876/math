(** OpenAI (2026), Lemmas 8.1 and 8.2.
    The two multipliers used in the inward argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube BaseDistance TubeMoments ProjectionMass.
From mathcomp Require Import ring lra.
From Federer Require Import FiniteCoordinates HomInner HomInnerCoordinates
  InnerNormedTopology EuclideanSubmanifoldUP MeasureBasic MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import RadialWeights TangentTensor TensorDerivative
  RelativeDerivative MeanField ReferenceWeight TubeJacobian IntegralCauchy.
From OpenAI2026aer Require Import FailedBalls NormalFrequency TubeCurvatureMoment
  CurvaturePower CurvatureCharge.
From Federer Require Import RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws HausdorffMeasure LipschitzUP EuclideanBallVolume.
From OpenAI2026aer Require Import RegularityStatement TubeRates
  RelativeHeight FailureTent InitialInfluence CentreData CentreMass
  TubeCurvature PointwiseCurvature TubeBallMass InfluenceTransfer.
From OpenAI2026aer Require Import CentreEstimates.
From Federer Require Import EuclideanHomOperator MeasurePushforward
  TangentConeUP.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import CentreUniform LiftCurvature VariationContinuity
  MassExcess TubeScale TubePositive SelectedBudget InnerEnergy InnerTube.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreScale.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation G := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R G (pt @^-1` U)).
Local Notation pos := (fun z : L => pt (set_val z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Variables (S K W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation len := (fun z : L => N (pos z-P (pos z))).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Hypotheses (dp : is_norm_class_one_field N N U P F)
  (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E).
Local Notation t := (fun x : X => s (P x)).
Local Notation z := (fun x : X => N (x-P x)).
Local Notation carrier := (U `&` measure_support mu).
Local Notation inside r := (carrier `&` [set x | t x < r^+2]).
Local Notation d r := (aer_relative_height carrier t z r).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation disk r := [set y : X | s y < r^+2].
Local Notation ball r := (S `&` disk r).
Variables (Xi : E -> Hom E (Hom E E)) (D : E -> Hom E E).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation h := (aer_mean_field Xi).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation curvature := (fun y => N (h y)+normd y).
Variables (p qN : nat).
Local Notation q := (qN%:R:R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation r w := (exp (-w)).
Local Notation a w := (exp (m%:R*w)).
Local Notation values := (aer_tube_values V s rho u tube F p q).
Local Notation J := ((2+(m+p.-1))%N%:R:R).
Local Notation far w := (forall y, S y -> ~ K y -> (r w)^+2 <= s y).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation nu := (measure_pushforward P mu).
Local Notation mass := (aer_mass_excess S nu Ha q).
Local Notation ON := (@euclidean_operator_norm R n n).
Variable DZ : E -> Hom E E.
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Local Notation defect y := (IP (DZ y) (tau y)-m%:R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation m0 w y := ((r w)^+2 * (a w*aer_phi p (r w) (s y))).
Local Notation g w H0 := (((-2*w-log H0)^+20)^-1).
Local Notation estimates := (aer_centre_estimates V S s rho Xi D p).
Variables (Q c B1 C0 D0 alpha K1 : R).
Local Notation scale := (aer_tube_scale V S W s rho p Xi DZ D q Q D0
  (Q*c) C0 c B1 J alpha ((1+Q)*K1)).

(** Source for [aer_collar_estimates]: blueprint in:collar,
    eq:in:collarestimates. Use the first estimate with one and
    with the divergence defect. The latter has scaled norm at
    most Q times the square of the radius. *)
Definition aer_collar_estimates (w A H0 E0 R0 : R) :=
  exists e B0 : R, [ /\ 0 <= e <= K1*real_power (d (r w)) alpha,
    `|A| <= c*(E0+(r w)^+2*H0)+e*R0,
    2*A <= E0+c*g w H0*(E0+H0)+c*(r w)^+2*H0+e*R0,
    mass (fun y => m0 w y * defect y) B0 &
    `|B0| <= Q*(r w)^+2*(c*(E0+(r w)^+2*H0)+e*R0) ].

(** Source for [aer_centre_scale]: blueprint in:frequency,
    after eq:in:horizontalfrequency. Multiply the coefficient of
    the radial energy by the same norm as the main term. *)
Theorem aer_centre_scale (w A H0 E0 R0 : R) :
  0 <= Q -> estimates D0 C0 B1 w A H0 ->
  (forall y, S y -> W y -> s y < (r w)^+2 ->
    ON (G0 y) <= Q /\ ON (G0 y-tau y) <= Q*(r w)^+2) ->
  aer_collar_estimates w A H0 E0 R0 -> scale w A H0 E0 R0.
Proof.
move=> qp est grad col.
destruct est as [hp ma weighted sizes height].
destruct sizes as [dd dr high low].
have /andP[dp1 d1] := dd.
destruct col as [e [B0 [ee mag signed ib cb]]].
have /andP[ep eb] := ee.
split; [exact hp | exact ma | exact weighted | exact grad | ].
exists (d (r w)), e, (Q*e), B0; split.
- split; [by rewrite (ltW dp1) d1 | exact dr | exact high | exact low | ].
  rewrite -{1}[e]mul1r -mulrDl -mulrA.
  exact (ler_wpM2l (addr_ge0 ler01 qp) eb).
split.
- move=> x ux sx tx; exact ((height x ux tx).2 sx).
split; first exact ep.
split; first exact (mulr_ge0 qp ep).
split; [exact mag | exact signed | exact ib | ].
move: cb; rewrite (mulrC Q ((r w)^+2)) -[(_*Q)*_]mulrA.
by rewrite (mulrDr Q) !(mulrA Q).
Qed.

Variables (d0 d1 : R).
Hypotheses (q0 : 0 <= Q) (dp0 : 0 < d0) (dp1 : 0 < d1)
  (geom : forall w A H0 E0 R0 M J0, r w <= d0 -> far w ->
    values w A H0 E0 R0 M J0 -> estimates D0 C0 B1 w A H0)
  (balls : ball d1 `<=` K)
  (grad : forall w, r w <= d1 ->
    forall y, S y -> W y -> s y < (r w)^+2 ->
    ON (G0 y) <= Q /\ ON (G0 y-tau y) <= Q*(r w)^+2)
  (collar : forall w A H0 E0 R0 M J0, r w <= d1 -> far w ->
    values w A H0 E0 R0 M J0 -> estimates D0 C0 B1 w A H0 ->
    aer_collar_estimates w A H0 E0 R0).

(** Source for [aer_centre_interval]: blueprint in:bootstrap,
    first paragraph of the proof. Fix the centre and the two
    multipliers before passing to logarithmic radii. *)
Theorem aer_centre_interval :
  exists b, 0 <= b /\ (forall w, b <= w -> far w) /\
    forall w A H0 E0 R0 M J0, b <= w ->
      values w A H0 E0 R0 M J0 -> scale w A H0 E0 R0.
Proof.
pose b := Num.max 0 (-log (Num.min d0 d1)).
have sm w : b <= w -> r w <= d0 /\ r w <= d1.
  rewrite /b ge_max=> /andP[_ high].
  apply/andP; rewrite -le_min.
  have lo : 0 < Num.min d0 d1 by rewrite lt_min dp0 dp1.
  by rewrite -[leRHS](real_exponential_logarithm laws lo) real_exponential_order lerNl.
have out : forall w, b <= w -> far w.
  move=> w wb y sy ny.
  have rp : 0 < r w := real_exponential_positive laws _.
  rewrite leNgt; apply/negP=> hy; apply: ny; apply: balls; split=> //.
  exact (lt_le_trans hy (lerXn2r 2 (ltW rp) (ltW dp1) (sm w wb).2)).
exists b; split; first by rewrite /b le_max lexx.
split; first exact out.
move=> w A H0 E0 R0 M J0 wb val.
have [r0 r1] := sm w wb.
have est := geom r0 (out w wb) val.
exact (aer_centre_scale q0 est (@grad w r1)
  (collar r1 (out w wb) val est)).
Qed.
End CentreScale.
