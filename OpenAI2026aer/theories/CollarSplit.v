(** OpenAI (2026), Lemma 8.1.
    The two multipliers used in Lemma 8.2. *)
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
From OpenAI2026aer Require Import CentreScale InfluenceMass TubeSelectedEnergy.

From OpenAI2026aer Require Import NormalFrequency TubeTilt TubeMoments InwardBootstrap
  CollarConclusion CollarTotal.

From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import MassLinear CollarReference.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CollarSplit.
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
Local Notation collar := (aer_collar_estimates V S s p qN DZ).
Local Notation wt := (@aer_tube_weight R n m S U Xi D true).
Local Notation ref w Z0 := (is_measure_integral V (real_total_integrand
  (fun z => (r w)^+2 * (a w*aer_phi p (r w) (t (pos z))*wt z))) Z0%:E).
Hypotheses (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S) (p4 : (4 <= p)%N).
Variables (Q C B L0 t0 : R).
Local Notation sig2 w := (real_power (d (r w)) (1/4)).
Local Notation cells w E0 Z0 a0 := (aer_bulk_cells qN B J t0 (d (r w)) (r w) E0 Z0 C a0).

(** Source for [aer_collar_split]: blueprint in:collar,
    eq:in:bulkvariation, eq:in:bulksigned and eq:in:thinmass.
    The test f includes the normalising factor on the bulk.
    Both multipliers use the same partition. *)
Definition aer_collar_split (w E0 R0 Z0 : R) :=
  exists (f : X -> R) (a0 b0 a1 b1 : R),
    let U0 := C*(E0+Z0) in
    let V0 := L0*sig2 w*(E0+R0+Z0) in
    let D0 := Q*(r w)^+2 in
    [ /\ mass f a0 /\ `|a0| <= U0 /\ cells w E0 Z0 a0,
      mass (fun y => m0 w y - f y) b0 /\ `|b0| <= V0,
      mass (fun y => f y*defect y) a1 /\ `|a1| <= D0*U0 &
      mass (fun y => (m0 w y-f y)*defect y) b1 /\ `|b1| <= D0*V0 ].

(** Source for [aer_collar_add_tests]: blueprint in:collar,
    last paragraph. Recombine the two signed integrals without
    taking the absolute value of either measure. *)
Lemma aer_collar_add_tests (f g j : X -> R) (a0 b0 : R) :
  mass f a0 -> mass g b0 ->
  (forall y, j y = f y+g y) -> mass j (a0+b0).
Proof.
move=> fi gi same.
have mm : is_measure nu :=
  measure_pushforward_is_measure P (local_varifold_weight_is_measure integral.1).
have result := aer_mass_linear mm (@hausdorff_measure_is_measure R X m) 1 1 fi gi.
rewrite !mul1r in result.
move: result; congr (aer_mass_excess _ _ _ _ _ _).
by apply: funext=> y; rewrite !mul1r same.
Qed.

Hypotheses (qpos : (0 < qN)%N) (q0 : 0 <= Q) (c1 : 1 <= C)
  (b1 : 1 <= B) (lp : 0 <= L0) (large : L0*(1+C) <= B).

(** Source for [aer_collar_from_split]: blueprint in:collar,
    eq:in:collarestimates, with the multipliers of in:frequency.
    The relative supremum is bounded by the same threshold
    in the two applications. *)
Theorem aer_collar_from_split :
  exists delta, 0 < delta /\ forall D0 C0 B1 w A H0 E0 R0 M J0,
    0 <= C0 -> 1+C0 <= C -> B1 <= B ->
    r w <= 1 -> d (r w) <= delta -> far w ->
    values w A H0 E0 R0 M J0 -> estimates D0 C0 B1 w A H0 ->
    (forall Z0, ref w Z0 -> aer_collar_split w E0 R0 Z0) ->
    collar Q (aer_collar_constant C) (1/4) (2*B) w A H0 E0 R0.
Proof.
have jp : 0 < J by rewrite ltr0n.
have [delta [small result]] := aer_collar_conclusion t0 qpos b1 jp c1 lp large.
exists delta; split=> // D0 C0 B1 w A H0 E0 R0 M J0 c0 c0c bb r1 dd outer val est parts.
have [Z0 [zi le]] := aer_collar_reference_integral dist dp integral proper ck ks
  p4 c0 outer val est.
have [ep rp ai _ _] := val.
have [hp _ _ [/andP[d0 d1] _ high low] _] := est.
have radius := real_exponential_positive laws (-w).
have bound := le_trans le (ler_wpM2r (addr_ge0 (ltW hp) (mulr_ge0 (sqr_ge0 _) ep))
  (ler_wpM2r (sqr_ge0 (r w)) c0c)).
have ll := le_trans low (ler_wpM2r (divr_ge0 (ltW hp) (sqr_ge0 (r w))) bb).
have hh := le_trans high (ler_wpM2r (sqr_ge0 _) bb).
have [abs signed] := result _ _ _ _ _ _ (andb_true_intro (conj d0 dd)) d1
  (andb_true_intro (conj radius r1)) hp ep rp ll hh bound.
destruct (parts _ zi) as [f [a0 [b0 [a1 [b2 [[fi [flo fb]] [gi glo] [ui ulo] [vi vlo]]]]]]].
have eqn := aer_collar_add_tests (j:=fun y => m0 w y) fi gi
  (ltac:(by move=> y; rewrite addrC subrK)).
have same := aer_mass_excess_unique ai eqn.
have div := aer_collar_add_tests (j:=fun y => m0 w y*defect y) ui vi
  (ltac:(by move=> y; rewrite /=; ring)).
have abs0 := abs a0 b0 1 ler01.
rewrite [1*(_*_)]mul1r [1*(_*_)]mul1r [1*(_+_)]mul1r in abs0.
have sl := signed a0 b0 fb glo.
have logid : -log (H0/(r w)^+2) = -2*w-log H0.
  rewrite real_logarithm_ratio ?exprn_gt0 // expr2 real_logarithm_product //
    (real_logarithm_exponential laws); ring.
rewrite logid in sl.
exists (2*(B*sig2 w)),(a1+b2); split=> //.
- rewrite mulrA lexx andbT.
  exact (mulr_ge0 (mulr_ge0 (ler0n R 2) (le_trans ler01 b1)) (real_power_nonnegative _ _)).
- by rewrite same; exact (abs0 flo glo).
- by rewrite same.
exact (abs _ _ _ (mulr_ge0 q0 (sqr_ge0 (r w))) ulo vlo).
Qed.

End CollarSplit.
