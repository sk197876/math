(** OpenAI (2026), Lemma 8.1. The thin part of the collar decomposition. *)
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

From Federer Require Import NormCoordinateSystemUP InnerNormInequalities HilbertFormCompactness.
From OpenAI2026aer Require Import InwardCollarDepth InwardCutoffProfile InwardDual
  InwardChartRadius InwardMultiplier InwardThinMass InwardPartition InwardScales
  ThinError HorizontalError CollarSplit LiftCurvature.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCollar.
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
Variables (Q C : R).
Local Notation sigma w := (aer_inward_sigma (d (r w))).
Local Notation sig2 w := (real_power (d (r w)) (1/4)).
Local Notation cells B t0 w E0 Z0 a0 := (aer_bulk_cells qN B J t0 (d (r w)) (r w) E0 Z0 C a0).
Local Notation lc := (@aer_horizontal_constant R m k).
Local Notation coeff := (aer_thin_coefficient k (4*k+lc)).
Variable f : R -> R.
Local Notation bulk w := (fun y => a w*(r w)^+2*aer_inward_bulk p (r w) (sigma w) f (s y)).
Local Notation dual w := (@aer_inward_bulk_bound R X S s (r w) nu Ha q).


(** Source for [aer_inward_bulk_data]: blueprint eq:in:bulkvariation
    and eq:in:bulksigned. Use one partition of the radial weight
    for the total variation and the signed estimate. *)
Definition aer_inward_bulk_data (B t0 w E0 Z0 : R) :=
  dual w (bulk w) (C*(E0+Z0)) /\
    exists A0, mass (bulk w) A0 /\ cells B t0 w E0 Z0 A0.

Local Notation hA := (@euclidean_inner_productP R m).
Local Notation E1 := (R_n R m).
Local Notation X1 := (inner_metric_space hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GN1 := (inner_norm_real_norm hA).
Variables (A : set X1) (phi : E -> E1) (psi : E1 -> E).
Hypotheses (chart : is_norm_coordinate_system GN GN1 S W A phi psi 2%N)
  (normal : @aer_inward_normal R m n A psi rho) (centre : A 0)
  (ow : open W) (kw : K `<=` W).
Variables (df : R -> R) (M0 : R).
Hypotheses (profile : aer_inward_profile f df M0)
  (mn : (0 < m <= n)%N)
  (tensor : @aer_reference_tensor R n m S Xi)
  (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (c1 : 1 <= C) (qp : 0 < Q).
Local Notation normalized w :=
  (aer_inward_unit (r w) (fun x => defect (psi x)/(Q*(r w)^+2))).
Local Notation parts B L0 t0 w E0 R0 Z0 :=
  (@aer_collar_split R n m U V S s p qN DZ Q C B L0 t0 w E0 R0 Z0).

(** Source for [aer_inward_split]: blueprint eq:in:collarestimates.
    Assemble the actual thin tests with the two bulk bounds.
    The second multiplier is the divergence defect divided by
    its scale. The bulk integral used in the signed cell estimate
    agrees with the one from the total variation bound by
    uniqueness of the signed mass. *)
Theorem aer_inward_split :
  exists t1 delta L0 : R, [ /\ 0 < t1 <= 1, 0 < delta, 0 <= L0 &
    forall B t0 D0 C0 B1 w A0 H0 E0 R0 M J0 Z0,
      r w <= t1 -> d (r w) <= delta -> far w ->
      values w A0 H0 E0 R0 M J0 -> estimates D0 C0 B1 w A0 H0 -> ref w Z0 ->
      normalized w -> aer_inward_bulk_data B t0 w E0 Z0 ->
      parts B L0 t0 w E0 R0 Z0 ].
Proof.
have [mp mn0] := andP mn.
have [t1 [K0 [range one solve]]] := @aer_inward_thin_uniform R n m U V S K k W s rho u
  tube dist F dp integral.1 proper ck ks Xi D stationary mn0 tensor high dh curv
  A phi psi chart normal centre ow kw f df M0 profile p q C mp p4 c1.
have [delta [small sigma0]] := @aer_inward_scales R.
pose L0 := C*K0*coeff.
have lp : 0 <= L0.
  have kn := aer_tube_curvature tube.
  have ln := aer_horizontal_constant_nonnegative m kn.
  have cn := mulr_ge0 (le_trans ler01 c1) (le_trans ler01 one).
  apply: (mulr_ge0 cn); rewrite /aer_thin_coefficient.
  have := sqr_ge0 (2*k); lra.
exists t1,delta,L0; split=> //.
move=> B t0 D0 C0 B1 w A0 H0 E0 R0 M J0 Z0 rt dd outer val est zi norm [bulk0 [a2 [a2i cell]]].
have rp := real_exponential_positive laws (-w).
have ap := real_exponential_positive laws (m%:R*w).
have r1 := le_trans rt (andP range).2.
have [en rn _ _ [ei _ ri _]] := val.
have [_ _ _ [/andP[positive d1] _ _ _] data] := est.
have [hp narrow dh0] := sigma0 _ _ (andb_true_intro (conj positive dd)) d1 r1.
have height x (ux : U x) (sx : measure_support mu x) (tx : t x < (r w)^+2) :=
  ((data x ux tx).2 sx).1.
have thin0 (b : X -> R) (unit : aer_inward_unit (r w) (fun x => b (psi x))) :
    exists A1, mass (fun y => a w*(r w)^+2*(b y*aer_inward_thin p (r w) (sigma w) f (s y))) A1 /\
      `|A1| <= L0*sig2 w*(E0+R0+Z0).
  have [A1 [ai le]] := solve (r w) (sigma w) (a w) (d (r w)) E0 R0 Z0 b
    (andb_true_intro (conj rp rt)) hp narrow (ltW ap) (ltW positive) dh0 en rn
    outer height ei ri zi bulk0 unit.
  exists A1; split=> //.
  by rewrite (aer_inward_sigma_square positive) !mulrA in le; rewrite /L0.
have mm : is_measure nu :=
  measure_pushforward_is_measure P (local_varifold_weight_is_measure integral.1).
have out y (sy : S y) (ny : ~ W y) : (r w)^+2 <= s y.
  by apply: outer=> // ky; apply: ny; exact: kw.
have p3 := leq_trans (erefl true : (3 <= 4)%N) p4.
have [a0 [b0 [a1 [b1 [[ai al] bi ui vi]]]]] :=
  @aer_inward_frequency_parts R m n S W A phi psi chart U s rho u dist normal (r w)
    rp out f df M0 profile p (sigma w) (a w) p3 (ltW ap) nu Ha q
    (C*(E0+Z0)) (L0*sig2 w*(E0+R0+Z0)) bulk0 thin0 mm
    (@hausdorff_measure_is_measure R X m) (fun y => defect y) (Q*(r w)^+2)
    (mulr_gt0 qp (exprn_gt0 2 rp)) norm.
have same := aer_mass_excess_unique ai a2i.
exists (bulk w),a0,b0,a1,b1; split=> //.
by split=> //; split=> //; rewrite same.
Qed.
End InwardCollar.
