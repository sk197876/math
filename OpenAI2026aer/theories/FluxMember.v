(** OpenAI (2026), Lemma 6.2. The multiplier at a configuration entry. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground MetricClosedBalls EuclideanClosedBallCompact
  HausdorffMeasure HausdorffSphericalComparison SphericalMetricDensityTheorems
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostBasic MeasureSupport
  RadonMeasureUP MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalVarifoldOpenRestriction.
From OpenAI2026aer Require Import StationaryDensity RegularityStatement.

From mathcomp Require Import ereal finmap.
From Federer Require Import CompactFiniteCover.
From Federer Require Import Hom InnerNorm InnerClassOneCompactLipschitz
  NormDifferentialUP NormClassOneUP LipschitzUP HausdorffRestrictedLipschitz.
From OpenAI2026aer Require Import ProjectionMass CompactSupportWeight
  MatchedEntry DensityCount FibreEntries ListMatching ConfigurationFibre FluxMatches FluxAverage FluxAveragePrice.
From Federer Require Import MeasureRestriction MeasureSplit InnerNormInequalities
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  RealTotalCharacteristicBounds CardinalProductCounterexample.
From mathcomp Require Import lra ring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMember.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R G (pi @^-1` U)) -> \bar R.
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).

Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Variables (p : X -> X) (F : E -> Hom E E) (S K : set X).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E)
  (proper : @aer_proper_on_support R n m U V p S)
  (ck : compact K) (ks : K `<=` S).

Local Notation supp := (U `&` measure_support weight).
Local Notation D := (supp `&` p @^-1` K).
Local Notation counted := (@aer_counted_points R n m U V F).
Local Notation H0 := ((2:R)*64^+m).
Hypothesis lip : forall x y, D x -> D y -> mdist (p x) (p y) <= 64* mdist x y.
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation hJ := (@euclidean_inner_productP R j).
Local Notation NJ := (inner_norm hJ).
Local Notation maj := (@aer_majority_configuration R n m U V p F j q g H).
Local Notation match0 := (@aer_matching_fibre R n m U V p F j q g).
Variables (L z e delta v D0 : R).
Variables (A : set X) (u : listQ) (M : R_n R j -> R) (B : X -> R).
Local Notation int f a := (is_measure_integral weight (real_total_integrand f) a%:E).

(** Source for [aer_flux_member]: blueprint eq:pk:moment-dilation.
    Use the Gaussian lower bound on the same patch on which
    the configuration is chosen. Its reciprocal may cost
    a fixed power of L in the higher moment estimate. *)
Theorem aer_flux_member (a : R) (l : nat) :
    2 <= L -> 2* H0 <= L -> 0 < z -> 0 < v -> A `<=` K ->
    H A = v%:E -> delta <= 1/2 -> maj A u e delta ->
    0 <= D0 -> D0* e <= L^+(l+4)* z ->
    (forall x y, M x <= M y+D0* NJ (x-y)) ->
    int B a -> (forall x, 0 <= B x) -> a <= L^+2* z^+2 ->
    (forall x, A (p x) -> (M (g x))^+2 <= L^+l* v* B x) ->
    forall i, M (u i) <= 2*(L^+(l+4)* z).
Proof.
move=> size cost zp vp ak volume small majority dn tight slope
  ib pos total gaussian i.
have mass := @aer_flux_matches R n m U V p F S K ou integral stationary
  proper ck ks lip j q g A u e delta v ak volume small majority i.
have hp : 0 < H0 by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
have price := aer_flux_average_price size cost hp zp vp.
have lp := lt_le_trans (ltr0n R 2) size.
have cp := divr_gt0 (mulr_gt0 (exprn_gt0 4 lp) (exprn_gt0 2 zp)) vp.
have mm := local_varifold_weight_is_measure integral.1.
have [x [[ax near] low]] := aer_flux_average mm cp mass ib pos
  (le_lt_trans total price).
have cap := aer_flux_average_square (le_trans (ler1n R 2) size) zp vp
  low (gaussian x ax).
apply: le_trans (slope _ (g x)) _.
by rewrite [2*_]mulr_natl mulr2n; exact (lerD cap (le_trans (ler_wpM2l dn near) tight)).
Qed.
End FluxMember.
