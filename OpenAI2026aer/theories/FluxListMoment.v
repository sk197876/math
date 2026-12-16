(** OpenAI (2026), Lemma 6.2. The distance moment on one patch. *)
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
  MatchedEntry DensityCount FibreEntries ListMatching ConfigurationFibre FluxMember
  FluxMoment FluxMomentRoot NormalList.
From Federer Require Import MeasureRestriction MeasureSplit InnerNormInequalities
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  RealPower.
From mathcomp Require Import lra ring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxListMoment.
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
Variable qp : (0 < q)%N.
Local Notation dist := (@aer_list_distance R j q qp).
Local Notation pow := (@real_power R).
Local Notation region := (p @^-1` A).

(** Source for [aer_flux_list_moment]: blueprint
    eq:pk:moment-dilation to eq:pk:flux-moments. The
    majority estimate and the distance moment concern
    one list on the same patch. Use the first to bound
    each entry and the second to estimate the integral. *)
Theorem aer_flux_list_moment (a : R) (l k : nat) (X0 d r b t C w : R) :
    8 <= L -> 2* H0 <= L -> (l+5 <= k)%N ->
    0 < z -> 0 < v -> A `<=` K ->
    H A = v%:E -> delta <= 1/2 -> maj A u e delta ->
    0 <= D0 -> D0* e <= L^+(l+4)* z ->
    (forall x y, M x <= M y+D0* NJ (x-y)) ->
    int B a -> (forall x, 0 <= B x) -> a <= L^+2* z^+2 ->
    (forall x, A (p x) -> (M (g x))^+2 <= L^+l* v* B x) ->
    0 < X0 -> 0 < r -> 0 < t <= 3 ->
    r^+m <= L^+k* X0 -> 0 <= b -> b <= L^+k* X0 ->
    measure_measurable weight region -> weight region = b%:E ->
    D0*(C* r* Num.sqrt d) <= L^+k* z ->
    0 <= w -> pow ((r^+m)^-1* w) t^-1 <= C* r* Num.sqrt d ->
    is_measure_integral (measure_restrict weight region)
      (real_total_integrand (fun x => pow (dist u (g x)) t)) w%:E ->
    exists P h, [ /\ int P h, h <= L^+(k*7)* pow z t, forall x, 0 <= P x &
      forall x, A (p x) -> 0 <= M (g x) ->
        forall W, 0 <= W <= L/X0 -> W* pow (M (g x)) t <= P x ].
Proof.
move=> size cost order zp vp ak volume small majority dn tight slope
  ib pos total gaussian xp rp range vol bn mass ma value cap wn root ip.
have l2 := le_trans (ltac:(by rewrite ler_nat) : (2:R) <= 8) size.
have entries := @aer_flux_member R n m U V p F S K ou integral stationary
  proper ck ks lip j q g L z e delta v D0 A u M B a l
  l2 cost zp vp ak volume small majority dn tight slope ib pos total gaussian.
have [big price] := aer_flux_volume_coefficient size xp order.
have bound := aer_flux_entry_coefficient l2 (ltW zp) order.
have [rn moment] := aer_flux_moment_root wn (andP range).1 rp root.
have nn := ltW (exprn_gt0 m rp).
have lp := lt_le_trans (ltr0n R 2) l2.
have cn := ltW (divr_gt0 lp xp).
have en := ltW (mulr_gt0 (ltr0n R 2) (mulr_gt0 (exprn_gt0 (l+4) lp) zp)).
have mm := local_varifold_weight_is_measure integral.1.
rewrite exprM.
exact (@aer_flux_moment R X weight mm j q qp region g u M
  (L^+k) t (2*(L^+(l+4)* z)) z D0 (C* r* Num.sqrt d) (L/X0) b w X0 (r^+m)
  big range (ltW zp) xp cn price en bound bn mass dn rn cap moment nn vol
  ma value ip slope entries).
Qed.
End FluxListMoment.
