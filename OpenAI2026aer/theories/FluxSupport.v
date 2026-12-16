(** OpenAI (2026), Lemma 6.2. Mass carried by one entry on the good fibres. *)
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
  MatchedEntry DensityCount FibreEntries ListMatching ConfigurationFibre.
From Federer Require Import MeasureRestriction MeasureSplit InnerNormInequalities
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic.
From mathcomp Require Import lra ring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxSupport.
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

(** Source for [aer_flux_volume]: blueprint eq:pk:moment-dilation,
    comparison on each fibre. Keep the Lipschitz bound uniform
    over the patches. No measurability of a choice of one sheet
    on each fibre is needed. *)
Lemma aer_flux_volume (A B : set X) :
    A `<=` K ->
    (forall y, A y -> exists x, [ /\ counted x, B x & p x = y ]) ->
    (H A <= H0%:E * weight B)%E.
Proof.
move=> ak pick.
have cd : compact D := @proper K ck ks.
have cu : D `<=` U by move=> x [[ux _] _].
have lips : is_metric_lipschitz_bound D p 64 by split; [exact (ler0n R 64)|exact lip].
pose Y := D `&` B.
have ysub : Y `<=` D := @subIsetl X D B.
have ys : Y `<=` measure_support weight by move=> x [[[_ sx] _] _].
have cover : A `<=` p @` Y.
  move=> y ay; have [x [cx bx xy]] := pick y ay.
  exists x=> //; split=> //; split.
  - exact (@aer_counted_support R n m U V F integral x cx).
  change (K (p x)); by rewrite xy; exact: ak.
have hm := @hausdorff_measure_is_measure R X m.
have mw := local_varifold_weight_is_measure integral.1.
have small := aer_compact_support_weight ou integral stationary cd cu ysub ys.
have bound := @hausdorff_lipschitz_on_bound R X X D p 64 m Y lips ysub.
have high := le_trans small (measure_mono mw (@subIsetr X D B)).
have c0 : (0 <= H0%:E)%E by rewrite lee_fin mulr_ge0 ?exprn_ge0 ?ler0n.
apply: (le_trans (measure_mono hm cover) (le_trans bound _)).
apply: (le_trans _ (lee_wpmul2l c0 high)).
have half : H0*(1/2) = 64^+m by rewrite mul1r [2*_]mulrC mulfK ?pnatr_eq0.
by rewrite muleA -EFinM half.
Qed.
End FluxSupport.
