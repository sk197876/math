(** OpenAI (2026), Lemma 6.2. A common mass bound for each matched entry. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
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
  MatchedEntry DensityCount FibreEntries ListMatching ConfigurationFibre FluxSupport.
From Federer Require Import MeasureRestriction MeasureSplit InnerNormInequalities
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic.
From mathcomp Require Import lra ring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMatches.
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

(** Source for [aer_flux_matches]: blueprint eq:pk:moment-dilation.
    The same lower estimate holds for every entry, including
    each copy of a repeated entry. *)
Lemma aer_flux_matches (A : set X) (u : listQ) (e delta v : R) :
    A `<=` K -> H A = v%:E -> delta <= 1/2 ->
    maj A u e delta ->
    forall i, ((v/2/H0)%:E <= weight
      [set x | A (p x) /\ (NJ (u i-g x) <= e)%R])%E.
Proof.
move=> ak volume small majority i.
pose B := [set x | A (p x) /\ NJ (u i-g x) <= e].
pose Y := A `&` match0 u e.
have pick y : Y y -> exists x, [ /\ counted x, B x & p x = y ].
  move=> [ay [_ [a [ea close]]]].
  have [r near] := aer_matches_sym close.
  have [xy cx] := aer_entry_in ea (r i).
  exists (a (r i)); split=> //; split; last exact (near i).
  by rewrite xy.
have bound := @aer_flux_volume R n m U V p F S K ou integral stationary
  proper ck ks lip Y B (fun y hy => ak _ hy.1) pick.
have cover : A `<=` Y `|` (A `&` ~` match0 u e).
  move=> y ay; case: (pselect (match0 u e y))=> h; [left|right]; by split.
have mm := @hausdorff_measure_is_measure R X m.
have nv := measure_nonnegative mm A.
have short : (delta%:E* H A <= ((1:R)/2)%:E* H A)%E.
  by apply: (lee_wpmul2r nv); rewrite lee_fin.
have high := le_trans (measure_binary_cover mm cover)
  (leeD (lexx _) (le_trans majority short)).
rewrite volume -EFinM mul1r [2^-1* v]mulrC in high.
have eqn : v = v/2+v/2 by field.
rewrite {1}eqn EFinD leeD2rE // in high.
have hp : 0 < H0 by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
have inv : (0 <= (H0^-1)%:E)%E by rewrite lee_fin invr_ge0; exact (ltW hp).
have low := lee_wpmul2l inv (le_trans high bound).
rewrite muleA -!EFinM mulVf ?(gt_eqF hp) // mul1e in low.
by rewrite [v/2/H0]mulrC.
Qed.
End FluxMatches.
