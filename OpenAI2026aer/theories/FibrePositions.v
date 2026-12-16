(** OpenAI (2026), Lemma 2.7. Positions of the entries
    in the fibres with the prescribed count. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import LocalArea FibreCount ImageComparison.
From OpenAI2026aer Require Import ReferenceWeight TubeComparison.
From Federer Require Import MetricDensities.
From OpenAI2026aer Require Import DensityCount FibreEntries DensityEntries ChartCount.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibrePositions.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).

Variable V : set L -> \bar R.
Variable P : E -> H.
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation d0 := (@upper_metric_density R X m (@local_varifold_weight R n m U V)).
Local Notation points := (@aer_counted_points R n m U V P).
Local Notation fibre y := ([set x | p x = y] `&` points).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Variable psi : T -> E.
Variable q : nat.
Local Notation good := [set x : Y | NT x < 2 /\ count (psi x) = (q%:R)%:E].

(** Source for [aer_fibre_positions]: blueprint lt:config.
    This list is used for all the tests of height on the ball. *)
Definition aer_fibre_positions (a : T -> 'I_q -> X) :=
  forall x, good x -> aer_fibre_entries (fibre (psi x)) d0 (a x).

(** Source for [aer_fibre_positions_exist]: blueprint lt:config.
    A choice on the whole base gives in particular a choice
    on the intermediate parameter ball. *)
Lemma aer_fibre_positions_exist : exists a, aer_fibre_positions a.
Proof.
have [a entries] := aer_density_entries V p P q.
by exists (fun x => a (psi x))=> x [_ eq]; exact (entries _ eq).
Qed.

(** Source for [aer_fibre_positions_count]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The value used for the
    extension of the multiplier off U has no effect on the sum. *)
Lemma aer_fibre_positions_count (a : T -> 'I_q -> X) (u v : X -> R) :
  aer_fibre_positions a -> (forall x, 0 <= u x) ->
  (forall x, U x -> u x = v x) ->
  forall x, good x ->
    aer_chart_count psi (fun y => fine (aer_density_weighted_count V p P u y)) x =
      \sum_i v (a x i).
Proof.
move=> entries un agree x goodx.
have ux : NT x < 4 by apply: (lt_trans goodx.1); rewrite ltr_nat.
have all := entries x goodx.
rewrite (aer_chart_count_on _ _ ux) /aer_density_weighted_count
  (aer_entry_sum all un) /=.
apply: eq_bigr=> i _; exact (agree _ (aer_entry_in all i).2.1).
Qed.
End FibrePositions.
