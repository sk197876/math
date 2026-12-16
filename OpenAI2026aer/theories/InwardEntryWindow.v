(** OpenAI (2026), Proposition 7.4. Horizontal localisation of an entry over the failed fit *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormMetric TangentConeUP EuclideanSubmanifoldUP
  ModuleQuotient GrassmannSubspaces GrassmannHomogeneousSpace GrassmannDimensionInclusion FiniteCoordinates
  PartialFunctionUP PartialFunctionBasic MetricDensities MetricDensityZeroUnions
  MeasureApproximateTangentUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelFunctionUP MetricSubsetBackground MeasureSupport MeasureSupportLaws RadonSupport.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds AllardLocalVarifolds
  AllardRectifiableVarifolds AllardSetVarifold AllardRectifiableStructure AllardIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalIntegralCut AllardCompactnessStatement
  AllardFiniteTangentProjector AllardLocalWeightRegularity AllardRectifiableSeries
  AllardBesicovitchMeasures AllardLocalVarifoldOpenRestriction.
From Federer Require Import LipschitzUP HausdorffMeasure HausdorffRestrictedLipschitz.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import TypicalPoints CompactSupportWeight.
From mathcomp Require Import lra ring.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import InnerNormInequalities.
From OpenAI2026aer Require Import NearestTube TubeTilt TiltBlock FailedBalls
  FailureCharge FailureTent CurvaturePower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardEntryWindow.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).

Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).

Local Notation hA := (@euclidean_inner_productP R m).
Local Notation T := (R_n R m).
Local Notation Y := (inner_metric_space hA).
Local Notation NT := (inner_norm hA).
Local Notation HT := (@hausdorff_measure R Y m).
Local Notation p S := (@federer1959_nearest_point R n (closure S)).

Variables (horizontal : X -> Y) (failures : set (Y * R)) (j : nat) (a0 C : R).
Variables (S O bad : set X).
Local Notation foot := (fun x : X => horizontal (p S x)).
Local Notation t := (aer_tent failures).
Hypotheses (j2 : (2 <= j)%N) (small : 0 < a0 <= 1) (cp : 0 < C)
  (lip : forall x y, NT (horizontal x-horizontal y) <= N (x-y))
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (room : exists r, 0 < r /\ forall x,
    U x -> measure_support mu x -> bad x -> NT (horizontal x) < r -> O x)
  (height : forall x, O x -> measure_support mu x ->
    N (x-p S x) <= C*(t (horizontal x))^+j).


(** Source for [aer_inward_entry_radius]: blueprint ce:weights,
    between eq:ce:witness and eq:ce:payingweights. At a small
    enough scale the height error is less than a fixed fraction
    of the target radius. *)
Lemma aer_inward_entry_radius :
  exists d, 0 < d /\ forall ell x : R, 0 < ell <= d -> 0 <= x <= 19*ell ->
    C*x^+j <= a0*ell/16.
Proof.
have pos : 0 < C*19^+j by rewrite mulr_gt0 // exprn_gt0.
have ap := (andP small).1.
exists (Num.min 1 (a0/16/(C*19^+j))); split; first by rewrite lt_min ltr01 !divr_gt0.
move=> ell x; rewrite le_min=> /andP[ep /andP[e1 le]] /andP[xp high].
have sq := aer_witness_power (introT andP (conj (ltW ep) e1)) j2.
have boundx := lerXn2r j xp (le_trans xp high) high.
rewrite exprMn in boundx.
apply: (le_trans (ler_wpM2l (ltW cp) boundx)).
rewrite mulrA.
apply: (le_trans (ler_wpM2l (ltW pos) sq)).
rewrite expr2 mulrA [in leRHS]mulrAC.
apply: ler_wpM2r; first exact (ltW ep).
by rewrite mulrC -ler_pdivlMr.
Qed.

(** Source for [aer_inward_entry_window]: blueprint ce:weights,
    between eq:ce:witness and eq:ce:payingweights. The tent at
    the footpoint that required the test is at most twice the
    failed scale. Its Lipschitz bound controls it at both entries. *)
Theorem aer_inward_entry_window :
  exists d, 0 < d /\ forall y w ell,
    NT y < d -> 0 < ell <= d -> t y <= 2*ell ->
    NT (y-w) <= 16*(a0*ell) ->
    forall x, U x -> measure_support mu x -> bad x -> NT (horizontal x-w) <= a0*ell/8 ->
      O x /\ NT (foot x-w) <= a0*ell/4.
Proof.
have [r [rp inside]] := room.
have [b [bp radius]] := aer_inward_entry_radius.
exists (Num.min b (r/20)); split; first by rewrite lt_min bp divr_gt0.
move=> y w ell; rewrite lt_min le_min=> /andP[_ low] /andP[ep /andP[eb er]].
move=> deep close x ux sx bx near.
have step := ler_piMl (ltW ep) (andP small).2.
have gap : NT (horizontal x-y) <= 17*ell.
  have tri := inner_norm_triangle hA (horizontal x-w) (w-y).
  rewrite addrA subrK -[NT (w-y)]inner_normN opprB in tri.
  by lra.
have ox : O x.
  apply: (inside x ux sx bx).
  have tri := inner_norm_triangle hA (horizontal x-y) y.
  rewrite subrK in tri; by lra.
have high : 0 <= t (horizontal x) <= 19*ell.
  have nn := (aer_tent_bounds ler01 bound (horizontal x)).1.
  have le := le_trans (ler_norm _) (aer_tent_lipschitz ler01 bound (horizontal x) y).
  apply/andP; by split=> //; lra.
have error := le_trans (lip x (p S x)) (le_trans (@height x ox sx)
  (radius _ _ (introT andP (conj ep eb)) high)).
split=> //.
have tri := inner_norm_triangle hA (foot x-horizontal x) (horizontal x-w).
rewrite addrA subrK -[NT (foot x-horizontal x)]inner_normN opprB in tri.
have nn := mulr_gt0 (andP small).1 ep.
apply: (le_trans (le_trans tri (lerD error near))).
by lra.
Qed.
End InwardEntryWindow.
