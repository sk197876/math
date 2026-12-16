(** OpenAI (2026), Lemma 2.5. Localise the projected weight
    to a compact part of the base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  HausdorffMeasure MeasureUP MeasureIntegralUP ExtendedRealOrderTopology
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From Federer Require Import MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP.
From Allard Require Import AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalLimitStationary.
From OpenAI2026aer Require Import BorelJacobian.

From Federer Require Import MeasureRestriction CompactFiniteMeasurePushforward
  StructureEuclideanFiniteRadon.
From OpenAI2026aer Require Import ProjectionMass CountIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section ProjectedRadon.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation K := (U `&` measure_support mu).
Hypothesis var : allard_local_varifold V.

Variable p : X -> X.
Local Notation nu := (measure_pushforward p mu).
Variable S : set X.

Variable P : E -> Hom E E.
Hypotheses (proper : @aer_proper_on_support R n m U V p S)
  (smooth : is_norm_class_one_field N N U p P).
Variable B : set X.
Hypotheses (cb : compact B) (bs : B `<=` S).
Local Notation F := (fun z : L => p (pos z)).
Local Notation C := (K `&` (p @^-1` B)).
Local Notation J := (pos @^-1` C).

(** Source for [aer_projected_base_compact]: blueprint eq:st:proper.
    The compact preimage in the bundle need contain only the
    points over the support relative to U. *)
Lemma aer_projected_base_compact : compact J.
Proof.
have cc := proper cb bs.
have cu : C `<=` U by move=> x [[ux _] _].
exact (@allard_local_compact_preimage R n m U _ cc cu).
Qed.

(** Source for [aer_projected_base_restriction]: blueprint
    eq:st:measures. First remove the complement of the support. *)
Lemma aer_projected_base_restriction :
  measure_restrict nu B = measure_pushforward F (measure_restrict V J).
Proof.
apply: funext=> Z.
change (mu (p @^-1` (B `&` Z)) = V (J `&` (F @^-1` Z))).
rewrite (aer_weight_on_support var).
change (V (pos @^-1` (K `&` (p @^-1` (B `&` Z)))) = V (J `&` (F @^-1` Z))).
congr (V _); apply/seteqP; split=> z.
- by move=> [kz [bz zz]]; split=> //; split.
by move=> [[kz bz] zz]; split=> //; split.
Qed.

(** Source for [aer_projected_base_radon]: blueprint st:measures.
    On a compact patch this is the continuous image of a
    finite restriction of the varifold. *)
Theorem aer_projected_base_radon :
  [ /\ is_measure (measure_restrict nu B), is_borel_regular_measure (measure_restrict nu B),
    (measure_restrict nu B setT < +oo)%E & is_radon_measure (measure_restrict nu B) ].
Proof.
rewrite aer_projected_base_restriction.
have cj := aer_projected_base_compact.
have fj := radon_compact_finite var.2 cj.
have bv := radon_borel_regular var.1 var.2.
have cf : continuous F := aer_projected_continuous smooth.
have [mm [br fr]] := @compact_finite_continuous_pushforward R L X V var.1 bv J F
  (@metric_hausdorff R X) cj fj cf.
by split=> //; exact (structure_euclidean_finite_borel_radon mm br fr).
Qed.
End ProjectedRadon.
