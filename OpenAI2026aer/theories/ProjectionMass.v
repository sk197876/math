(** OpenAI (2026), Lemma 2.3(3)–(4), blueprint st:measures.
    Finiteness of the projected mass on compact sets in the base. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section ProjectionMass.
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

(** Source for [aer_position_continuous]: blueprint st:measures,
    eq:st:measures. The position map on the local bundle is
    continuous. *)
Lemma aer_position_continuous : continuous pos.
Proof.
have incl : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
move=> z Z hz.
exact (incl z (pt @^-1` Z) (@grassmann_bundle_point_continuous R n m (inc z) Z hz)).
Qed.

(** Source for [aer_bundle_support]: blueprint st:measures,
    immediately after eq:st:measures. A point of the support of V
    projects into the support of its weight relative to U. *)
Lemma aer_bundle_support (z : L) : measure_support V z -> K (pos z).
Proof.
move=> sz; split; first exact (set_valP z).
apply: (measure_support_positive_neighborhood (local_varifold_weight_is_measure var)
  (measure_support_specification mu) _).2.
move=> B ob bz.
have pre := (continuousP pos).1 aer_position_continuous B ob.
exact: ((measure_support_positive_neighborhood var.1
  (measure_support_specification V) _).1 sz _ pre bz).
Qed.

(** Source for [aer_weight_on_support]: blueprint st:measures.
    Remove the complement of the support in the bundle before
    projecting to the base. *)
Lemma aer_weight_on_support (B : set X) : mu B = mu (K `&` B).
Proof.
apply: (@measure_null_modification_value R L V var.1 (pos @^-1` B)
  (pos @^-1` (K `&` B)) _ (radon_support_complement_null var.1 var.2)).
move=> z nz; have sz : measure_support V z by apply: contrapT.
by split=> [bz|[_ bz]] //; split; first exact: aer_bundle_support sz.
Qed.

Variable p : X -> X.
Local Notation nu := (measure_pushforward p mu).
Variable S : set X.

(** Source for [aer_proper_on_support]: blueprint st:setting,
    eq:st:proper. The support is taken relative to U. *)
Definition aer_proper_on_support :=
  forall C, compact C -> C `<=` S -> compact (K `&` (p @^-1` C)).

(** Source for [aer_projected_mass_finite]: blueprint st:measures,
    eq:st:measures, and lt:jacobian, item:lt:jac:compare.
    The closure of the set in the base lies in a compact subset of S. *)
Theorem aer_projected_mass_finite (B C : set X) :
  aer_proper_on_support -> compact C -> C `<=` S -> B `<=` C -> nu B < +oo.
Proof.
move=> proper cc cs bc.
have cmp := proper C cc cs.
have base : K `&` (p @^-1` C) `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U _ cmp base.
apply: (le_lt_trans (@measure_mono R X _ (local_varifold_weight_is_measure var)
  (p @^-1` B) (p @^-1` C) (fun x hx => bc _ hx))).
rewrite aer_weight_on_support.
exact: (@radon_compact_finite R L V var.2 _ pre).
Qed.
End ProjectionMass.
