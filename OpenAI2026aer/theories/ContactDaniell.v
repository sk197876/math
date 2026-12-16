(** OpenAI (2026), Lemma 4.1. The positive and negative
    measures of a Daniell integral on the continuous functions
    of compact support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology normedtype lra.
From Federer Require Import RealMetricBackground GrassmannAbbreviations
  InnerNorm InnerMetric InnerNormedTopology EuclideanInnerProduct
  EuclideanAdditiveGroup EuclideanLebesgueHaar TopologicalBorel
  BorelRegularMeasureUP RadonBorelRegularity MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP MeasureBinaryAddition
  SummableRealFunctionUP StieltjesDistributionFunction.
From Federer Require Import FunctionLatticeUP FunctionLatticeLaws
  FunctionLatticeRegularityUP DaniellIntegralUP DaniellVariationUP
  DaniellVariation DaniellVariationFunctionals DaniellSignedVariationIntegral
  MonotoneDaniellIntegralUP MonotoneDaniellRepresentation
  RegularDaniellRepresentation RealIntegralFunctionalUP
  CompactSupportFunctionUP CompactSupportFunctionLattice
  PositiveLatticeRegularity PositiveDifferenceFunctional
  CompactPositiveRepresentationRadon CompactSupportCountableRadon
  RadonPositiveCompactUniqueness.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactBorelSource.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Daniell.
Variable R : realType.
Variable n : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation V := [the metricType R of X].
Local Notation T := (@setT X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation L := (positive_function_lattice K).
Let hK := @compactly_supported_continuous_functions_lattice R X.
Let hL := @positive_function_lattice_laws R X K hK.
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R V).

(** Source for [aer_contact_part_radon]: blueprint ct:new-conventions.
    On Euclidean space the countable-base case of Federer
    (1969), 2.5.14, applies to the representing measure on
    the positive cone from 2.5.2. *)
Lemma aer_contact_part_radon (P : (X -> R) -> R)
    (hp : is_monotone_daniell_integral L P) :
    is_radon_measure (@monotone_daniell_measure R X L P hL hp).
Proof.
have ne : exists f, L f.
  exists (fun _ => 0); split; first exact (@compactly_supported_zero_function R X).
  by move=> x.
have hm := @monotone_daniell_measure_is_measure R X L P hL hp.
have rep := @monotone_daniell_measure_represents R X L P hL hp.
have regular := @monotone_daniell_measure_lattice_regular R X L P hL hp ne.
have all := @positive_parts_extend_integral_representation R X _ hm K hK P rep.
have [base hb] := @euclidean_countable_open_base R n.
exact (@compact_support_regular_countable_base_radon R X _ _ hm all
  ((@function_lattice_regular_positive_iff R X K _).1 regular) base
  (@metric_hausdorff R V) (@euclidean_locally_compact R n) hb).
Qed.

Variable A : (X -> R) -> R.
Hypothesis da : is_daniell_integral K A.
Let P := @daniell_positive_variation R X K A hK da.
Let Q := @daniell_negative_variation R X K A hK da.
Let hp := @daniell_positive_variation_specification R X K A hK da.
Let hq := @daniell_negative_variation_specification R X K A hK da.
Let dp := @positive_variation_monotone_daniell R X K A P hK da hp.
Let dq := @negative_variation_monotone_daniell R X K A Q hK da hq.

(** Source for [aer_contact_positive_part]: blueprint ct:new-conventions.
    The public representing measure of the positive variation. *)
Definition aer_contact_positive_part :=
  @monotone_daniell_measure R X L P hL dp.

(** Source for [aer_contact_negative_part]: blueprint ct:new-conventions.
    The analogous measure of the negative variation. *)
Definition aer_contact_negative_part :=
  @monotone_daniell_measure R X L Q hL dq.

Local Notation mu := aer_contact_positive_part.
Local Notation nu := aer_contact_negative_part.
Let hm := @monotone_daniell_measure_is_measure R X L P hL dp.
Let hn := @monotone_daniell_measure_is_measure R X L Q hL dq.
Let rm := @aer_contact_part_radon P dp.
Let rn := @aer_contact_part_radon Q dq.
Let pm := @monotone_daniell_measure_represents R X L P hL dp.
Let pn := @monotone_daniell_measure_represents R X L Q hL dq.

(** Source for [aer_contact_daniell_measures]: blueprint ct:new-conventions.
    These are the Radon measures associated with A. Their
    difference agrees with A on all compactly supported tests. *)
Theorem aer_contact_daniell_measures :
    is_measure mu /\ is_radon_measure mu /\
    is_measure nu /\ is_radon_measure nu /\
    forall f, K f -> exists a b : R,
      is_measure_integral mu (real_total_integrand f) a%:E /\
      is_measure_integral nu (real_total_integrand f) b%:E /\ A f = a-b.
Proof.
split; first exact hm.
split; first exact rm.
split; first exact hn.
split; first exact rn.
exact (@daniell_signed_variation_integral R X K A P Q hK da hp hq
  mu nu hm hn pm pn).
Qed.

(** Source for [aer_contact_parts_unique]: blueprint ct:new-conventions.
    Representing either variation on nonnegative tests
    determines the measure on every subset. *)
Theorem aer_contact_parts_unique (u w : measure) :
    is_measure u -> is_radon_measure u -> is_real_integral_functional u L P ->
    is_measure w -> is_radon_measure w -> is_real_integral_functional w L Q ->
    u = mu /\ w = nu.
Proof.
move=> hu ru pu hw rw pw; split; apply: funext.
- exact (@radon_positive_compact_integral_unique R X u mu hu hm ru rm P pu pm).
- exact (@radon_positive_compact_integral_unique R X w nu hw hn rw rn Q pw pn).
Qed.

(** Source for [aer_contact_variation]: blueprint ct:new-conventions.
    The variation measure is the sum of the two parts. *)
Definition aer_contact_variation (S : set X) := (mu S + nu S)%E.

(** Source for [aer_contact_variation_measure]: blueprint ct:new-conventions.
    Both positive measures may have infinite mass here. *)
Lemma aer_contact_variation_measure : is_measure aer_contact_variation.
Proof. exact (measure_binary_addition_is_measure hm hn). Qed.

(** Source for [aer_contact_daniell_value]: blueprint ct:new-conventions.
    On bounded Borel tests and under finite total variation
    this difference extends the given functional. *)
Definition aer_contact_daniell_value (f : X -> R) := value mu f - value nu f.

(** Source for [aer_contact_daniell_test]: blueprint ct:new-conventions.
    For compactly supported continuous tests it already
    agrees with the given functional. *)
Lemma aer_contact_daniell_test f : K f -> aer_contact_daniell_value f = A f.
Proof.
move=> cf.
have [_ [_ [_ [_ signed]]]] := aer_contact_daniell_measures.
have [a [b [ha [hb eq]]]] := signed f cf.
by rewrite /aer_contact_daniell_value (radon_valueP ha) (radon_valueP hb).
Qed.

Hypothesis finite : (aer_contact_variation T < +oo)%E.

(** Source for [aer_contact_parts_finite]: blueprint ct:new-conventions.
    Each part is a finite Borel measure. *)
Theorem aer_contact_parts_finite :
    @aer_contact_finite_measure R V mu /\ @aer_contact_finite_measure R V nu.
Proof.
have m : (mu T <= aer_contact_variation T)%E
  by exact: leeDl (measure_nonnegative hn T).
have n' : (nu T <= aer_contact_variation T)%E
  by exact: leeDr (measure_nonnegative hm T).
split; constructor.
- exact hm.
- exact (@borel_regular_borel_measurable R X mu hm (radon_borel_regular hm rm)).
- exact (le_lt_trans m finite).
- exact hn.
- exact (@borel_regular_borel_measurable R X nu hn (radon_borel_regular hn rn)).
- exact (le_lt_trans n' finite).
Qed.

(** Source for [aer_contact_daniell_mass]: blueprint ct:contact.
    The integral of one is the difference of the two masses. *)
Lemma aer_contact_daniell_mass :
    aer_contact_daniell_value (fun _ => 1) = @aer_contact_signed_mass R V mu nu.
Proof.
have [fm fn] := aer_contact_parts_finite.
have h := @constant_integral R X mu hm (ContactBorelSource.aer_contact_finite fm) 1.
have k := @constant_integral R X nu hn (ContactBorelSource.aer_contact_finite fn) 1.
by rewrite /aer_contact_daniell_value (radon_valueP h) (radon_valueP k) !mul1r.
Qed.
End Daniell.
