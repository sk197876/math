(** OpenAI (2026), Lemma 5.1. Estimate of a nonnegative test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness RadonCompactScalarIntegral FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice VectorVariationSupremum
  ExtendedRealBoundsUP MonotoneDaniellIntegralUP
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  TopologicalBorel BorelRegularMeasureUP RadonBorelRegularity
  MeasureIntegralGraphEquivalence FiniteDominatedNonnegativeIntegral
  RadonPositiveCompactComparison SubgraphRadonMeasureSum
  VariationMeasureIntegral MeasureBinaryAddition MeasureScaleIntegral
  VectorFunctionLattice CompactSupportRieszRepresentation
  FunctionLatticeSeminormUP DaniellIntegralUP CompactDaniellTotalVariation
  CompactUniformNorm DaniellIntegralNegation DaniellIntegralAlgebra.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import TotalVariation MassVariation
  ContactDomination ContactSignedBound ContactMassOrder ContactCombination ExcessHull ExcessJoin ExcessProtection ContactFarRadon.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions MeasureRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessOrder.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Variables N H P Q B : measure.
Variables q C h : R.

(** Source for [aer_excess_upper]: blueprint ex:bottom.
    B is the restriction of the charge to the full
    exceptional set. *)
Definition aer_excess_upper :=
  forall Z, ((2:R)%:E * N Z <= (2*q)%:E * H Z +
    (1+h)%:E * P Z + C%:E * Q Z + (2:R)%:E * B Z)%E.
End ExcessOrder.

Section ExcessSignedOrder.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation measure := (set Y -> \bar R).
Local Notation value := (@radon_value R Y).
Local Notation K := (@compactly_supported_continuous_functions R Y).
Local Notation pos := (positive_function_lattice K).
Local Notation add := (@aer_contact_total R Y).
Variables N H rho P Q : measure.
Variables q C h a : R.
Local Notation tau := (add rho P Q).
Local Notation A := (@aer_contact_combination R Y N H P Q P q C 0).
Local Notation scale := (@measure_scale R Y).
Local Notation upper := (add (scale (2*q) H) (scale (1+h) P) (scale C Q)).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure P) (rp : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (order : @aer_contact_mass_order R Y N H rho q).

(** Source for [aer_excess_signed_order]: blueprint ex:bottom.
    Extend the good-set bound to arbitrary sets. The
    extra cost on E includes the charge of every sheet
    whose projection has deficient rank. *)
Theorem aer_excess_signed_order :
    0 < q -> 0 < C -> 0 <= h ->
    @aer_excess_split R m N H rho P Q q C h a ->
    exists E, [ /\ borel_set E,
      (forall Z, Z `<=` E -> (a%:E * vol Z <= tau Z)%E) &
      @aer_excess_upper R Y N H P Q (measure_restrict tau E) q C h ].
Proof.
move=> qp cp hn [E [be pay good]]; exists E; split=> //.
have mt := @aer_contact_total_measure R Y rho P Q mr mp mq.
have rt := @aer_contact_total_radon R Y rho P Q mr rr mp rp mq rq.
have [me [re _]] := aer_contact_far_restriction mt rt be.
have two := ltr0n R 2.
have tp := mulr_gt0 two qp.
have hp : 0 < 1+h by lra.
have m1 := measure_scale_is_measure mh tp.
have r1 := measure_scale_radon mh rh tp.
have m2 := measure_scale_is_measure mp hp.
have r2 := measure_scale_radon mp rp hp.
have m3 := measure_scale_is_measure mq cp.
have r3 := measure_scale_radon mq rq cp.
have mu := @aer_contact_total_measure R Y _ _ _ m1 m2 m3.
have ru := @aer_contact_total_radon R Y _ _ _ m1 r1 m2 r2 m3 r3.
have bad Z (ze : Z `<=` E) :
    (scale 2 N Z <= upper Z + scale 2 (measure_restrict tau E) Z)%E.
  rewrite /scale /measure_scale /measure_restrict (setIidr ze).
  exact (@aer_excess_order_bad R Y N H rho P Q q C h mh mr mp mq order Z
    (ltW qp) (ltW cp) hn).
exact (@aer_excess_join R Y (scale 2 N) upper (scale 2 (measure_restrict tau E))
  (measure_scale_is_measure mn two) (measure_scale_radon mn rn two) mu ru
  (measure_scale_is_measure me two) (measure_scale_radon me re two) E be good bad).
Qed.
End ExcessSignedOrder.

Section ExcessOrderTest.
Variables (R : realType) (Y : metricType R).
Local Notation measure := (set Y -> \bar R).
Local Notation value := (@radon_value R Y).
Local Notation K := (@compactly_supported_continuous_functions R Y).
Local Notation pos := (positive_function_lattice K).
Local Notation add := (@aer_contact_total R Y).
Variables N H P Q B : measure.
Variables q C h : R.
Local Notation A := (@aer_contact_combination R Y N H P Q P q C 0).
Local Notation scale := (@measure_scale R Y).
Local Notation upper := (add (scale (2*q) H) (scale (1+h) P) (scale C Q)).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (rp : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (me : is_measure B) (re : is_radon_measure B).

(** Source for [aer_excess_order_test]: blueprint ex:bottom.
    All factors are retained when passing to nonnegative
    continuous tests on the compact set of representatives. *)
Theorem aer_excess_order_test f :
    0 < q -> 0 < C -> 0 <= h ->
    @aer_excess_upper R Y N H P Q B q C h ->
    pos f -> A f <= h*value P f + 2*value B f.
Proof.
move=> qp cp hn up pf.
have two := ltr0n R 2.
have tp := mulr_gt0 two qp.
have hp : 0 < 1+h by lra.
have m1 := measure_scale_is_measure mh tp.
have r1 := measure_scale_radon mh rh tp.
have m2 := measure_scale_is_measure mp hp.
have r2 := measure_scale_radon mp rp hp.
have m3 := measure_scale_is_measure mq cp.
have r3 := measure_scale_radon mq rq cp.
have mu := @aer_contact_total_measure R Y _ _ _ m1 m2 m3.
have ru := @aer_contact_total_radon R Y _ _ _ m1 r1 m2 r2 m3 r3.
have high := (@aer_contact_sum_order R Y (scale 2 N) (scale 2 B) upper
  (measure_scale_is_measure mn two) (measure_scale_radon mn rn two)
  (measure_scale_is_measure me two) (measure_scale_radon me re two) mu ru).2 up f pf.
rewrite (@aer_contact_total_test R Y _ _ _ m1 r1 m2 r2 m3 r3 f pf)
  (@aer_contact_test_scale R Y N mn rn _ _ two pf.1)
  (@aer_contact_test_scale R Y H mh rh _ _ tp pf.1)
  (@aer_contact_test_scale R Y P mp rp _ _ hp pf.1)
  (@aer_contact_test_scale R Y Q mq rq _ _ cp pf.1)
  (@aer_contact_test_scale R Y _ me re _ _ two pf.1) in high.
by rewrite /A /aer_contact_combination mul0r addr0; lra.
Qed.
End ExcessOrderTest.
