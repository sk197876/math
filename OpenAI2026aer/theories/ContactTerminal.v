(** OpenAI (2026), proof of Proposition 4.3.
    The terminal generation of the recursion. *)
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
  ContactDomination ContactSignedBound ContactMassOrder
  ContactCombination.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Terminal.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Local Notation line := (real_line_metric R).
Local Notation K := (@compactly_supported_continuous_functions R X).
Variables N H rho P Q F : measure.
Variables q C c : R.
Local Notation tau := (@aer_contact_total R X rho P Q).
Local Notation A := (@aer_contact_combination R X N H P Q F q C c).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (rp : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (mf : is_measure F) (rf : is_radon_measure F).
Hypotheses (qp : 0 <= q) (large : 1 <= C) (small : 0 <= c <= 1).
Hypothesis tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho.
Hypothesis far : forall S, (F S <= P S)%E.

(** Source for [aer_contact_terminal]: blueprint eq:ct:node-conclusion.
    A nonnegative test supported in the node is controlled
    by the mass of its controlling measure on that node.
    The chart factor is included on both sides. *)
Theorem aer_contact_terminal (B : set X) (w : X -> line) (a : R) :
    compact B -> continuous w -> 0 <= a ->
    (forall x, 0 <= w x <= 1) -> (forall x, ~ B x -> w x = 0) ->
    `|a*A w| <= (C+3)*fine ((a%:E * tau B)%E).
Proof.
move=> cb cw ap weight_bounds off.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have mt := @aer_contact_total_measure R X rho P Q mr mp mq.
have rt := @aer_contact_total_radon R X rho P Q mr rr mp rp mq rq.
have fin : tau B \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative mt B)) (radon_compact_finite rt cb).
have order := @aer_contact_mass_variation_order R X N H rho q mn rn mh rh qp tv.
have kw : K w.
  split=> //; exact (@real_function_compact_support_in_closed_set R X w B cb
    (compact_closed (radon_hausdorff rn) cb) off).
have bound := @aer_contact_combination_bound R X N H rho P Q F q C c
  mn rn mh rh mr rr mp rp mq rq mf rf qp large small order far w
  (conj kw (fun x => (andP (weight_bounds x)).1)).
have mass := @radon_value_le_measure R X tau mt rt w B 1 kw
  (@radon_compact_measurable R X tau mt rt B cb) ler01
  (fun x => (andP (weight_bounds x)).2) (fun x out => ltac:(by rewrite (off x out))).
rewrite mul1e -(fineK fin) lee_fin in mass.
have cp : 0 <= C+3 by move: large; lra.
rewrite normrM (ger0_norm ap) -(fineK fin) -EFinM /= [(_+_)*(_*_)]mulrCA.
exact (ler_wpM2l ap (le_trans bound (ler_wpM2l cp mass))).
Qed.
End Terminal.
