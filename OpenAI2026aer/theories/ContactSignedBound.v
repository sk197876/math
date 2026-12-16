(** OpenAI (2026), proof of Proposition 4.3.
    The signed combination on the cube is a Daniell integral.
    Its total variation satisfies the bound of Lemma 4.2. *)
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
  ContactDomination.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SignedBound.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Variable A : (X -> R) -> R.
Variable mu : measure.
Variable b : R.
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu) (bp : 0 < b).
Hypothesis lin : is_linear_functional_on_functions K A.
Hypothesis cmp : forall f, pos f -> `|A f| <= b*value mu f.
Let dm := radon_value_daniell mm rm.
Let vl := @compact_support_vector_lattice R X.

(** Source for [aer_contact_source_daniell]: blueprint eq:st:variation
    and Federer (1969), 2.5.13, p. 106. The bound on
    nonnegative tests also bounds every order interval. *)
Lemma aer_contact_source_daniell : is_daniell_integral K A.
Proof.
apply: (compact_support_order_bounded_daniell (radon_hausdorff rm)
  (radon_locally_compact rm) lin)=> f pf.
exists (b*value mu f)=> g [kg [gp le]].
have hg : pos g by split.
have up := ler_wpM2l (ltW bp)
  (monotone_daniell_integral_monotone dm kg pf.1 le).
exact (le_trans (le_trans (ler_norm (A g)) (@cmp g hg)) up).
Qed.

Local Lemma signed_test f g :
    pos f -> K g -> (forall x, `|g x| <= f x) -> `|A g| <= b*value mu f.
Proof.
move=> [kf fp] kg abs.
have le x : -f x <= g x <= f x by rewrite -ler_norml; exact: abs.
have plus : pos (fun x => f x+g x).
  split; first exact (function_lattice_add vl.1 kf kg).
  move=> x; by have := (andP (le x)).1; lra.
have minus : pos (fun x => f x-g x).
  split; first exact (vector_function_lattice_difference vl kf kg).
  move=> x; by rewrite subr_ge0; exact (andP (le x)).2.
have one := @cmp _ plus.
have two := @cmp _ minus.
rewrite (lin.1 f g kf kg) (radon_value_add mm rm kf kg)
  mulrDr ler_norml in one.
rewrite (@vector_lattice_additive_difference R X K A vl lin.1 f g kf kg)
  (@vector_lattice_additive_difference R X K (value mu) vl
    (monotone_daniell_integral_add dm) f g kf kg)
  mulrBr ler_norml in two.
move/andP: one=> [lo hi]; move/andP: two=> [lo' hi'].
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Source for [aer_contact_source_variation]: blueprint eq:st:variation
    and eq:ct:localized-source. The positive tests f+g and
    f-g give the symmetric order bound with the same constant. *)
Theorem aer_contact_source_variation :
    exists rho, aer_total_variation A rho /\
      forall S, (rho S <= b%:E * mu S)%E.
Proof.
have [rho tv] := aer_total_variation_exists (radon_hausdorff rm)
  (radon_locally_compact rm) aer_contact_source_daniell.
exists rho; split=> //.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
apply: (@aer_contact_set_order R X rho mu mr rr mm rm b bp)=> f pf.
have [a [hi sup]] := aer_total_supremum tv pf.
rewrite (radon_valueP hi) -lee_fin.
apply: (extended_real_supremum_least sup)=> v [g [[kg gf] ->]].
by rewrite lee_fin; exact (@signed_test f g pf kg gf).
Qed.
End SignedBound.
