(** OpenAI (2026), Lemma 8.1. Summation of the signed mass over the partition. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness MeasureSubsetIntegral
  MeasureIntegralAlmostEquality MeasurePushforward.
From OpenAI2026aer Require Import MassExcess MassLinear ConfigurationSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardMassSum.
Variables (R : realType) (X : choiceType) (S : set X) (nu H : set X -> \bar R).
Hypotheses (mn : is_measure nu) (mh : is_measure H).
Variable q : R.
Local Notation mass := (aer_mass_excess S nu H q).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ref f a := (is_measure_subset_integral H S (real_total_integrand f) a%:E).


(** Source for [aer_inward_projected_surface]: blueprint st:measures.
    A projection with values in the reference surface gives
    a measure carried by that surface. *)
Lemma aer_inward_projected_surface (T : choiceType) (mu : set T -> \bar R) (P : T -> X) :
  is_measure mu -> (forall x, S (P x)) -> measure_almost_everywhere (measure_pushforward P mu) S.
Proof.
move=> mm into.
have nil : P @^-1` (~` S) = set0.
  by apply/seteqP; split=> x out; [exact (out (into x))|case: out].
by rewrite /measure_almost_everywhere /measure_pushforward nil (measure_empty mm).
Qed.

(** Source for [aer_inward_mass_agreement]: blueprint eq:in:bulkvariation.
    Both terms of the mass integral depend only on the values
    on the reference surface. *)
Lemma aer_inward_mass_agreement (f g : X -> R) (a : R) :
  measure_almost_everywhere nu S -> (forall x, S x -> f x = g x) ->
  mass f a -> mass g a.
Proof.
move=> ae same [u [v [iu iv ->]]].
exists u,v; split=> //.
- apply: (measure_integral_almost_equal mn iu).
  apply: (measure_almost_everywhere_mono mn _ ae)=> x sx.
  by exists (f x)%:E; split; apply/real_total_integrand_graph; rewrite ?(same x sx).
apply: (aer_restricted_integral S H _ _).2.
have eqn : aer_restricted_real S g = aer_restricted_real S f.
  by apply: funext=> x; rewrite /aer_restricted_real; case: asboolP=> // sx; rewrite (same x sx).
by rewrite eqn; exact ((aer_restricted_integral S H _ _).1 iv).
Qed.

(** Source for [aer_inward_mass_scale]: blueprint eq:in:bulksigned.
    Restore the scale of a normalised cell test. *)
Lemma aer_inward_mass_scale (f : X -> R) (a c : R) :
  mass f a -> mass (fun x => c*f x) (c*a).
Proof.
move=> action.
have high := aer_mass_linear mn mh c 0 action action.
rewrite mul0r addr0 in high.
move: high; congr (mass _ _).
by apply: funext=> x; rewrite mul0r addr0.
Qed.

(** Source for [aer_inward_mass_sum]: blueprint eq:in:bulksigned.
    The two finite sums are both integrable before taking
    the difference. *)
Theorem aer_inward_mass_sum (k : nat) (f : 'I_k -> X -> R) (a : 'I_k -> R) :
  (forall i, mass (f i) (a i)) ->
  mass (fun x => \sum_i f i x) (\sum_i a i).
Proof.
move=> cells.
have [u iu] := choice cells.
have [v iv] := choice iu.
have first i : int nu (f i) (u i) by have [ok _ _] := iv i.
have second i : ref (f i) (v i) by have [_ ok _] := iv i.
exists (\sum_i u i),(\sum_i v i); split.
- exact (@aer_integral_finite_sum R X nu mn k f u first).
- apply: (aer_restricted_integral S H _ _).2.
  have hi := @aer_integral_finite_sum R X H mh k
    (fun i => aer_restricted_real S (f i)) v
    (fun i => (aer_restricted_integral S H _ _).1 (second i)).
  move: hi; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> x; rewrite /aer_restricted_real; case: asboolP=> // _; rewrite big1.
rewrite mulr_sumr -sumrB.
by apply: eq_bigr=> i _; have [_ _ ok] := iv i.
Qed.

(** Source for [aer_inward_mass_pieces]: blueprint eq:in:bulkvariation.
    Each partition factor need only be defined on the reference
    surface, and the partition identity is needed only on the
    nonzero set of the test. *)
Theorem aer_inward_mass_pieces (k : nat) (theta : 'I_k -> X -> R) (f : X -> R)
    (b : 'I_k -> R) :
  measure_almost_everywhere nu S ->
  (forall x, S x -> f x <> 0 -> \sum_i theta i x = 1) ->
  (forall i, exists a, mass (fun x => theta i x*f x) a /\ `|a| <= b i) ->
  exists a, mass f a /\ `|a| <= \sum_i b i.
Proof.
move=> ae part local.
have [a ha] := choice local.
exists (\sum_i a i); split.
- have total := @aer_inward_mass_sum k (fun i x => theta i x*f x) a (fun i => (ha i).1).
  apply: (aer_inward_mass_agreement ae _ total)=> x sx; rewrite -mulr_suml.
  case: (pselect (f x = 0))=> [->|nz]; first by rewrite mulr0.
  by rewrite (part _ sx nz) mul1r.
apply: (le_trans (ler_norm_sum _ _ _)); by apply: ler_sum=> i _; exact (ha i).2.
Qed.

(** Source for [aer_inward_mass_average]: blueprint eq:in:localscalar.
    Identify the mass excess on the fixed normalised test. *)
Lemma aer_inward_mass_average (f : X -> R) (M a : R) :
  int nu f M -> ref f 1 -> mass f a -> a = M-q.
Proof.
move=> first second total.
have value : mass f (M-q) by exists M,1; rewrite mulr1; split.
exact (aer_mass_excess_unique total value).
Qed.
End InwardMassSum.
