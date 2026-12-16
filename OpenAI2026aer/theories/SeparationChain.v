(** OpenAI (2026), Proposition 4.3. Families of majority
    configurations along a chain of interior balls. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation ConfigurationFibre.

From Federer Require Import CoveringFamilyUP.
From OpenAI2026aer Require Import NormalList SeparationOverlap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationChain.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Variables (p : X -> X) (D : X -> Hom E E).
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.

Variable nu : set X -> \bar R.
Hypothesis mm : is_measure nu.
Local Notation maj := (aer_majority_configuration V p D g nu).
Variables (h H delta : R) (Y : metricType R) (psi : Y -> X).
Local Notation A x u := (psi @` (@metric_open_ball R Y x u)).
Hypotheses (hn : 0 <= H) (dp : 0 < delta) (small : 2*H*4^+m*delta < h).

(** Source for [aer_neighbour_matching]: blueprint
    eq:ct:majority-matching. The radius r may be taken to
    be one half the smaller of s and t. *)
Lemma aer_neighbour_matching (x y : Y) (r s t e f : R) (a b : listQ) :
  0 < r -> 2*r <= s -> 2*r <= t -> s <= 4*r -> t <= 4*r ->
  mdist x y <= r ->
  ((h*r^+m)%:E <= nu (A x r))%E ->
  (nu (A x s) <= (H*s^+m)%:E)%E ->
  (nu (A y t) <= (H*t^+m)%:E)%E ->
  maj (A x s) a e delta -> maj (A y t) b f delta ->
  aer_matches a b (e+f).
Proof.
move=> rp rs rt sr tr near lo hi hi' ma mb.
apply: (aer_configuration_overlap mm ma mb).
exact (@aer_separation_overlap R m h H Y X psi nu x y r s t delta
  mm hn dp small rp rs rt sr tr near lo hi hi').
Qed.

Variables (x : nat -> Y) (r s e : nat -> R) (a : nat -> listQ).

(** Source for [aer_majority_chain]: blueprint ct:new-matching
    and eq:ct:motion-budget. The exceptional set need not be
    the same at different steps of the chain. *)
Theorem aer_majority_chain (d : nat) :
  (forall i, (i <= d)%N ->
    (nu (A (x i) (s i)) <= (H*(s i)^+m)%:E)%E /\
    maj (A (x i) (s i)) (a i) (e i) delta) ->
  (forall i, (i < d)%N ->
    [ /\ 0 < r i, 2*r i <= s i <= 4*r i, 2*r i <= s i.+1 <= 4*r i,
      mdist (x i) (x i.+1) <= r i &
      ((h*(r i)^+m)%:E <= nu (A (x i) (r i)))%E ]) ->
  aer_matches (a 0%N) (a d) (\sum_(i < d) (e i+e i.+1)).
Proof.
elim: d=> [|d ih] allcfg pairs.
- by rewrite big_ord0; exact: aer_matches_refl.
have asc i (id : (i <= d)%N) := leq_trans id (leqnSn d).
have before := ih (fun i hi => allcfg i (asc i hi))
  (fun i hi => pairs i (asc i.+1 hi)).
have [rp /andP[rs sr] /andP[rt tr] near lo] := pairs d (ltnSn d).
have [hi ma] := allcfg d (leqnSn d).
have [hi' mb] := allcfg d.+1 (leqnn _).
rewrite big_ord_recr /=.
exact (aer_matches_comp before
  (aer_neighbour_matching rp rs rt sr tr near lo hi hi' ma mb)).
Qed.

(** Source for [aer_majority_next]: blueprint
    eq:ct:node-hypotheses. Compare directly with the root
    configuration after composing all the matchings. *)
Lemma aer_majority_next (u v w : listQ) (i : nat) (D0 f : R) :
  aer_matches u v f -> f <= D0 ->
  aer_matches v w (i.+1%:R*D0) -> aer_matches u w (i.+2%:R*D0).
Proof.
move=> first le last.
apply: (aer_matches_mono (aer_matches_comp first last)).
by rewrite -[i.+2%:R]natr1 mulrDl mul1r addrC lerD2l.
Qed.

(** Source for [aer_majority_bottom]: blueprint eq:ct:bottom-sup.
    Use the support estimate for the local list and the matching
    estimate for the lists along the chain. *)
Lemma aer_majority_bottom (qp : (0 < q)%N) (u v w : listQ)
    (b e0 e1 e2 t : R) (y : R_n R j) :
  aer_list_distance qp u y <= b -> aer_matches u v e0 ->
  aer_matches v w e1 -> b + e0 <= e2 -> e2 + e1 <= t ->
  aer_list_distance qp w y <= t.
Proof.
move=> init uv vw le lt.
apply: (le_trans _ lt).
apply: (le_trans (aer_list_distance_match qp y vw)).
rewrite lerD2r; apply: (le_trans _ le).
exact (le_trans (aer_list_distance_match qp y uv) (lerD init (lexx _))).
Qed.
End SeparationChain.
