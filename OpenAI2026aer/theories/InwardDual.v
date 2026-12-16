(** OpenAI (2026), Lemma 8.1. Using the bulk variation for the cutoff error. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassExcess MassLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardDual.
Variables (R : realType) (X : topologicalType) (S : set X) (s : X -> R) (r : R).
Local Notation line := (real_line_metric R).


(** Source for [aer_inward_continuous]: blueprint in:collar.
    Continuity on the open ball in the reference surface,
    expressed by composition with continuous maps into the ball. *)
Definition aer_inward_continuous (f : X -> R) :=
  forall (T : topologicalType) (y : T -> X), continuous y ->
    (forall z, S (y z)) -> (forall z, s (y z) < r^+2) ->
    continuous (fun z => (f (y z) : line)).

Local Notation test := aer_inward_continuous.

(** Source for [aer_inward_continuous_mul]: blueprint eq:in:thinmass. *)
Lemma aer_inward_continuous_mul (f g : X -> R) :
  test f -> test g -> test (fun y => f y*g y).
Proof.
move=> cf cg T y cy into near z.
exact (@continuousM R T _ _ z (cf T y cy into near z) (cg T y cy into near z)).
Qed.

(** Source for [aer_inward_continuous_scale]: blueprint eq:in:thinmass. *)
Lemma aer_inward_continuous_scale (c : R) (f : X -> R) :
  test f -> test (fun y => c*f y).
Proof.
move=> cf; apply: (@aer_inward_continuous_mul (fun _ => c) f _ cf).
by move=> T y _ _ _ z; exact: cvg_cst.
Qed.

(** Source for [aer_inward_continuous_sub]: blueprint eq:in:thinmass. *)
Lemma aer_inward_continuous_sub (f g : X -> R) :
  test f -> test g -> test (fun y => f y-g y).
Proof.
move=> cf cg T y cy into near z.
exact (@continuousB R R^o T _ _ z (cf T y cy into near z) (cg T y cy into near z)).
Qed.

Variables (nu H : set X -> \bar R) (q : R).
Local Notation mass := (aer_mass_excess S nu H q).

(** Source for [aer_inward_bulk_bound]: blueprint eq:in:bulkvariation.
    Use the weighted total variation in its dual form. A test
    dominated by the bulk weight need only be continuous inside
    the ball because the weight vanishes on an outer collar. *)
Definition aer_inward_bulk_bound (w : X -> R) (B : R) :=
  forall (g : X -> R) (b : R), 0 <= b -> test g ->
    (forall y, S y -> `|g y| <= b*w y) ->
    exists A, mass g A /\ `|A| <= b*B.

(** Source for [aer_inward_bulk_multiplier]: blueprint eq:in:bulkvariation.
    Multiplication by a bounded continuous function costs its
    supremum on the support of the weight. *)
Lemma aer_inward_bulk_multiplier (w a : X -> R) (b B : R) :
  aer_inward_bulk_bound w B -> 0 <= b -> test w -> test a ->
  (forall y, S y -> 0 <= w y) ->
  (forall y, S y -> w y <> 0 -> `|a y| <= b) ->
  exists A, mass (fun y => w y*a y) A /\ `|A| <= b*B.
Proof.
move=> var bn cw ca wn cap.
apply: (var _ _ bn (aer_inward_continuous_mul cw ca))=> y sy.
case: (pselect (w y = 0))=> nil; first by rewrite nil mulr0 mul0r normr0.
rewrite normrM (ger0_norm (wn y sy)) mulrC.
exact (ler_wpM2r (wn y sy) (cap y sy nil)).
Qed.

(** Source for [aer_inward_cutoff_mass]: blueprint eq:in:thinmass.
    On the support of the cutoff error the full and bulk weights
    agree. Keep two powers of the collar width in the integrated
    error and allow the same constant as in the other stress terms. *)
Theorem aer_inward_cutoff_mass (p : nat) (h scale L C B : R)
    (div a thin bulk : X -> R) :
  (0 < p)%N -> 0 <= h <= 1 -> 0 <= scale -> 0 <= L ->
  aer_inward_bulk_bound (fun y => scale*bulk y) (C*B) ->
  test div -> test a -> test thin ->
  (forall y, S y -> 0 <= bulk y) ->
  (forall y, S y -> `|div y-a y*thin y| <= L*h^+p.+1*bulk y) ->
  exists A, mass (fun y => scale*div y-scale*(a y*thin y)) A /\
    `|A| <= C*L*h^+2*B.
Proof.
move=> pp /andP[hn hs] sn ln var cd ca ct bn err.
have ce := aer_inward_continuous_sub (@aer_inward_continuous_scale scale _ cd)
  (@aer_inward_continuous_scale scale _ (aer_inward_continuous_mul ca ct)).
have power : h^+p.+1 <= h^+2.
  have two : (2 <= p.+1)%N by [].
  rewrite -[p.+1](subnK two) exprD.
  exact (ler_piMl (sqr_ge0 h) (exprn_ile1 _ hn hs)).
have bound y (sy : S y) :
    `|scale*div y-scale*(a y*thin y)| <= L*h^+2*(scale*bulk y).
  rewrite -mulrBr normrM (ger0_norm sn).
  have le := le_trans (err y sy) (ler_wpM2r (bn y sy) (ler_wpM2l ln power)).
  by rewrite (mulrCA (L*h^+2) scale); exact (ler_wpM2l sn le).
have [A [ai le]] := var _ _ (mulr_ge0 ln (sqr_ge0 h)) ce bound.
exists A; split=> //.
have eqn : L*h^+2*(C*B) = C*L*h^+2*B by ring.
by rewrite eqn in le.
Qed.
End InwardDual.
