(** OpenAI (2026), Lemma 6.2. Choose the physical comparison radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxRadius.
Variable R : realType.

Variables (h M : R).
Local Notation u := (2*(h+1)* M).
Local Notation A := (80*(h+1)).
Local Notation w := (A* M).
Hypotheses (hn : 0 <= h) (m1 : 1 <= M).

(** Source for [aer_flux_radius_bounds]: blueprint eq:pk:cube-range.
    The scalar estimate is used at five times u. The
    base room is taken at ten times u. *)
Lemma aer_flux_radius_bounds :
    [ /\ 2 <= u, 40* u = w, 2 <= w, 40* M <= w & 1 <= A ].
Proof.
have pos := le_trans ler01 m1.
have nn := mulr_ge0 hn pos.
have step : u = 2*(h* M+M) by ring.
have total : w = 80*(h* M+M) by ring.
rewrite step total.
by move: m1 hn; split; lra.
Qed.

(** Source for [aer_flux_radius_inner]: blueprint eq:pk:cube-range.
    The ball containing the cube lies in the comparison ball. *)
Lemma aer_flux_radius_inner : h* M <= u.
Proof.
have pos := le_trans ler01 m1.
apply: (ler_wpM2r pos); by move: hn; lra.
Qed.

Variables (l s : R).
Local Notation r := (l*(u* s)).
Local Notation v := (5* r/8).
Local Notation a := (10*(u* s)).
Hypotheses (lp : 0 < l) (sp : 0 < s) (room : w* s <= 1).

(** Source for [aer_flux_radius_room]: blueprint eq:pk:cube-range.
    In units of the original chart, four times the base
    room suffices for the application of Lemma 2.7. *)
Lemma aer_flux_radius_room :
    [ /\ 40*(M* s) < 1, h*(M* s) <= 3,
      0 < a <= 1, 4* a = w* s & 20* r <= l*(w* s) ].
Proof.
have [big eqn _ _ _] := aer_flux_radius_bounds.
have mp := lt_le_trans ltr01 m1.
have hn0 := mulr_ge0 hn (ltW (mulr_gt0 mp sp)).
have pos := mulr_gt0 mp sp.
have up := lt_le_trans (ltr0n R 2) big.
have id : w* s = 80*(h*(M* s)+M* s) by ring.
have us : u* s = 2*(h*(M* s)+M* s) by ring.
have le := room; rewrite id in le.
split.
- by lra.
- by lra.
- by rewrite us; lra.
- by rewrite id us; ring.
rewrite mulrCA (ler_pM2l lp) id us.
by lra.
Qed.

(** Source for [aer_flux_radius_patch]: blueprint eq:pk:moment-dilation.
    The physical patch has radius v. It contains the
    closed ball covering all the candidate cubes. *)
Lemma aer_flux_radius_patch :
    [ /\ 0 < r, l* s <= v, l*(h*(M* s)) < v, v <= r & r <= l*(A* M* s) ].
Proof.
have [big eqn _ _ _] := aer_flux_radius_bounds.
have mp := lt_le_trans ltr01 m1.
have hn0 := mulr_ge0 hn (ltW (mulr_gt0 mp sp)).
have pos := mulr_gt0 mp sp.
have up := lt_le_trans (ltr0n R 2) big.
have rp := mulr_gt0 lp (mulr_gt0 up sp).
have rr : v = l*(5*(u* s)/8) by ring.
have us : u* s = 2*(h*(M* s)+M* s) by ring.
have le := ler_wpM2r (ltW sp) big.
split=> //.
- rewrite rr (ler_pM2l lp); lra.
- rewrite rr (ltr_pM2l lp) us; lra.
- by lra.
rewrite (ler_pM2l lp) (ler_pM2r sp) -eqn.
exact (ler_peMl (ltW up) (ler1n R 40)).
Qed.

(** Source for [aer_flux_radius_equalities]: blueprint eq:pk:moment-dilation. *)
Lemma aer_flux_radius_equalities :
    2*(l* a/16) = 2* v /\ l* a/2 = 5* r.
Proof. by split; field. Qed.
End FluxRadius.
