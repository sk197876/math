(** OpenAI (2026), Lemma 8.1. The normalised product for the signed estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From OpenAI2026aer Require Import InwardSignedWeight InwardWeightEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardProduct.
Variables (R : realType) (X : metricType R) (z : X) (l J A B : R).
Variables (theta f : X -> R).
Local Notation inside x := (mdist z x < l).
Hypotheses (lp : 0 < l) (jp : 0 < J) (an : 0 <= A) (bn : 0 <= B)
  (span : forall x, 0 <= theta x <= 1)
  (off : forall x, l <= mdist z x -> theta x = 0)
  (slope : forall x y, l*`|theta x-theta y| <= A*mdist x y)
  (cap : forall x, inside x -> 0 <= f x <= J)
  (diff : forall x y, inside x -> inside y ->
    `|f x-f y|* l <= J*(B*mdist x y)).


(** Source for [aer_inward_product_scale]: blueprint eq:in:bulksigned.
    The two terms in the product rule and the size bound use
    a common normalisation. *)
Definition aer_inward_product_scale := J*(1+A+B).

Local Notation C := aer_inward_product_scale.

(** Source for [aer_inward_product_test]: blueprint eq:sx:signed:weight. *)
Definition aer_inward_product_test (x : X) := theta x*f x / C.

(** Source for [aer_inward_product_bound]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_product_bound : J <= C.
Proof. by apply: (ler_peMr (ltW jp)); move: an bn; lra. Qed.

(** Source for [aer_inward_product_range]: blueprint eq:sx:signed:weight. *)
Lemma aer_inward_product_range x : 0 <= theta x*f x <= J.
Proof.
case: (ltP (mdist z x) l)=> near; last by rewrite (@off x near) mul0r lexx ltW.
have [tn t1] := andP (span x).
have [fn high] := andP (@cap x near).
by rewrite (mulr_ge0 tn fn) /=; exact (le_trans (ler_piMl fn t1) high).
Qed.

(** Source for [aer_inward_product_difference_inside]: blueprint eq:in:bulksigned.
    At the second point the bulk weight is bounded. If the
    first point lies outside the cell, its factor vanishes. *)
Lemma aer_inward_product_difference_inside x y :
  inside y -> `|theta x*f x-theta y*f y|* l <= C*mdist x y.
Proof.
move=> near.
have [fn high] := andP (@cap y near).
have [tn t1] := andP (span x).
have dn := mdist_ge0 x y.
have ln := ltW lp.
have jn := ltW jp.
have left : `|theta x*(f x-f y)|* l <= J*(B*mdist x y).
  case: (ltP (mdist z x) l)=> nx; last first.
    by rewrite (@off _ nx) mul0r normr0 mul0r; exact (mulr_ge0 jn (mulr_ge0 bn dn)).
  rewrite normrM (ger0_norm tn) -mulrA.
  exact (le_trans (ler_piMl (mulr_ge0 (normr_ge0 _) ln) t1) (@diff _ _ nx near)).
have right : `|f y*(theta x-theta y)|* l <= J*(A*mdist x y).
  rewrite normrM (ger0_norm fn) -mulrA [ `|theta x-theta y|* l]mulrC.
  exact (ler_pM fn (mulr_ge0 ln (normr_ge0 _)) high (slope x y)).
have eqn : theta x*f x-theta y*f y = theta x*(f x-f y) + f y*(theta x-theta y) by ring.
rewrite eqn.
apply: (le_trans (ler_wpM2r ln (ler_normD _ _))).
rewrite mulrDl; apply: (le_trans (lerD left right)).
have total : C*mdist x y = J*(B*mdist x y)+J*(A*mdist x y)+J*mdist x y.
  by rewrite /aer_inward_product_scale; ring.
by rewrite total lerDl mulr_ge0.
Qed.

(** Source for [aer_inward_product_difference]: blueprint eq:in:bulksigned.
    Interchange the two endpoints when necessary. The weight
    need satisfy its local estimates only inside the cell. *)
Lemma aer_inward_product_difference x y :
  `|theta x*f x-theta y*f y|* l <= C*mdist x y.
Proof.
case: (ltP (mdist z y) l)=> ny; first exact (aer_inward_product_difference_inside x ny).
case: (ltP (mdist z x) l)=> nx.
- by rewrite distrC (metric_sym x y); exact (aer_inward_product_difference_inside y nx).
have cn := le_trans (ltW jp) aer_inward_product_bound.
by rewrite (@off _ nx) (@off _ ny) !mul0r subrr normr0 mul0r; exact (mulr_ge0 cn (mdist_ge0 _ _)).
Qed.

(** Source for [aer_inward_product_signed]: blueprint eq:sx:signed:weight
    and eq:in:bulksigned. *)
Theorem aer_inward_product_signed :
  aer_inward_signed_weight z l aer_inward_product_test.
Proof.
have cp := lt_le_trans jp aer_inward_product_bound.
constructor.
- move=> x; have [nn le] := andP (aer_inward_product_range x).
  rewrite /aer_inward_product_test (divr_ge0 nn (ltW cp)) /= ler_pdivrMr // mul1r.
  exact (le_trans le aer_inward_product_bound).
- move=> x y; rewrite /aer_inward_product_test.
  exact (aer_inward_ratio_difference cp (aer_inward_product_difference x y)).
by move=> x far; rewrite /aer_inward_product_test (@off _ far) !mul0r.
Qed.

(** Source for [aer_inward_product_recover]: blueprint eq:in:bulksigned.
    Return to the unnormalised measure on the cell. *)
Lemma aer_inward_product_recover x : C*aer_inward_product_test x = theta x*f x.
Proof.
have cp := lt_le_trans jp aer_inward_product_bound.
by rewrite /aer_inward_product_test mulrC divfK ?gt_eqF.
Qed.
End InwardProduct.
