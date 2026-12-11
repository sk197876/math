(** Federer (1969), 5.2.1, p. 532, as used in 5.2.14, pp. 552–554:
    elementary laws of the Hölder constant h_delta. It decreases
    under restriction of the domain, it is subadditive for maps into
    an inner product space, it is unchanged by the subtraction of a
    constant vector, and a map with a finite Hölder constant on an
    open set is continuous there. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra.
From Federer Require Import InnerProductUP InnerNorm InnerMetric
  InnerNormInequalities RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP RealPower HolderConstant HolderPowerCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HolderCompare.
Variable R : realType.
Variables X Y X' Y' : metricType R.

(** Source for [holder_constant_compare]: Federer 5.2.1, p. 532,
    h_delta is the least admissible constant, so it is monotone
    with respect to the family of admissible constants. *)
Lemma holder_constant_compare (S : set X) (f : X -> Y) (S' : set X')
    (f' : X' -> Y') (delta : R) :
  (forall c, is_holder_bound S' f' delta c -> is_holder_bound S f delta c) ->
  (holder_constant S f delta <= holder_constant S' f' delta)%E.
Proof.
move=> h.
case hc : (holder_constant S' f' delta)=> [c| |].
- apply: holder_constant_least_finite; apply: h.
  by apply: holder_constant_finite_bound; rewrite hc.
- exact: leey.
- have h0 := holder_constant_nonnegative S' f' delta.
  by rewrite hc in h0.
Qed.
End HolderCompare.

Section HolderLaws.
Variable R : realType.
Variable X : metricType R.
Variable V : lmodType R.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Local Notation W := (inner_metric_space hB).
Local Notation N := (inner_norm hB).

(** Source for [holder_constant_subset]: Federer 5.2.1, p. 532,
    restriction to a smaller domain does not increase h_delta. *)
Lemma holder_constant_subset (S S' : set X) (f : X -> W) (delta : R) :
  S `<=` S' ->
  (holder_constant S f delta <= holder_constant S' f delta)%E.
Proof.
move=> hS; apply: holder_constant_compare=> c [hc hb].
by split=> // x y hx hy; apply: hb; [exact: hS|exact: hS].
Qed.

(** Source for [holder_constant_agree]: Federer 5.2.1, p. 532,
    h_delta(f|S) depends only on the values of f on S. *)
Lemma holder_constant_agree (S : set X) (f g : X -> W) (delta : R) :
  (forall x, S x -> f x = g x) ->
  holder_constant S f delta = holder_constant S g delta.
Proof.
move=> hfg; apply/eqP; rewrite eq_le; apply/andP; split;
  apply: holder_constant_compare=> c [hc hb]; split=> // x y hx hy.
- by rewrite !hfg //; exact: hb.
- by rewrite -!hfg //; exact: hb.
Qed.

(** Source for [holder_constant_shift]: Federer 5.2.14, p. 552,
    subtraction of a constant vector does not change h_delta. *)
Lemma holder_constant_shift (S : set X) (f : X -> W) (v : V) (delta : R) :
  holder_constant S (fun x => (f x - v : W)) delta =
    holder_constant S f delta.
Proof.
have hd x y : mdist (f x - v : W) (f y - v) = mdist (f x) (f y).
  by rewrite !inner_metric_distanceE opprB addrA subrK.
apply/eqP; rewrite eq_le; apply/andP; split;
  apply: holder_constant_compare=> c [hc hb]; split=> // x y hx hy.
- by rewrite hd; exact: hb.
- by rewrite -hd; exact: hb.
Qed.

(** Source for [holder_constant_add]: Federer 5.2.1, p. 532,
    h_delta(f + g) <= h_delta(f) + h_delta(g), by the triangle
    inequality of 1.7.1, p. 28. *)
Lemma holder_constant_add (S : set X) (f g : X -> W) (delta : R) :
  (holder_constant S ((fun x => (f x + g x)%R) : X -> W) delta <=
    holder_constant S f delta + holder_constant S g delta)%E.
Proof.
have hf0 := holder_constant_nonnegative S f delta.
have hg0 := holder_constant_nonnegative S g delta.
case hf : (holder_constant S f delta)=> [a| |]; last 2 first.
- rewrite addye; first exact: leey.
  by apply/eqP=> h; rewrite h in hg0.
- by rewrite hf in hf0.
case hg : (holder_constant S g delta)=> [c| |]; last 2 first.
- by rewrite addey ?leey.
- by rewrite hg in hg0.
have hA : (holder_constant S f delta <= a%:E)%E by rewrite hf.
have hC : (holder_constant S g delta <= c%:E)%E by rewrite hg.
have [ha hfa] := holder_constant_finite_bound hA.
have [hc hgc] := holder_constant_finite_bound hC.
rewrite -EFinD; apply: holder_constant_least_finite.
split; first exact: addr_ge0.
move=> x y hx hy.
have hT := inner_norm_triangle hB (f x - f y) (g x - g y).
have hE : f x + g x - (f y + g y) = (f x - f y) + (g x - g y).
  by rewrite opprD addrACA.
rewrite inner_metric_distanceE hE mulrDl.
apply: le_trans hT _.
exact: lerD (hfa x y hx hy) (hgc x y hx hy).
Qed.

(** Source for [holder_constant_finite_value]: Federer 5.2.1,
    p. 532, a finite Hölder constant is an admissible constant. *)
Lemma holder_constant_finite_value (Z : metricType R) (S : set Z)
    (f : Z -> W) (delta : R) :
  (holder_constant S f delta < +oo)%E ->
  is_holder_bound S f delta (fine (holder_constant S f delta)) /\
  holder_constant S f delta = (fine (holder_constant S f delta))%:E.
Proof.
move=> hlt.
have h0 := holder_constant_nonnegative S f delta.
have hfin : holder_constant S f delta \is a fin_num.
  by rewrite ge0_fin_numE.
split; last exact: esym (fineK hfin).
by apply: holder_constant_finite_bound; rewrite (fineK hfin).
Qed.

Variable U : lmodType R.
Variable C : U -> U -> R.
Hypothesis hC : is_inner_product C.
Local Notation T := (inner_metric_space hC).
Local Notation NU := (inner_norm hC).

(** Source for [holder_constant_class_zero]: Federer 5.2.1,
    p. 532, and 3.1.1, p. 209: a map with finite Hölder constant
    of positive exponent on an open set is of class 0 there. *)
Lemma holder_constant_class_zero (S : set U) (f : U -> W) (delta : R) :
  (forall x, S x -> norm_domain_interior NU S x) -> 0 < delta ->
  (holder_constant (S : set T) (f : T -> W) delta < +oo)%E ->
  norm_class_zero NU N S f.
Proof.
move=> hS hd hfin a ha; split; first exact: hS.
move=> e he.
have [[hc0 hb] _] := holder_constant_finite_value hfin.
set c := fine _ in hc0 hb.
have hc : 0 < c + 1 by rewrite ltr_wpDl.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have [d [hd0 hR]] := holder_positive_power_cutoff hc hd he2.
exists d; split=> // h hah hh.
have hNh : 0 <= NU h := inner_norm_nonnegative hC h.
have hPow := hR (NU h) hNh (ltW hh).
have hBound := hb (a + h) a hah ha.
have hSub : a + h - a = h by rewrite addrAC subrr add0r.
rewrite !inner_metric_distanceE hSub in hBound.
have hP := real_power_nonnegative (NU h) delta.
have hMono : c * real_power (NU h) delta <=
    (c + 1) * real_power (NU h) delta.
  by apply: ler_wpM2r=> //; rewrite lerDl.
apply: le_lt_trans hBound _.
apply: le_lt_trans (le_trans hMono hPow) _.
by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
Qed.
End HolderLaws.
