(** Federer (1969), 4.2.26, p. 429: "We conclude that, whenever -oo <= a
    < b <= oo, int*_a^b M^nu<(T)^nu, u, r+> dL^1 r <= Lip(u) ||T||^nu{x:
    a < u(x) < b}".  Federer gives no argument.  This file supplies the
    passage from bounded intervals to extended endpoints: if the upper
    integrals of a nonnegative function over all intervals (a', b') with
    real a < a', b' < b are bounded by B, so is its upper integral over
    (a, b).  The proof exhausts (a, b) by increasing intervals (a_k,
    b_k), a_k = a + 1/(k+1) or -k, b_k = b - 1/(k+1) or k, and applies
    continuity from below of upper integrals (2.4.2, 2.4.6;
    [nonnegative_upper_integral_increasing_bound]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import ExtendedRealOrderTopology ExtendedRealBoundsUP
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral
  MeasureUpperIntegralMonotone IncreasingUpperIntegralBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuIntervalExhaustion.
Variable R:realType.

(** Source for [nu_lower_seq]: Federer 4.2.26, p. 429, "whenever -oo <=
    a < b <= oo"; proof detail supplied: real numbers a_k decreasing to
    the extended number a (a + 1/(k+1) for real a, -k for a = -oo).
    Definition. *)
Definition nu_lower_seq (a : \bar R) (k:nat) : R :=
  if a is x%:E then x+(k.+1%:R)^-1 else -(k%:R).

(** Source for [nu_upper_seq]: Federer 4.2.26, p. 429, as for
    [nu_lower_seq]: real numbers b_k increasing to b (b - 1/(k+1) for
    real b, k for b = oo).  Definition. *)
Definition nu_upper_seq (b : \bar R) (k:nat) : R :=
  if b is y%:E then y-(k.+1%:R)^-1 else k%:R.

(** Source for [nu_inv_succ_gt0]: Federer 4.2.26, p. 429; supporting
    lemma: 1/(k+1) > 0. *)
Lemma nu_inv_succ_gt0 k:0<(k.+1%:R:R)^-1.
Proof. by rewrite invr_gt0 ltr0Sn. Qed.

(** Source for [nu_inv_succ_mono]: Federer 4.2.26, p. 429; supporting
    lemma: 1/(l+1) <= 1/(k+1) for k <= l. *)
Lemma nu_inv_succ_mono k l:(k<=l)%N->(l.+1%:R:R)^-1<=(k.+1%:R)^-1.
Proof. by move=>hkl; rewrite lef_pV2 ?posrE ?ltr0Sn // ler_nat ltnS. Qed.

(** Source for [nu_inv_succ_small]: Federer 4.2.26, p. 429; supporting
    lemma (Archimedes): 1/(k+1) < d for some k whenever d > 0. *)
Lemma nu_inv_succ_small (d:R):0<d->exists k,(k.+1%:R:R)^-1<d.
Proof.
move=>hd; have hd':0<=d^-1 by rewrite invr_ge0 ltW.
have /andP[_ hk]:=truncn_itv hd'.
exists (Num.truncn d^-1); rewrite -[X in _<X]invrK.
by rewrite ltf_pV2 ?posrE ?ltr0Sn ?invr_gt0.
Qed.

(** Source for [nu_lower_seq_gt]: Federer 4.2.26, p. 429; supporting
    lemma: a < a_k. *)
Lemma nu_lower_seq_gt a k:a!=+oo%E->(a<(nu_lower_seq a k)%:E)%E.
Proof.
case: a=>[x|//|] _ /=; last exact: ltNyr.
by rewrite lte_fin ltrDl nu_inv_succ_gt0.
Qed.

(** Source for [nu_upper_seq_lt]: Federer 4.2.26, p. 429; supporting
    lemma: b_k < b. *)
Lemma nu_upper_seq_lt b k:b!=-oo%E->((nu_upper_seq b k)%:E<b)%E.
Proof.
case: b=>[y||//] _ /=; last exact: ltry.
by rewrite lte_fin ltrBlDr ltrDl nu_inv_succ_gt0.
Qed.

(** Source for [nu_lower_seq_mono]: Federer 4.2.26, p. 429; supporting
    lemma: a_k decreases. *)
Lemma nu_lower_seq_mono a k l:(k<=l)%N->nu_lower_seq a l<=nu_lower_seq a k.
Proof.
move=>hkl; case: a=>[x||] /=; first by rewrite lerD2l nu_inv_succ_mono.
  by rewrite lerN2 ler_nat.
by rewrite lerN2 ler_nat.
Qed.

(** Source for [nu_upper_seq_mono]: Federer 4.2.26, p. 429; supporting
    lemma: b_k increases. *)
Lemma nu_upper_seq_mono b k l:(k<=l)%N->nu_upper_seq b k<=nu_upper_seq b l.
Proof.
move=>hkl; case: b=>[y||] /=; last by rewrite ler_nat.
  by rewrite lerD2l lerN2 nu_inv_succ_mono.
by rewrite ler_nat.
Qed.

(** Source for [nu_lower_seq_exists]: Federer 4.2.26, p. 429; supporting
    lemma: a_k -> a, i.e. a_k < r for some k whenever a < r. *)
Lemma nu_lower_seq_exists a (r:R):(a<r%:E)%E->exists k,nu_lower_seq a k<r.
Proof.
case: a=>[x||] /=; last first.
- move=>_; have /andP[_ hk]:=truncn_itv (normr_ge0 r).
  have:=ler_norm (-r); rewrite normrN=>h1.
  by exists (Num.truncn `|r|).+1; lra.
- by [].
rewrite lte_fin=>hxr.
have hd:0<r-x by rewrite subr_gt0.
have [k hk]:=nu_inv_succ_small hd.
by exists k; rewrite -ltrBrDl.
Qed.

(** Source for [nu_upper_seq_exists]: Federer 4.2.26, p. 429; supporting
    lemma: b_k -> b, i.e. r < b_k for some k whenever r < b. *)
Lemma nu_upper_seq_exists b (r:R):(r%:E<b)%E->exists k,r<nu_upper_seq b k.
Proof.
case: b=>[y||] /=; last by [].
  rewrite lte_fin=>hry.
  have hd:0<y-r by rewrite subr_gt0.
  have [k hk]:=nu_inv_succ_small hd.
  by exists k; rewrite ltrBrDr -ltrBrDl.
move=>_; have /andP[_ hk]:=truncn_itv (normr_ge0 r).
have h1:=ler_norm r.
by exists (Num.truncn `|r|).+1; lra.
Qed.

(** Source for [nu_upper_integral_exhaustion]: Federer 4.2.26, p. 429,
    "whenever -oo <= a < b <= oo, int*_a^b ...".  Supporting lemma (proof
    detail supplied): for f >= 0, a bound B on the upper integrals over
    all (a', b') with real a < a', b' < b bounds the upper integral over
    (a, b); continuity from below of upper integrals along the
    increasing intervals (a_k, b_k). *)
Lemma nu_upper_integral_exhaustion (mu:set R->\bar R) (f:R->\bar R)
    (a b : \bar R) (B:R):
  is_measure mu->(forall r,(0<=f r)%E)->(a<b)%E->
  (forall a' b':R,(a<a'%:E)%E->(b'%:E<b)%E->
    (measure_subset_upper_integral mu [set r|(a'%:E<r%:E<b'%:E)%E]
      (partial_function_total f)<=B%:E)%E)->
  (measure_subset_upper_integral mu [set r|(a<r%:E<b)%E]
    (partial_function_total f)<=B%:E)%E.
Proof.
move=>hm hf0 hab hB.
have ha:a!=+oo%E by apply/eqP=>ea; move: hab; rewrite ea ltNge leey.
have hb:b!=-oo%E by apply/eqP=>eb; move: hab; rewrite eb ltNge leNye.
pose ak:=nu_lower_seq a; pose bk:=nu_upper_seq b.
pose F k r : \bar R :=if ak k<r<bk k then f r else 0%E.
pose g r : \bar R :=if (a<r%:E<b)%E then f r else 0%E.
have hin k r:ak k<r<bk k->(a<r%:E<b)%E.
  move=>/andP[h1 h2]; apply/andP; split.
    by apply: lt_trans (nu_lower_seq_gt k ha) _; rewrite lte_fin.
  by apply: lt_trans (nu_upper_seq_lt k hb); rewrite lte_fin.
have hmono k l r:(k<=l)%N->ak k<r<bk k->ak l<r<bk l.
  move=>hkl /andP[h1 h2]; apply/andP; split.
    exact: le_lt_trans (nu_lower_seq_mono a hkl) h1.
  exact: lt_le_trans h2 (nu_upper_seq_mono b hkl).
apply: (@le_trans _ _ (measure_upper_integral mu (partial_function_total g))).
  apply: measure_upper_integral_monotone=>//.
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))=>r _.
  exists (g r), (g r); split; last by [].
  rewrite partial_function_zero_extension_graph /g /=.
  by case: ifP=>h; [left|right].
apply: (nonnegative_upper_integral_increasing_bound hm (F:=F)).
- by move=>k r; rewrite /F; case: ifP.
- move=>k l hkl r; rewrite /F; case: ifP=>h; last by case: ifP.
  by rewrite (hmono _ _ _ hkl h).
- move=>r; rewrite /g; case: ifP=>hr; last first.
    split; last first.
      move=>d hd; apply: hd; exists 0%N=>//; rewrite /F.
      by case: ifP=>// /hin; rewrite hr.
    by move=>_ [k _ <-]; rewrite /F; case: ifP=>// /hin; rewrite hr.
  split; first by move=>_ [k _ <-]; rewrite /F; case: ifP.
  move=>d hd; move: (hr)=>/andP[hr1 hr2].
  have [k1 hk1]:=nu_lower_seq_exists hr1.
  have [k2 hk2]:=nu_upper_seq_exists hr2.
  have hk:ak (maxn k1 k2)<r<bk (maxn k1 k2).
    apply/andP; split.
      exact: le_lt_trans (nu_lower_seq_mono a (leq_maxl k1 k2)) hk1.
    exact: lt_le_trans hk2 (nu_upper_seq_mono b (leq_maxr k1 k2)).
  by apply: hd; exists (maxn k1 k2)=>//; rewrite /F hk.
move=>k; apply: le_trans (hB (ak k) (bk k) (nu_lower_seq_gt k ha)
  (nu_upper_seq_lt k hb)).
apply: measure_upper_integral_monotone=>//.
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=>r _.
exists (F k r), (F k r); split; first by [].
split; last by [].
rewrite partial_function_zero_extension_graph /F /= !lte_fin.
by case: ifP=>h; [left|right].
Qed.

End NuIntervalExhaustion.
