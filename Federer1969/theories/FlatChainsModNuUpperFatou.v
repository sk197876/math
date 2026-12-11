(** Federer (1969), 4.2.26, p. 429: "We conclude that, whenever -oo <= a <
    b <= oo, int*_a^b M^nu<(T)^nu, u, r+> dL^1 r <= Lip(u) ||T||^nu{x: a
    < u(x) < b}".  Federer gives no argument; the conclusion passes from
    the estimate of 4.2.1 for the approximating currents R_i to the
    limit.  This file supplies the measure-theoretic step: Fatou's lemma
    for upper integrals over a set A (2.4.2, 2.4.6, 2.4.10), in the form
    "if f <= liminf s_i almost everywhere on A, then int*_A f <= liminf
    int*_A s_i".  The proof applies continuity from below of upper
    integrals ([nonnegative_upper_integral_increasing_bound]) to the
    increasing functions min(f, inf_(i >= k) s_i) on A. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import ExtendedRealOrderTopology ExtendedRealBoundsUP
  CountableOrderIntervals PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialExtendedOrderLoci MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureSubsetIntegral MeasureUpperIntegralMonotone
  IncreasingUpperIntegralBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section NuUpperFatou.
Variable R:realType.
Variable X:choiceType.
Variable mu:set X->\bar R.
Hypothesis hm:is_measure mu.
Variable A:set X.
Variable f:X->\bar R.
Variable s:nat->X->\bar R.
Hypothesis hf0:forall x,0<=f x.
Hypothesis hs0:forall i x,0<=s i x.

(** Source for [nu_fatou_good]: Federer 4.2.26, p. 429, "We conclude";
    proof detail supplied: the set of points of A at which f(x) <=
    liminf s_i(x), in the form "t < f(x) implies t < s_i(x) for all
    large i".  Definition. *)
Definition nu_fatou_good:set X:=[set x|A x->forall t,t<f x->
  exists N:nat,forall i,(N<=i)%N->t<s i x].

(** Source for [nu_fatou_inf]: Federer 2.4.6, p. 84, the functions inf
    {s_i(x): i >= k} of the proof of Fatou's lemma, used for 4.2.26, p.
    429.  Definition. *)
Definition nu_fatou_inf k x : \bar R :=
  ereal_inf [set s i x|i in [set i|(k<=i)%N]].

(** Source for [nu_fatou_step]: Federer 2.4.6, p. 84, as for
    [nu_fatou_inf]; the increasing functions min(f, inf_(i >= k) s_i) on
    the good part of A, f on the rest of A, 0 outside A.  Definition. *)
Definition nu_fatou_step k x : \bar R :=
  if `[<A x>] then (if `[<nu_fatou_good x>] then
    Order.min (f x) (nu_fatou_inf k x) else f x) else 0.

(** Source for [nu_fatou_inf_ge0]: Federer 2.4.6, p. 84; supporting
    lemma: the infima of nonnegative values are nonnegative. *)
Lemma nu_fatou_inf_ge0 k x:0<=nu_fatou_inf k x.
Proof. by apply: le_ereal_inf_tmp=>_ [i _ <-]. Qed.

(** Source for [nu_fatou_inf_le]: Federer 2.4.6, p. 84; supporting
    lemma: inf_(i >= k) s_i(x) <= s_i(x) for i >= k. *)
Lemma nu_fatou_inf_le k i x:(k<=i)%N->nu_fatou_inf k x<=s i x.
Proof. by move=>hki; apply: ereal_inf_lbound; exists i. Qed.

(** Source for [nu_fatou_inf_mono]: Federer 2.4.6, p. 84; supporting
    lemma: inf_(i >= k) s_i(x) increases with k. *)
Lemma nu_fatou_inf_mono k l x:(k<=l)%N->nu_fatou_inf k x<=nu_fatou_inf l x.
Proof.
move=>hkl; apply: le_ereal_inf_tmp=>_ [i hi <-].
by apply: nu_fatou_inf_le; exact: leq_trans hi.
Qed.

(** Source for [nu_fatou_step_sup]: Federer 2.4.6, p. 84, "f <= liminf
    s_i"; supporting lemma: on A the supremum over k of the step
    functions is f, outside A it is 0. *)
Lemma nu_fatou_step_sup x:is_extended_real_supremum
  ((fun k=>nu_fatou_step k x) @` setT) (if `[<A x>] then f x else 0).
Proof.
rewrite /nu_fatou_step; case: (pselect (A x))=>hA; last first.
  rewrite asboolF //; split; first by move=>_ [k _ <-].
  by move=>d hd; apply: hd; exists 0%N.
rewrite asboolT //; case: (pselect (nu_fatou_good x))=>hG; last first.
  rewrite asboolF //; split; first by move=>_ [k _ <-].
  by move=>d hd; apply: hd; exists 0%N.
rewrite asboolT //; split; first by move=>_ [k _ <-]; rewrite ge_min lexx.
move=>d hd; rewrite leNgt; apply/negP=>hdf.
have [q [hdq hqf]]:=@extended_rationals_order_dense R d (f x) hdf.
have [N hN]:=hG hA _ hqf.
have hqI:((ratr q:R)%:E<=nu_fatou_inf N x).
  by apply: le_ereal_inf_tmp=>_ [i hi <-]; apply: ltW; exact: hN.
have:((ratr q:R)%:E<=Order.min (f x) (nu_fatou_inf N x)).
  by rewrite le_min (ltW hqf) hqI.
move=>/le_trans/(_ (hd _ (ex_intro2 _ _ N I erefl))).
by rewrite leNgt hdq.
Qed.

(** Source for [nu_upper_fatou]: Federer 4.2.26, p. 429, "We conclude
    that ... int*_a^b M^nu<(T)^nu, u, r+> dL^1 r <= ...", with Fatou's
    lemma 2.4.6, p. 84, for upper integrals over A (2.4.10, p. 85).
    Supporting lemma (proof detail supplied): if f <= liminf s_i
    almost everywhere on A and int*_A s_i <= B for infinitely many i,
    then int*_A f <= B. *)
Lemma nu_upper_fatou (B:R):
  measure_almost_everywhere mu nu_fatou_good->
  (forall N:nat,exists i,(N<=i)%N/\
    measure_subset_upper_integral mu A (partial_function_total (s i))<=
      B%:E)->
  measure_subset_upper_integral mu A (partial_function_total f)<=B%:E.
Proof.
move=>hG hB.
pose g x : \bar R :=if `[<A x>] then f x else 0.
have hfg:measure_subset_upper_integral mu A (partial_function_total f)<=
    measure_upper_integral mu (partial_function_total g).
  apply: measure_upper_integral_monotone=>//.
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))=>x _.
  exists (g x), (g x); split; last by [].
  rewrite partial_function_zero_extension_graph /g.
  case: (pselect (A x))=>hA; first by left; rewrite asboolT.
  by right; rewrite asboolF.
apply: le_trans hfg _.
apply: (nonnegative_upper_integral_increasing_bound hm
  (F:=nu_fatou_step)).
- move=>k x; rewrite /nu_fatou_step.
  case: (asboolP (A x))=>_ //; case: (asboolP (nu_fatou_good x))=>_ //.
  by rewrite le_min hf0 nu_fatou_inf_ge0.
- move=>k l hkl x; rewrite /nu_fatou_step.
  case: (asboolP (A x))=>_ //; case: (asboolP (nu_fatou_good x))=>_ //.
  by rewrite le_min !ge_min lexx /= (nu_fatou_inf_mono x hkl) orbT.
- exact: nu_fatou_step_sup.
move=>k; have [i [hki hi]]:=hB k.
apply: le_trans hi.
apply: measure_upper_integral_monotone=>//.
apply: (measure_almost_everywhere_mono hm _ hG)=>x hx.
exists (nu_fatou_step k x).
exists (if `[<A x>] then s i x else 0); split; first by [].
split.
  rewrite partial_function_zero_extension_graph.
  case: (pselect (A x))=>hA; first by left; rewrite asboolT.
  by right; rewrite asboolF.
rewrite /nu_fatou_step; case: (asboolP (A x))=>[_|_]; last by [].
case: (asboolP (nu_fatou_good x))=>[_|/(_ hx)//].
by rewrite ge_min (nu_fatou_inf_le x hki) orbT.
Qed.

End NuUpperFatou.
