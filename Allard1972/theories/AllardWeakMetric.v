(** Blueprint new:weak_metric, supplementing Allard (1972), 2.6(2)(a),
    printed p. 425.  If D = {d_1, d_2, ...} is the countable subset of K(X)
    of blueprint new:countable_dense and M is a set of Radon measures as in
    Allard 2.6(2)(a), then the weak topology on M is induced by the metric
    rho(mu, nu) = sum_(i >= 1) 2^-i inf {1, |mu(d_i) - nu(d_i)|}; in
    particular every sequence in M has a weakly convergent subsequence.
    The series of nonnegative terms is formalised as the supremum of its
    partial sums. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals ereal topology normedtype lra.
From Federer Require Import MeasureUP RadonMeasureUP FunctionLatticeUP
  FunctionLatticeLaws CompactSupportFunctionUP CompactSupportFunctionLattice
  CountableDefaultEnumeration RealMetricBackground.
From Allard Require Import AllardMeasuresUP AllardMeasures AllardRadonMeasures
  AllardWeakTopology AllardCountableDense AllardMeasureDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MinOne.
Variable R : realType.

(** Source for [min1_ge0]: supporting, in blueprint new:weak_metric,
    0 <= inf {1, x} for 0 <= x. *)
Lemma min1_ge0 (x : R) : 0 <= x -> 0 <= Order.min 1 x.
Proof. by move=> hx; rewrite le_min ler01 hx. Qed.

(** Source for [min1_le1]: supporting, in blueprint new:weak_metric,
    inf {1, x} <= 1. *)
Lemma min1_le1 (x : R) : Order.min 1 x <= 1.
Proof. by rewrite ge_min lexx. Qed.

(** Source for [min1_le]: supporting, in blueprint new:weak_metric,
    inf {1, x} <= x. *)
Lemma min1_le (x : R) : Order.min 1 x <= x.
Proof. by rewrite ge_min lexx orbT. Qed.

(** Source for [min1_triangle]: supporting the triangle inequality of the
    metric of blueprint new:weak_metric: inf {1, z} <= inf {1, x} +
    inf {1, y} whenever 0 <= x, 0 <= y and z <= x + y. *)
Lemma min1_triangle (x y z : R) : 0 <= x -> 0 <= y -> z <= x + y ->
  Order.min 1 z <= Order.min 1 x + Order.min 1 y.
Proof.
move=> hx hy hz; rewrite !minEle.
by case: (leP 1 z)=> h1 /=; case: (leP 1 x)=> h2 /=;
  case: (leP 1 y)=> h3 /=; lra.
Qed.

(** Source for [min1_lt]: supporting, in blueprint new:weak_metric,
    x < e whenever inf {1, x} < e <= 1. *)
Lemma min1_lt (x e : R) : e <= 1 -> Order.min 1 x < e -> x < e.
Proof. by move=> he; rewrite minEle; case: (leP 1 x)=> h /=; lra. Qed.

(** Source for [two_pow_inv_gt0]: supporting, in blueprint new:weak_metric,
    0 < 2^-i. *)
Lemma two_pow_inv_gt0 (i : nat) : 0 < (2 : R) ^- i.
Proof. by rewrite invr_gt0; apply: exprn_gt0; lra. Qed.

(** Source for [geometric_half_sum]: supporting, in blueprint
    new:weak_metric, sum_(i = 1)^n 2^-i = 1 - 2^-n. *)
Lemma geometric_half_sum (n : nat) : \sum_(i < n) (2 : R) ^- i.+1 = 1 - 2 ^- n.
Proof.
elim: n=> [|n ih]; first by rewrite big_ord0 expr0 invr1 subrr.
rewrite big_ord_recr /= ih.
have -> : (2 : R) ^- n.+1 = 2 ^- n / 2 by rewrite exprSr invfM.
lra.
Qed.

(** Source for [two_pow_inv_small]: supporting, in blueprint
    new:weak_metric, 2^-n < e for some n whenever 0 < e. *)
Lemma two_pow_inv_small (e : R) : 0 < e -> exists n, (2 : R) ^- n < e.
Proof.
move=> he; have [n hn] := allard_tent_radius_small he.
exists n.+1; apply: lt_le_trans hn; rewrite /allard_tent_radius.
have h : (n.+1%:R : R) < 2 ^+ n.+1 by rewrite -natrX ltr_nat; exact: ltn_expl.
have hp1 : (0 : R) < n.+1%:R by rewrite ltr0n.
have hp2 : (0 : R) < 2 ^+ n.+1 by apply: exprn_gt0; lra.
by rewrite ltf_pV2 ?posrE.
Qed.

(** Source for [increasing_selection]: supporting the extraction of a
    subsequence in blueprint new:weak_metric: if for all k and N some n >= N
    satisfies P k n, then P k (phi k) for a strictly increasing phi. *)
Lemma increasing_selection (P : nat -> nat -> Prop) :
  (forall k N, exists n, (N <= n)%N /\ P k n) ->
  exists phi : nat -> nat, (forall k, (phi k < phi k.+1)%N) /\ forall k,
    P k (phi k).
Proof.
move=> h.
have h' : forall k N, {n | (N <= n)%N /\ P k n}
  by move=> k N; apply: cid; exact: h.
pose s k N := proj1_sig (h' k N).
have hs k N : (N <= s k N)%N /\ P k (s k N) := proj2_sig (h' k N).
pose phi := fix f (k : nat) : nat :=
  if k is k'.+1 then s k (f k').+1 else s 0%N 0%N.
exists phi; split.
- by move=> k; exact: (hs k.+1 (phi k).+1).1.
- by case=> [|k]; [exact: (hs 0%N 0%N).2 | exact: (hs k.+1 (phi k).+1).2].
Qed.

End MinOne.

Section WeakMetric.
Variable R : realType.
Variable X : topologicalType.
Variable d : nat -> X -> R.

(** Source for [allard_weak_metric_term]: blueprint new:weak_metric: the
    term of index i is 2^-(i + 1) inf {1, |mu(d i) - nu(d i)|}, the term
    2^-j inf {1, |mu(d_j) - nu(d_j)|} of rho(mu, nu) with j = i + 1 and
    d_j = d i. *)
Definition allard_weak_metric_term (mu nu : set X -> \bar R) (i : nat) : R :=
  2 ^- i.+1 * Order.min 1 `|radon_value mu (d i) - radon_value nu (d i)|.

(** Source for [allard_weak_metric_partial]: blueprint new:weak_metric: the
    partial sums of the series defining rho(mu, nu). *)
Definition allard_weak_metric_partial (mu nu : set X -> \bar R) (n : nat) : R :=
  \sum_(i < n) allard_weak_metric_term mu nu i.

(** Source for [allard_weak_metric]: blueprint new:weak_metric:
    rho(mu, nu) = sum_(i >= 1) 2^-i inf {1, |mu(d_i) - nu(d_i)|}, the sum of
    a series of nonnegative terms, that is the supremum of its partial
    sums. *)
Definition allard_weak_metric (mu nu : set X -> \bar R) : R :=
  sup [set allard_weak_metric_partial mu nu n | n in [set: nat]].

(** Source for [allard_weak_metric_term_ge0]: supporting blueprint
    new:weak_metric: the terms of rho are nonnegative. *)
Lemma allard_weak_metric_term_ge0 mu nu i :
  0 <= allard_weak_metric_term mu nu i.
Proof.
by apply: mulr_ge0; [exact: ltW (two_pow_inv_gt0 _ _) | exact: min1_ge0].
Qed.

(** Source for [allard_weak_metric_term_le]: supporting blueprint
    new:weak_metric: the term of index i is at most 2^-(i + 1). *)
Lemma allard_weak_metric_term_le mu nu i :
  allard_weak_metric_term mu nu i <= 2 ^- i.+1.
Proof.
rewrite /allard_weak_metric_term -[t in _ <= t]mulr1.
by apply: ler_wpM2l; [exact: ltW (two_pow_inv_gt0 _ _) | exact: min1_le1].
Qed.

(** Source for [allard_weak_metric_term_sym]: supporting the symmetry of
    rho in blueprint new:weak_metric. *)
Lemma allard_weak_metric_term_sym mu nu i :
  allard_weak_metric_term mu nu i = allard_weak_metric_term nu mu i.
Proof. by rewrite /allard_weak_metric_term distrC. Qed.

(** Source for [allard_weak_metric_term_triangle]: supporting the triangle
    inequality of rho in blueprint new:weak_metric. *)
Lemma allard_weak_metric_term_triangle mu nu la i :
  allard_weak_metric_term mu nu i <=
    allard_weak_metric_term mu la i + allard_weak_metric_term la nu i.
Proof.
rewrite /allard_weak_metric_term -mulrDr.
apply: ler_wpM2l; first exact: ltW (two_pow_inv_gt0 _ _).
by apply: min1_triangle;
  [exact: normr_ge0 | exact: normr_ge0 | exact: ler_distD].
Qed.

(** Source for [allard_weak_metric_term_bound]: supporting blueprint
    new:weak_metric: the term of index i is at most 2^-(i + 1) e whenever
    |mu(d_(i + 1)) - nu(d_(i + 1))| <= e. *)
Lemma allard_weak_metric_term_bound mu nu i e :
  `|radon_value mu (d i) - radon_value nu (d i)| <= e ->
  allard_weak_metric_term mu nu i <= 2 ^- i.+1 * e.
Proof.
move=> hle; apply: ler_wpM2l; first exact: ltW (two_pow_inv_gt0 _ _).
exact: le_trans (min1_le _) hle.
Qed.

(** Source for [allard_weak_metric_partialS]: supporting blueprint
    new:weak_metric: the recursion of the partial sums. *)
Lemma allard_weak_metric_partialS mu nu n :
  allard_weak_metric_partial mu nu n.+1 =
    allard_weak_metric_partial mu nu n + allard_weak_metric_term mu nu n.
Proof. by rewrite /allard_weak_metric_partial big_ord_recr. Qed.

(** Source for [allard_weak_metric_partial_ge0]: supporting blueprint
    new:weak_metric: the partial sums are nonnegative. *)
Lemma allard_weak_metric_partial_ge0 mu nu n :
  0 <= allard_weak_metric_partial mu nu n.
Proof. by apply: sumr_ge0=> i _; exact: allard_weak_metric_term_ge0. Qed.

(** Source for [allard_weak_metric_partial_shift]: supporting blueprint
    new:weak_metric: s_m <= s_(m + k) <= s_m + 2^-m - 2^-(m + k) for the
    partial sums s. *)
Lemma allard_weak_metric_partial_shift mu nu m k :
  allard_weak_metric_partial mu nu m <=
    allard_weak_metric_partial mu nu (m + k) <=
    allard_weak_metric_partial mu nu m + (2 ^- m - 2 ^- (m + k)).
Proof.
elim: k=> [|k ih]; first by rewrite addn0 subrr addr0 lexx.
move/andP: ih=> [h1 h2].
rewrite addnS allard_weak_metric_partialS.
have h3 := @allard_weak_metric_term_ge0 mu nu (m + k).
have h4 := @allard_weak_metric_term_le mu nu (m + k).
have h5 : (2 : R) ^- (m + k).+1 = 2 ^- (m + k) / 2 by rewrite exprSr invfM.
rewrite h5 in h4 *.
by apply/andP; split; lra.
Qed.

(** Source for [allard_weak_metric_partial_mono]: supporting blueprint
    new:weak_metric: the partial sums are nondecreasing. *)
Lemma allard_weak_metric_partial_mono mu nu m n : (m <= n)%N ->
  allard_weak_metric_partial mu nu m <= allard_weak_metric_partial mu nu n.
Proof.
move=> hmn; rewrite -(subnKC hmn).
by have /andP [h _] := @allard_weak_metric_partial_shift mu nu m (n - m).
Qed.

(** Source for [allard_weak_metric_partial_tail]: supporting blueprint
    new:weak_metric: s_m <= s_n + 2^-n for all m and n. *)
Lemma allard_weak_metric_partial_tail mu nu m n :
  allard_weak_metric_partial mu nu m <=
    allard_weak_metric_partial mu nu n + 2 ^- n.
Proof.
have h0 := ltW (@two_pow_inv_gt0 R n).
case: (leqP m n)=> hmn.
- by have := @allard_weak_metric_partial_mono mu nu m n hmn; lra.
- rewrite -(subnKC (ltnW hmn)).
  have /andP [_ h] := @allard_weak_metric_partial_shift mu nu n (m - n).
  by have := ltW (@two_pow_inv_gt0 R (n + (m - n))); lra.
Qed.

(** Source for [allard_weak_metric_ubound]: supporting blueprint
    new:weak_metric: the partial sums are bounded by 1. *)
Lemma allard_weak_metric_ubound mu nu :
  has_ubound [set allard_weak_metric_partial mu nu n | n in [set: nat]].
Proof.
exists 1=> _ [m _ <-].
have := @allard_weak_metric_partial_tail mu nu m 0.
by rewrite {2}/allard_weak_metric_partial big_ord0 expr0 invr1 add0r.
Qed.

(** Source for [allard_weak_metric_ge_partial]: supporting blueprint
    new:weak_metric: every partial sum is at most rho(mu, nu). *)
Lemma allard_weak_metric_ge_partial mu nu n :
  allard_weak_metric_partial mu nu n <= allard_weak_metric mu nu.
Proof. by apply: (ub_le_sup (@allard_weak_metric_ubound mu nu)); exists n. Qed.

(** Source for [allard_weak_metric_le_tail]: supporting blueprint
    new:weak_metric: rho(mu, nu) <= s_n + 2^-n. *)
Lemma allard_weak_metric_le_tail mu nu n :
  allard_weak_metric mu nu <= allard_weak_metric_partial mu nu n + 2 ^- n.
Proof.
apply: ge_sup; first by exists (allard_weak_metric_partial mu nu 0), 0%N.
by move=> _ [m _ <-]; exact: allard_weak_metric_partial_tail.
Qed.

(** Source for [allard_weak_metric_ge0]: blueprint new:weak_metric:
    0 <= rho(mu, nu). *)
Lemma allard_weak_metric_ge0 mu nu : 0 <= allard_weak_metric mu nu.
Proof.
exact: le_trans (@allard_weak_metric_partial_ge0 mu nu 0)
  (@allard_weak_metric_ge_partial mu nu 0).
Qed.

(** Source for [allard_weak_metric_term_le_metric]: supporting blueprint
    new:weak_metric: every term is at most rho(mu, nu). *)
Lemma allard_weak_metric_term_le_metric mu nu i :
  allard_weak_metric_term mu nu i <= allard_weak_metric mu nu.
Proof.
apply: (le_trans _ (@allard_weak_metric_ge_partial mu nu i.+1)).
rewrite allard_weak_metric_partialS.
by have := @allard_weak_metric_partial_ge0 mu nu i; lra.
Qed.

(** Source for [allard_weak_metric_refl]: blueprint new:weak_metric:
    rho(mu, mu) = 0. *)
Lemma allard_weak_metric_refl mu : allard_weak_metric mu mu = 0.
Proof.
apply/eqP; rewrite eq_le allard_weak_metric_ge0 andbT.
apply: ge_sup; first by exists (allard_weak_metric_partial mu mu 0), 0%N.
move=> _ [n _ <-]; rewrite /allard_weak_metric_partial big1 // => i _.
by rewrite /allard_weak_metric_term subrr normr0 minEle ler10 /= mulr0.
Qed.

(** Source for [allard_weak_metric_sym]: blueprint new:weak_metric:
    rho(mu, nu) = rho(nu, mu). *)
Lemma allard_weak_metric_sym mu nu :
  allard_weak_metric mu nu = allard_weak_metric nu mu.
Proof.
have e : allard_weak_metric_partial mu nu = allard_weak_metric_partial nu mu.
  by apply: funext=> n; apply: eq_bigr=> i _;
    exact: allard_weak_metric_term_sym.
by rewrite /allard_weak_metric e.
Qed.

(** Source for [allard_weak_metric_triangle]: blueprint new:weak_metric:
    rho(mu, nu) <= rho(mu, la) + rho(la, nu). *)
Lemma allard_weak_metric_triangle mu nu la :
  allard_weak_metric mu nu <=
    allard_weak_metric mu la + allard_weak_metric la nu.
Proof.
apply: ge_sup; first by exists (allard_weak_metric_partial mu nu 0), 0%N.
move=> _ [n _ <-].
apply: (le_trans _ (lerD (@allard_weak_metric_ge_partial mu la n)
  (@allard_weak_metric_ge_partial la nu n))).
rewrite /allard_weak_metric_partial -big_split /=.
by apply: ler_sum=> i _; exact: allard_weak_metric_term_triangle.
Qed.

(** Source for [allard_weak_metric_coord]: supporting blueprint
    new:weak_metric: |mu(d_(i + 1)) - nu(d_(i + 1))| < e whenever
    0 < e <= 1 and rho(mu, nu) < 2^-(i + 1) e. *)
Lemma allard_weak_metric_coord mu nu i e : 0 < e <= 1 ->
  allard_weak_metric mu nu < 2 ^- i.+1 * e ->
  `|radon_value mu (d i) - radon_value nu (d i)| < e.
Proof.
move=> /andP [he0 he1] hr.
have h := le_lt_trans (@allard_weak_metric_term_le_metric mu nu i) hr.
rewrite /allard_weak_metric_term (ltr_pM2l (two_pow_inv_gt0 _ _)) in h.
exact: min1_lt he1 h.
Qed.

(** Source for [allard_weak_metric_small]: supporting blueprint
    new:weak_metric: rho(mu, nu) <= e + 2^-n whenever
    |mu(d_i) - nu(d_i)| <= e for i = 1, ..., n. *)
Lemma allard_weak_metric_small mu nu n e : 0 <= e ->
  (forall i, (i < n)%N ->
    `|radon_value mu (d i) - radon_value nu (d i)| <= e) ->
  allard_weak_metric mu nu <= e + 2 ^- n.
Proof.
move=> he hc; apply: (le_trans (@allard_weak_metric_le_tail mu nu n)).
apply: lerD=> //.
apply: (@le_trans _ _ (\sum_(i < n) (2 : R) ^- i.+1 * e)).
  by apply: ler_sum=> i _; apply: allard_weak_metric_term_bound;
    exact: hc _ (ltn_ord i).
rewrite -mulr_suml geometric_half_sum.
have := ltW (@two_pow_inv_gt0 R n); set t := (2 : R) ^- n=> ht.
have : 0 <= t * e by exact: mulr_ge0.
lra.
Qed.

End WeakMetric.

Section WeakMetricRadon.
Variable R : realType.
Variable X : metricType R.
Variable Q : set X.
Hypothesis hQc : countable Q.
Hypothesis hQd : dense Q.
Hypothesis hlc : locally_compact [set: X].
Local Notation K := (@compactly_supported_continuous_functions R X).

(** Source for [new_countable_dense_enumeration]: blueprint new:weak_metric,
    the hypothesis D = {d_1, d_2, ...}: the countable set D of blueprint
    new:countable_dense is the set of values of a sequence d. *)
Theorem new_countable_dense_enumeration :
  exists (l : nat -> X -> R) (D : set (X -> R)) (d : nat -> X -> R),
    [/\ D `<=` K, (forall j, D (l j)), (forall j x, 0 <= l j x <= 1),
      (forall f, K f -> exists j (g : nat -> X -> R), (forall i, D (g i)) /\
        forall i x, `|f x - g i x| <= i.+1%:R^-1 * l j x) &
      D = [set d i | i in [set: nat]]].
Proof.
have [l [D [hDc hDK hDl hl01 happ]]] := new_countable_dense hQc hQd hlc.
have [u [hu1 hu2]] := @countable_default_enumeration _ D (l 0%N) hDc.
exists l, D, u; split=> //.
apply/seteqP; split=> [g hg|_ [i _ <-]].
- by have [n hn] := hu2 g hg; exists n.
- by case: (hu1 i)=> [//|->]; exact: hDl.
Qed.

(** Source for [radon_value_abs_le]: supporting blueprint new:weak_metric:
    |nu(h)| <= c nu(k) whenever h, k are in K(X) and |h| <= c k. *)
Lemma radon_value_abs_le (nu : set X -> \bar R) (h k : X -> R) (c : R) :
  is_measure nu -> is_radon_measure nu -> K h -> K k ->
  (forall x, `|h x| <= c * k x) -> `|radon_value nu h| <= c * radon_value nu k.
Proof.
move=> hn hs hh hk hhk.
have hL := @compactly_supported_continuous_functions_lattice R X.
have hck := compactly_supported_real_scale c hk.
have h1 : 0 <= radon_value nu (fun x => c * k x - h x).
  apply: radon_value_nonnegative=> //;
    first exact: (@allard_K_sub R X (fun x => c * k x) h hck hh).
  by move=> x; have /real_abs_le [_ h2] := hhk x; lra.
have h2 : 0 <= radon_value nu (fun x => c * k x + h x).
  apply: radon_value_nonnegative=> //.
    exact: (@function_lattice_add R X K hL (fun x => c * k x) h hck hh).
  by move=> x; have /real_abs_le [h2 _] := hhk x; lra.
rewrite (@radon_value_sub R X nu (fun x => c * k x) h hn hs hck hh)
  radon_value_scale // in h1.
rewrite (@radon_value_add R X nu (fun x => c * k x) h hn hs hck hh)
  radon_value_scale // in h2.
by apply/real_abs_le; split; lra.
Qed.

Variables (l : nat -> X -> R) (D : set (X -> R)) (d : nat -> X -> R).
Hypothesis hDK : D `<=` K.
Hypothesis hDl : forall j, D (l j).
Hypothesis hl01 : forall j x, 0 <= l j x <= 1.
Hypothesis happ : forall f, K f -> exists j (g : nat -> X -> R),
  (forall i, D (g i)) /\
  forall i x, `|f x - g i x| <= i.+1%:R^-1 * l j x.
Hypothesis hd : D = [set d i | i in [set: nat]].
Local Notation rho := (allard_weak_metric d).

Let hFed (nu : set X -> \bar R) :
  is_allard_radon_measure nu -> is_measure nu /\ is_radon_measure nu.
Proof.
move=> hnu; exact: (@allard_2_6_2_allard_to_federer R X Q nu hQc hQd hlc hnu).
Qed.

(** Source for [allard_weak_metric_value]: blueprint new:weak_metric, the
    continuity of [nu |-> nu(f)] with respect to rho: for f in K(X) and
    j, g_i as in new:countable_dense,
    |mu(f) - nu(f)| <= i^-1 (mu(l_j) + nu(l_j)) + |mu(g_i) - nu(g_i)|,
    and l_j, g_i belong to D. *)
Lemma allard_weak_metric_value (mu : set X -> \bar R) (f : X -> R) (e : R) :
  is_allard_radon_measure mu -> K f -> 0 < e ->
  exists2 delta, 0 < delta & forall nu, is_allard_radon_measure nu ->
    rho mu nu < delta -> `|radon_value nu f - radon_value mu f| < e.
Proof.
move=> hmu hf he.
have [hm hr] := hFed hmu.
have [j [g [hgD hfg]]] := happ hf.
have hl0 x : 0 <= l j x by have /andP [] := hl01 j x.
have hlK : K (l j) := hDK (hDl j).
have hL0 : 0 <= radon_value mu (l j) := radon_value_nonnegative hm hr hlK hl0.
have hq : 0 < e / (4 * (2 * radon_value mu (l j) + 1))
  by rewrite divr_gt0 //; lra.
have [i hi] := allard_tent_radius_small hq.
rewrite /allard_tent_radius in hi.
set c := (i.+1%:R : R)^-1 in hi.
have hc0 : 0 <= c by rewrite invr_ge0 ler0n.
have hci : c * (2 * radon_value mu (l j) + 1) <= e / 4.
  by move: hi; rewrite ler_pdivlMr; lra.
have hgi : D (g i) := hgD i.
rewrite hd in hgi; have [a _ ha] := hgi.
have hlj : D (l j) := hDl j.
rewrite hd in hlj; have [b _ hb] := hlj.
pose e1 := Order.min 1 (e / 2).
have he1 : 0 < e1 <= 1.
  by apply/andP; split; [rewrite lt_min ltr01 divr_gt0 | exact: min1_le1].
have he1' : 0 < e1 by case/andP: he1.
have hd1 : 0 < 2 ^- a.+1 * e1
  by apply: mulr_gt0; [exact: two_pow_inv_gt0 | exact: he1'].
have hd2 : 0 < (2 : R) ^- b.+1 * 1 by rewrite mulr1 two_pow_inv_gt0.
exists (Order.min (2 ^- a.+1 * e1) (2 ^- b.+1 * 1));
  first by rewrite lt_min hd1 hd2.
move=> nu hnu hrho.
have [hn hs] := hFed hnu.
have hrho1 : rho mu nu < 2 ^- a.+1 * e1
  by apply: lt_le_trans hrho _; rewrite ge_min lexx.
have hrho2 : rho mu nu < 2 ^- b.+1 * 1
  by apply: lt_le_trans hrho _; rewrite ge_min lexx orbT.
have h01 : 0 < (1 : R) <= 1 by rewrite ltr01 lexx.
have h1 := @allard_weak_metric_coord R X d mu nu a e1 he1 hrho1.
have h2 := @allard_weak_metric_coord R X d mu nu b 1 h01 hrho2.
rewrite ha in h1; rewrite hb in h2.
have h1' := lt_le_trans h1 (@min1_le R (e / 2)).
have hgK : K (g i) := hDK (hgD i).
have hfgK : K (fun x => f x - g i x) := @allard_K_sub R X f (g i) hf hgK.
have b1 := @radon_value_abs_le nu (fun x => f x - g i x) (l j) c hn hs hfgK
  hlK (hfg i).
have b2 := @radon_value_abs_le mu (fun x => f x - g i x) (l j) c hm hr hfgK
  hlK (hfg i).
rewrite (@radon_value_sub R X nu f (g i) hn hs hf hgK) in b1.
rewrite (@radon_value_sub R X mu f (g i) hm hr hf hgK) in b2.
have hnl : radon_value nu (l j) <= radon_value mu (l j) + 1.
  by move: h2=> /real_abs_lt [h2a h2b]; lra.
have hcn : c * radon_value nu (l j) <= c * (radon_value mu (l j) + 1)
  by apply: ler_wpM2l.
move: b1 b2 h1'=> /real_abs_le [b1 b1'] /real_abs_le [b2 b2']
  /real_abs_lt [h1a h1b].
by apply/real_abs_lt; split; lra.
Qed.

(** Source for [allard_weak_metric_nbhs]: blueprint new:weak_metric: every
    rho-ball about mu contains a weak neighbourhood of mu, since
    [nu |-> nu(d_i)] is weakly continuous for each i. *)
Lemma allard_weak_metric_nbhs (mu : set X -> \bar R) (e : R) : 0 < e ->
  exists2 W : set (allard_weak_space R X), nbhs (mu : allard_weak_space R X) W &
    forall nu, W nu -> rho mu nu < e.
Proof.
move=> he.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have he4 : 0 < e / 4 by rewrite divr_gt0.
have [n hn] := @two_pow_inv_small R (e / 2) he2.
exists [set nu : allard_weak_space R X | forall i : 'I_n,
  `|radon_value nu (d i) - radon_value mu (d i)| < e / 4].
  apply: (@filter_forall _ 'I_n
    (fun i (nu : allard_weak_space R X) => `|radon_value nu (d i) - radon_value
      mu (d i)| < e / 4)
    (nbhs (mu : allard_weak_space R X))
      (@nbhs_filter (allard_weak_space R X) mu))=> i.
  have hdi : K (d i) by apply: hDK; rewrite hd; exists (nat_of_ord i).
  pose a := radon_value mu (d i) - e / 4;
  pose b := radon_value mu (d i) + e / 4.
  have hN : nbhs (mu : allard_weak_space R X) (allard_weak_strip (d i) a b).
    apply: open_nbhs_nbhs; split; first exact: allard_weak_strip_open.
    by rewrite /allard_weak_strip /a /b /=; split; lra.
  apply: (filterS _ hN)=> nu [h1 h2].
  by apply/real_abs_lt; move: h1 h2; rewrite /a /b; split; lra.
move=> nu hW.
have h := @allard_weak_metric_small R X d mu nu n (e / 4) (ltW he4).
have : rho mu nu <= e / 4 + 2 ^- n.
  by apply: h=> i hi; rewrite distrC; exact: ltW (hW (Ordinal hi)).
lra.
Qed.

(** Source for [allard_weak_metric_ball]: blueprint new:weak_metric: every
    weak neighbourhood of a Radon measure mu contains the Radon measures in a
    rho-ball about mu, by allard_2_6_2_weak_topology and
    allard_weak_metric_value. *)
Lemma allard_weak_metric_ball (mu : set X -> \bar R)
  (W : set (allard_weak_space R X)) :
  is_allard_radon_measure mu -> nbhs (mu : allard_weak_space R X) W ->
  exists2 e, 0 < e & forall nu, is_allard_radon_measure nu ->
    rho mu nu < e -> W nu.
Proof.
move=> hmu hW.
move: hW; rewrite nbhsE=> -[O [hOo hOmu] hOW].
have [s [hsK [hsmu hsO]]] := (@allard_2_6_2_weak_topology R X O).1 hOo mu hOmu.
have hbox : forall s' : seq ((X -> R) * R * R),
  (forall p, p \in s' -> K p.1.1) ->
    (forall p, p \in s' -> allard_weak_strip p.1.1 p.1.2 p.2 mu) ->
    exists2 e, 0 < e & forall nu, is_allard_radon_measure nu -> rho mu nu < e ->
      forall p, p \in s' -> allard_weak_strip p.1.1 p.1.2 p.2 nu.
  elim=> [|p s' ih] hK hS.
    by exists 1=> // nu _ _ p; rewrite in_nil.
  have [hp1 hp2] := hS p (mem_head p s').
  have hpK := hK p (mem_head p s').
  pose eta := Order.min (radon_value mu p.1.1 - p.1.2)
    (p.2 - radon_value mu p.1.1).
  have heta : 0 < eta by rewrite lt_min !subr_gt0 hp1 hp2.
  have [e1 he1 h1] := @allard_weak_metric_value mu p.1.1 eta hmu hpK heta.
  have [e2 he2 h2] := ih (fun q hq => hK q (@mem_behead _ (p :: s') q hq))
    (fun q hq => hS q (@mem_behead _ (p :: s') q hq)).
  exists (Order.min e1 e2); first by rewrite lt_min he1 he2.
  move=> nu hnu hr q; rewrite in_cons=> /orP [/eqP -> | hq].
  - have hr1 : rho mu nu < e1 by apply: lt_le_trans hr _; rewrite ge_min lexx.
    have /real_abs_lt [ha hb] := h1 nu hnu hr1.
    have : eta <= radon_value mu p.1.1 - p.1.2 by rewrite ge_min lexx.
    have : eta <= p.2 - radon_value mu p.1.1 by rewrite ge_min lexx orbT.
    by move=> h3 h4; split; lra.
  - have hr2 : rho mu nu < e2
    by apply: lt_le_trans hr _; rewrite ge_min lexx orbT.
    exact: h2 nu hnu hr2 q hq.
have [e he h] := hbox s hsK hsmu.
by exists e=> // nu hnu hr; apply: hOW; apply: hsO=> p hp;
  exact: h nu hnu hr p hp.
Qed.

(** Source for [allard_weak_metric_eq]: blueprint new:weak_metric: rho is
    a metric on the Radon measures: rho(mu, nu) = 0 implies mu = nu, by
    allard_weak_metric_value and blueprint rem:2.6(2). *)
Lemma allard_weak_metric_eq (mu nu : set X -> \bar R) :
  is_allard_radon_measure mu -> is_allard_radon_measure nu ->
    rho mu nu = 0 -> mu = nu.
Proof.
move=> hmu hnu h0.
apply: (@allard_radon_value_unique R X Q hQc hQd hlc mu nu hmu hnu)=> f hf.
case: (eqVneq (radon_value mu f) (radon_value nu f))=> // hne; exfalso.
have hpos : 0 < `|radon_value nu f - radon_value mu f|
  by rewrite normr_gt0 subr_eq0 eq_sym.
have [dl hdl h] := @allard_weak_metric_value mu f _ hmu hf hpos.
by move: (h nu hnu); rewrite h0=> /(_ hdl); rewrite ltxx.
Qed.

(** Source for [new_weak_metric]: blueprint new:weak_metric: if M is the set
    of Radon measures nu with nu(G) <= B(G) for G in a family of open sets
    covering X, as in Allard 2.6(2)(a), then rho is a metric on M, the
    weak topology on M is induced by rho, and every sequence in M has a
    subsequence converging weakly to a member of M.  The topology statement
    is the agreement of the neighbourhoods in M of each member of M. *)
Theorem new_weak_metric (G : set (set X)) (B : set X -> R)
  (M : set (set X -> \bar R)) :
  (forall U, G U -> open U) -> [set: X] `<=` \bigcup_(U in G) U ->
  (forall U, G U -> 0 <= B U) ->
  M = [set nu | is_allard_radon_measure nu /\ forall U, G U ->
    (nu U <= (B U)%:E)%E] ->
  [/\ (forall mu nu, M mu -> M nu ->
        [/\ 0 <= rho mu nu, rho mu nu = rho nu mu &
          (rho mu nu = 0 <-> mu = nu)]),
      (forall mu nu la, M mu -> M nu -> M la ->
        rho mu nu <= rho mu la + rho la nu),
      (forall mu (V : set (allard_weak_space R X)), M mu ->
        (exists2 W : set (allard_weak_space R X),
          nbhs (mu : allard_weak_space R X) W &
          M `&` W `<=` V) <->
        (exists2 e, 0 < e & forall nu, M nu -> rho mu nu < e -> V nu)) &
      forall mu_ : nat -> set X -> \bar R, (forall n, M (mu_ n)) ->
        exists (phi : nat -> nat) (mu : set X -> \bar R),
          [/\ (forall k, (phi k < phi k.+1)%N), M mu &
            ((fun k => mu_ (phi k)) : nat -> allard_weak_space R X) @ \oo -->
              (mu : allard_weak_space R X)]].
Proof.
move=> hGo hGc hB0 hMdef.
have hMradon nu : M nu -> is_allard_radon_measure nu by rewrite hMdef; case.
split.
- move=> mu nu hmu hnu; split.
  + exact: allard_weak_metric_ge0.
  + exact: allard_weak_metric_sym.
  + split=> [h0|->]; last exact: allard_weak_metric_refl.
    exact: allard_weak_metric_eq (hMradon _ hmu) (hMradon _ hnu) h0.
- by move=> mu nu la _ _ _; exact: allard_weak_metric_triangle.
- move=> mu V hmu; split.
  + move=> [W hW hWV].
    have [e he h] := allard_weak_metric_ball (hMradon _ hmu) hW.
    by exists e=> // nu hnu hr; apply: hWV; split=> //;
      exact: h nu (hMradon _ hnu) hr.
  + move=> [e he h].
    have [W hW hWr] := allard_weak_metric_nbhs mu he.
    by exists W=> // nu [hnu hWnu]; exact: h nu hnu (hWr nu hWnu).
- move=> mu_ hM.
  have hcomp := @allard_2_6_2_a R X Q hQc hQd hlc G B hGo hGc hB0.
  rewrite -hMdef in hcomp.
  pose F := ((mu_ : nat -> allard_weak_space R X) @ \oo).
  have hF : ProperFilter F by exact: fmap_proper_filter.
  have hFM : \oo (mu_ @^-1` M) by apply: filterE=> n; exact: hM n.
  have [mu [hMmu hcl]] := hcomp F hF hFM.
  have hsel : forall k N : nat, exists n, (N <= n)%N /\
    rho mu (mu_ n) < k.+1%:R^-1.
    move=> k N.
    have hk : 0 < (k.+1%:R : R)^-1 by rewrite invr_gt0 ltr0n.
    have [W hW hWr] := allard_weak_metric_nbhs mu hk.
    have hA : \oo (mu_ @^-1` [set nu | exists2 n, (N <= n)%N & mu_ n = nu]).
      by apply: (filterS _ (nbhs_infty_ge N))=> n hn; exists n.
    have [nu [[n hn <-] hnu]] :=
      hcl [set nu | exists2 n, (N <= n)%N & mu_ n = nu] W hA hW.
    by exists n; split=> //; exact: hWr.
  have [phi [hinc hphi]] := increasing_selection hsel.
  exists phi, mu; split=> //.
  move=> W hW.
  have [e he hWe] := allard_weak_metric_ball (hMradon _ hMmu) hW.
  have [k0 hk0] := allard_tent_radius_small he.
  suff hev : \oo ((fun k => mu_ (phi k)) @^-1` W) by exact: hev.
  apply: (filterS _ (nbhs_infty_ge k0))=> k hk.
  apply: hWe; first exact: hMradon _ (hM (phi k)).
  apply: (lt_le_trans (hphi k)); apply: le_trans hk0;
  rewrite /allard_tent_radius.
  by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
Qed.

End WeakMetricRadon.
