(** MK2.tex, mr:H:cited, ll. 2283–2300, with Federer (1969), 5.2.1,
    p. 532: laws of the scaled norm
    |v|_(oo,K) + t^delta h_delta(v|K) of [ho_scaled_norm].
    - [ho_scaled_norm_bound]: a pointwise bound a and a Hölder bound
      beta give the bound a + t^delta beta;
    - [ho_scaled_norm_ge_value], [ho_scaled_norm_ge_holder]: each
      value |v(x)|, x in K, and the weighted Hölder constant are at
      most the scaled norm;
    - [ho_scaled_norm_le]: monotonicity in K and in t (MK2 l. 2293);
    - [ho_scaled_norm_finite]: a finite scaled norm on a nonempty K
      gives a real pointwise bound and a real Hölder bound;
    - [ho_holder_patch]: the patching of near and far pairs of MK2
      lem:H, (eq:H:patch2), l. 2449: Hölder bounds beta on the pairs
      at distance at most r0 and a bound s of all distances of values
      give h_delta <= beta + s / r0^delta.
    The product inequality (eq:hnorm:mult), l. 2296, is not proved
    here. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealPower HolderConstant HolderConstantCalculus
  HoStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoScaledNormLaws.
Variables (R : realType) (T W : metricType R) (N : W -> R).
Implicit Types (v : T -> W) (K : set T).

(** Source for [ho_scaled_norm_bound]: MK2 mr:H:cited, l. 2290:
    |v| <= a on K and h_delta(v|K) <= beta give the bound
    a + t^delta beta of the scaled norm. *)
Lemma ho_scaled_norm_bound v K (t delta a beta : R) :
  (forall x, K x -> N (v x) <= a) ->
  (holder_constant K v delta <= beta%:E)%E ->
  (ho_scaled_norm N v K t delta <= (a + real_power t delta * beta)%:E)%E.
Proof.
move=> hN hH; rewrite /ho_scaled_norm EFinD; apply: leeD.
  by apply: ge_ereal_sup=> _ [x hx <-]; rewrite lee_fin; exact: hN.
rewrite EFinM; apply: lee_pmul=> //.
- by rewrite lee_fin; exact: real_power_nonnegative.
- exact: holder_constant_nonnegative.
Qed.

(** Source for [ho_scaled_norm_ge_value]: MK2 mr:H:cited, l. 2290:
    |v(x)| <= |v|_(oo,K) for x in K, and the Hölder term is
    nonnegative. *)
Lemma ho_scaled_norm_ge_value v K (t delta : R) (x : T) :
  K x -> ((N (v x))%:E <= ho_scaled_norm N v K t delta)%E.
Proof.
move=> hx; rewrite /ho_scaled_norm -[X in (X <= _)%E]adde0; apply: leeD.
  by apply: ereal_sup_ubound; exists x.
apply: mule_ge0; first by rewrite lee_fin; exact: real_power_nonnegative.
exact: holder_constant_nonnegative.
Qed.

(** Source for [ho_scaled_norm_ge_holder]: MK2 mr:H:cited, l. 2290:
    for a nonnegative norm and nonempty K, t^delta h_delta(v|K) is at
    most the scaled norm. *)
Lemma ho_scaled_norm_ge_holder v K (t delta : R) (x : T) :
  (forall w, 0 <= N w) -> K x ->
  ((real_power t delta)%:E * holder_constant K v delta <=
    ho_scaled_norm N v K t delta)%E.
Proof.
move=> hN hx; rewrite /ho_scaled_norm -[X in (X <= _)%E]add0e; apply: leeD=> //.
apply: le_trans (_ : (N (v x))%:E <= _)%E; first by rewrite lee_fin.
by apply: ereal_sup_ubound; exists x.
Qed.

(** Source for [ho_scaled_norm_le]: MK2 mr:H:cited, l. 2293: the
    scaled norm is nondecreasing in the set and in the weight. *)
Lemma ho_scaled_norm_le v K K' (t t' delta : R) :
  K `<=` K' -> 0 <= t -> t <= t' -> 0 < delta ->
  (ho_scaled_norm N v K t delta <= ho_scaled_norm N v K' t' delta)%E.
Proof.
move=> hK ht htt hd; rewrite /ho_scaled_norm; apply: leeD.
  by apply: ereal_sup_le=> _ [x hx <-]; exists x=> //; exact: hK.
apply: lee_pmul.
- by rewrite lee_fin; exact: real_power_nonnegative.
- exact: holder_constant_nonnegative.
- by rewrite lee_fin; exact: real_power_monotone.
- apply: holder_constant_compare=> c [hc hb].
  by split=> // x y hx hy; apply: hb; [exact: hK|exact: hK].
Qed.

(** Source for [ho_scaled_norm_finite]: MK2 mr:H:cited, l. 2290:
    if the scaled norm with weight t > 0 equals s on a nonempty K and
    the norm is nonnegative, then |v| <= s on K and
    h_delta(v|K) <= s / t^delta. *)
Lemma ho_scaled_norm_finite v K (t delta s : R) (x0 : T) :
  (forall w, 0 <= N w) -> K x0 -> 0 < t ->
  ho_scaled_norm N v K t delta = s%:E ->
  (forall x, K x -> N (v x) <= s) /\
  (holder_constant K v delta <= (s / real_power t delta)%:E)%E.
Proof.
move=> hN hx0 ht hs; split=> [x hx|].
  by rewrite -lee_fin -hs; exact: ho_scaled_norm_ge_value.
have hP : 0 < real_power t delta.
  rewrite real_power_positive_base //.
  exact: real_exponential_positive (@RealExponential.laws R) _.
have h := ho_scaled_norm_ge_holder v t delta hN hx0; rewrite hs in h.
have h0 := holder_constant_nonnegative K v delta.
move: h h0; case: (holder_constant K v delta)=> [h| |] //=.
- by rewrite -EFinM !lee_fin ler_pdivlMr // mulrC.
- by rewrite mulry gtr0_sg // mul1e leye_eq.
Qed.

(** Source for [ho_holder_patch]: MK2 lem:H, proof, ll. 2449–2456:
    Hölder bounds beta for the pairs of K at distance at most r0 and
    a bound s of the distances of all values give
    h_delta(v|K) <= beta + s / r0^delta. *)
Lemma ho_holder_patch v K (r0 delta beta s : R) :
  0 < r0 -> 0 < delta -> 0 <= beta -> 0 <= s ->
  (forall x y, K x -> K y -> mdist x y <= r0 ->
    mdist (v x) (v y) <= beta * real_power (mdist x y) delta) ->
  (forall x y, K x -> K y -> mdist (v x) (v y) <= s) ->
  (holder_constant K v delta <= (beta + s / real_power r0 delta)%:E)%E.
Proof.
move=> hr0 hd hb hs hNear hFar.
have hP : 0 < real_power r0 delta.
  rewrite real_power_positive_base //.
  exact: real_exponential_positive (@RealExponential.laws R) _.
apply: holder_constant_least_finite; split.
  by rewrite addr_ge0 // divr_ge0 // ltW.
move=> x y hx hy.
have hd0 : 0 <= real_power (mdist x y) delta := real_power_nonnegative _ _.
have [hxy|hxy] := leP (mdist x y) r0.
  apply: le_trans (hNear x y hx hy hxy) _; rewrite ler_wpM2r //.
  by rewrite lerDl divr_ge0 // ltW.
apply: le_trans (hFar x y hx hy) _.
have hm : real_power r0 delta <= real_power (mdist x y) delta.
  exact: real_power_monotone (ltW hr0) (ltW hxy) hd.
apply: le_trans (_ : s / real_power r0 delta * real_power (mdist x y) delta
  <= _); last by rewrite ler_wpM2r // lerDr.
rewrite -mulrA -[X in X <= _]mulr1 ler_wpM2l //.
by rewrite ler_pdivlMl // mulr1.
Qed.
End HoScaledNormLaws.
