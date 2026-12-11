(** Federer (1969), 4.2.5, p. 401: even and odd integers on the real
    line, the nearest even integer and the distance to the even
    integers.  These elementary facts support the definition of the
    standard dual cubical subdivisions of R^n in 4.2.5, pp. 401–402,
    and of the functions u_m, sigma_m in 4.2.6, pp. 402–404.  Nothing
    here is stated by Federer as a separate assertion. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals zify lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CubicalParity.
Variable R : realType.
Implicit Types (s t z w : R) (k l : int).

(** Source for [cubical_even]: "z_i is an even integer",
    Federer 4.2.5, p. 401. *)
Definition cubical_even t : bool := (t / 2) \is a Num.int.

(** Source for [cubical_odd]: "z_i is an odd integer",
    Federer 4.2.5, p. 401. *)
Definition cubical_odd t : bool := ((t - 1) / 2) \is a Num.int.

Let two_neq0 : (2 : R) != 0. Proof. by rewrite pnatr_eq0. Qed.

Lemma cubical_evenP t :
  reflect (exists k, t = 2 * k%:~R) (cubical_even t).
Proof.
apply: (iffP intrP)=> [[k hk]|[k ->]]; exists k.
- by rewrite -hk mulrC divfK.
- by rewrite [2 * _]mulrC mulfK.
Qed.

Lemma cubical_oddP t :
  reflect (exists k, t = 2 * k%:~R + 1) (cubical_odd t).
Proof.
apply: (iffP intrP)=> [[k hk]|[k ->]]; exists k.
- by rewrite -hk mulrC divfK // subrK.
- by rewrite addrK [2 * _]mulrC mulfK.
Qed.

(** Supporting: real inequalities between integers. *)
Lemma cubical_int_cases k l :
  [\/ (k + 1 <= l)%R, k = l | (l + 1 <= k)%R].
Proof.
have : (k + 1 <= l)%R \/ k = l \/ (l + 1 <= k)%R by lia.
by case=> [h|[h|h]]; [apply: Or31|apply: Or32|apply: Or33].
Qed.

Lemma cubical_int_le k l : (k + 1 <= l)%R -> k%:~R + 1 <= l%:~R :> R.
Proof. by move=> h; rewrite -[1]/(1%:~R) -intrD ler_int. Qed.

Lemma cubical_even_int t : cubical_even t -> t \is a Num.int.
Proof.
by case/cubical_evenP=> k ->; rewrite rpredM ?rpred_int // rpred_nat.
Qed.

Lemma cubical_odd_int t : cubical_odd t -> t \is a Num.int.
Proof.
case/cubical_oddP=> k ->.
by rewrite rpredD ?rpredM ?rpred_int ?rpred_nat ?rpred1.
Qed.

Lemma cubical_even_odd t : cubical_even t -> ~~ cubical_odd t.
Proof.
case/cubical_evenP=> k ->; apply/negP; case/cubical_oddP=> l hl.
have [h|e|h] := cubical_int_cases k l.
- move: (cubical_int_le h) => hh; lra.
- by move: hl; rewrite e=> hl; clear e; lra.
- move: (cubical_int_le h) => hh; lra.
Qed.

Lemma cubical_odd_even t : cubical_odd t -> ~~ cubical_even t.
Proof. by apply: contraTN=> /cubical_even_odd. Qed.

Lemma cubical_int_parity t :
  t \is a Num.int -> cubical_even t || cubical_odd t.
Proof.
case/intrP=> k ->.
have hk := divz_eq k 2.
have h0 := @modz_ge0 k 2 isT.
have h1 := @ltz_pmod k 2 isT.
have [he|ho] : (k %% 2)%Z = 0 \/ (k %% 2)%Z = 1 by lia.
- apply/orP; left; apply/cubical_evenP; exists (k %/ 2)%Z.
  by rewrite {1}hk he addr0 intrM mulrC.
- apply/orP; right; apply/cubical_oddP; exists (k %/ 2)%Z.
  by rewrite {1}hk ho intrD intrM mulrC.
Qed.

Lemma cubical_odd_shift t : cubical_odd t = cubical_even (t - 1).
Proof. by []. Qed.

Lemma cubical_even_shift t : cubical_even t = cubical_odd (t + 1).
Proof. by rewrite /cubical_odd addrK. Qed.

(** Source for [cubical_even_round]: a nearest even integer, used for
    the choice of z in Federer 4.2.6, p. 403. *)
Definition cubical_even_round t : R := 2 * (Num.floor ((t + 1) / 2))%:~R.

Lemma cubical_even_round_even t : cubical_even (cubical_even_round t).
Proof. by apply/cubical_evenP; eexists. Qed.

Lemma cubical_even_round_bounds t :
  -1 <= t - cubical_even_round t /\ t - cubical_even_round t < 1.
Proof.
rewrite /cubical_even_round.
have /andP [h1 h2] := floor_itv ((t + 1) / 2).
rewrite intrD in h2.
set f := (Num.floor _)%:~R in h1 h2 *.
have e1 : t + 1 = 2 * ((t + 1) / 2) by rewrite mulrC divfK.
split; lra.
Qed.

(** Source for [cubical_odd_round]: a nearest odd integer, used for
    the dual cells of Federer 4.2.5, p. 402. *)
Definition cubical_odd_round t : R := cubical_even_round (t - 1) + 1.

Lemma cubical_odd_round_odd t : cubical_odd (cubical_odd_round t).
Proof. by rewrite cubical_odd_shift addrK cubical_even_round_even. Qed.

Lemma cubical_odd_round_bounds t :
  -1 <= t - cubical_odd_round t /\ t - cubical_odd_round t < 1.
Proof.
have [h1 h2] := cubical_even_round_bounds (t - 1).
rewrite /cubical_odd_round; split; lra.
Qed.

(** Two even integers at distance less than two coincide. *)
Lemma cubical_even_near_eq z w :
  cubical_even z -> cubical_even w -> `|z - w| < 2 -> z = w.
Proof.
case/cubical_evenP=> k ->; case/cubical_evenP=> l ->.
have [h|<-|h] := cubical_int_cases k l => //.
- have := cubical_int_le h; rewrite ltr_norml; lra.
- have := cubical_int_le h; rewrite ltr_norml; lra.
Qed.

Lemma cubical_odd_near_eq z w :
  cubical_odd z -> cubical_odd w -> `|z - w| < 2 -> z = w.
Proof.
rewrite !cubical_odd_shift=> hz hw hzw.
have e : z - 1 - (w - 1) = z - w by rewrite opprB addrA subrK.
by have := cubical_even_near_eq hz hw; rewrite e=> /(_ hzw) h; lra.
Qed.

(** Two distinct even integers are at distance at least two. *)
Lemma cubical_even_far z w :
  cubical_even z -> cubical_even w -> z != w -> 2 <= `|z - w|.
Proof.
move=> hz hw hzw; rewrite leNgt; apply/negP=> h.
by move/eqP: hzw; apply; apply: cubical_even_near_eq.
Qed.

(** An odd and an even integer are at distance at least one. *)
Lemma cubical_even_odd_far z w :
  cubical_even z -> cubical_odd w -> 1 <= `|z - w|.
Proof.
case/cubical_evenP=> k ->; case/cubical_oddP=> l ->.
have [h|<-|h] := cubical_int_cases k l.
- have := cubical_int_le h; rewrite ler_normr; lra.
- rewrite ler_normr; lra.
- have := cubical_int_le h; rewrite ler_normr; lra.
Qed.

(** Source for [cubical_even_distance]: the distance from t to the
    even integers; it is the number |x_i - z_i| of Federer 4.2.6,
    p. 403, for z in Z^n_n with |x_i - z_i| <= 1. *)
Definition cubical_even_distance t : R := `|t - cubical_even_round t|.

Lemma cubical_even_distance_ge0 t : 0 <= cubical_even_distance t.
Proof. exact: normr_ge0. Qed.

Lemma cubical_even_distance_le1 t : cubical_even_distance t <= 1.
Proof.
have [h1 h2] := cubical_even_round_bounds t.
by rewrite /cubical_even_distance ler_norml; apply/andP; split; lra.
Qed.

(** Supporting: the distance to the even integers is at most the
    distance to any one even integer. *)
Lemma cubical_even_distance_min z t :
  cubical_even z -> cubical_even_distance t <= `|t - z|.
Proof.
move=> hz; rewrite /cubical_even_distance.
have [<-|hne] := eqVneq (cubical_even_round t) z; first by [].
have := cubical_even_far (cubical_even_round_even t) hz hne.
have [h1 h2] := cubical_even_round_bounds t.
move: h1 h2; set e := cubical_even_round t=> h1 h2 h.
have hd : `|t - e| <= 1 by rewrite ler_norml; apply/andP; split; lra.
have := ler_distD t e z; rewrite [`|e - t|]distrC; lra.
Qed.

(** Source for [cubical_even_distance_eq]: the consistency remark of
    Federer 4.2.6, p. 403: for every even integer z with |t - z| <= 1
    the number |t - z| is the distance from t to the even integers. *)
Lemma cubical_even_distance_eq z t :
  cubical_even z -> `|t - z| <= 1 -> cubical_even_distance t = `|t - z|.
Proof.
move=> hz htz; apply/eqP; rewrite eq_le cubical_even_distance_min //=.
rewrite /cubical_even_distance.
have [<-|hne] := eqVneq (cubical_even_round t) z; first by [].
have := cubical_even_far (cubical_even_round_even t) hz hne.
set e := cubical_even_round t=> h.
have := ler_distD t e z; rewrite [`|e - t|]distrC; lra.
Qed.

Lemma cubical_even_distance_lipschitz s t :
  `|cubical_even_distance s - cubical_even_distance t| <= `|s - t|.
Proof.
have h1 := cubical_even_distance_min s (cubical_even_round_even t).
have h2 := cubical_even_distance_min t (cubical_even_round_even s).
have h3 := ler_distD t s (cubical_even_round t).
have h4 := ler_distD s t (cubical_even_round s).
rewrite [`|t - s|]distrC in h4.
move: h1 h2 h3 h4; rewrite /cubical_even_distance=> h1 h2 h3 h4.
by rewrite ler_norml; apply/andP; split; lra.
Qed.

Lemma cubical_even_distance0 t :
  (cubical_even_distance t == 0) = cubical_even t.
Proof.
apply/eqP/idP=> [h|ht].
- move/eqP: h; rewrite normr_eq0 subr_eq0=> /eqP ->.
  exact: cubical_even_round_even.
- apply/eqP; rewrite eq_le cubical_even_distance_ge0 andbT.
  by have := cubical_even_distance_min t ht; rewrite subrr normr0.
Qed.

Lemma cubical_even_distance1 t : (cubical_even_distance t == 1) = cubical_odd t.
Proof.
apply/eqP/idP=> [h|ht].
- have [h1 h2] := cubical_even_round_bounds t.
  move: h; rewrite /cubical_even_distance.
  have hneg : t - cubical_even_round t < 0 \/ 0 <= t - cubical_even_round t.
    by lra.
  case: hneg=> hs.
  + rewrite ltr0_norm // => he.
    have -> : t = cubical_even_round t - 1 by lra.
    case/cubical_evenP: (cubical_even_round_even t)=> k ->.
    by apply/cubical_oddP; exists (k - 1); rewrite intrB; lra.
  + by rewrite ger0_norm //; lra.
- case/cubical_oddP: ht=> k ->.
  have hz : cubical_even (2 * k%:~R : R) by apply/cubical_evenP; exists k.
  rewrite (cubical_even_distance_eq hz); last by rewrite addrC addKr normr1.
  by rewrite addrC addKr normr1.
Qed.

Lemma cubical_even_distance_lt1 t :
  (cubical_even_distance t < 1) = ~~ cubical_odd t.
Proof.
by rewrite -cubical_even_distance1 lt_neqAle cubical_even_distance_le1 andbT.
Qed.

Lemma cubical_odd_round_distance t :
  ~~ cubical_even t -> `|t - cubical_odd_round t| < 1.
Proof.
move=> ht.
have -> : t - cubical_odd_round t = t - 1 - cubical_even_round (t - 1).
  by rewrite /cubical_odd_round; lra.
rewrite -/(cubical_even_distance (t - 1)) cubical_even_distance_lt1.
rewrite cubical_odd_shift; apply: contra ht.
case/cubical_evenP=> k hk; apply/cubical_evenP; exists (k + 1).
by rewrite intrD; lra.
Qed.

End CubicalParity.
