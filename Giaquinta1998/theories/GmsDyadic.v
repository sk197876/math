(** Elementary real analysis for the dyadic argument in the proof of
    blueprint lemma [lem:decay] of [blueprint/gms_blueprint.tex], for
    Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    Lemma 1, p. 232: a sequence whose steps decay geometrically converges
    geometrically, the radii [s_j = 2^-j s_0] exhaust [(0, s_0]], and
    powers of a number in [(0,1)] become small. *)
From mathcomp Require Import all_boot all_order all_algebra archimedean
  boolp classical_sets reals ring lra.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Dyadic.
Variable R : realType.

(** Source for [gms_bernoulli]: Bernoulli's inequality
    [1 + j x <= (1 + x)^j] for [0 <= x]; auxiliary for blueprint lemma
    [lem:decay]. *)
Lemma gms_bernoulli (x : R) (j : nat) : 0 <= x ->
  1 + j%:R * x <= (1 + x) ^+ j.
Proof.
move=> hx; elim: j=> [|j ih]; first by rewrite mul0r addr0 expr0.
have h0 : 0 <= (1 + x) ^+ j by rewrite exprn_ge0 // addr_ge0.
have hj : 0 <= j%:R :> R := ler0n _ _.
rewrite exprSr -natr1; nra.
Qed.

(** Source for [gms_power_small]: powers of [theta] in [(0,1)] become
    smaller than any positive number; auxiliary for blueprint lemma
    [lem:decay]. *)
Lemma gms_power_small (theta e : R) : 0 < theta -> theta < 1 -> 0 < e ->
  exists J : nat, forall j, (J <= j)%N -> theta ^+ j <= e.
Proof.
move=> ht ht1 he.
pose x := theta^-1 - 1.
have hx : 0 < x by rewrite /x subr_gt0 invf_gt1.
pose J := (Num.truncn ((e * x)^-1)).+1.
exists J=> j hj.
have hJ : (e * x)^-1 < j%:R.
  apply: lt_le_trans (truncnS_gt _) _; by rewrite ler_nat.
have hB := gms_bernoulli j (ltW hx).
have e1 : 1 + x = theta^-1 by rewrite /x addrC subrK.
rewrite e1 exprVn in hB.
have hpos : 0 < theta ^+ j by rewrite exprn_gt0.
have hjx : e^-1 < j%:R * x.
  by move: hJ; rewrite invfM ltr_pdivrMr.
have hle : 1 + j%:R * x <= (theta ^+ j)^-1 := hB.
have hlt : e^-1 < (theta ^+ j)^-1 by lra.
by move: hlt; rewrite ltf_pV2 ?posrE // => /ltW.
Qed.

(** Source for [gms_dyadic_scale]: every [s] in [(0, s_0]] lies in some
    interval [(2^-(j+1) s_0, 2^-j s_0]]; auxiliary for blueprint lemma
    [lem:decay]. *)
Lemma gms_dyadic_scale (s0 s : R) : 0 < s -> s <= s0 ->
  exists j : nat, s0 / 2 ^+ j.+1 < s /\ s <= s0 / 2 ^+ j.
Proof.
move=> hs hss0.
pose P j := s0 / 2 ^+ j < s.
have hP : exists j, P j.
  exists (Num.truncn (s0 / s)).+1.
  rewrite /P ltr_pdivrMr ?exprn_gt0 //.
  have h1 := truncnS_gt (s0 / s).
  have h2 : ((Num.truncn (s0 / s)).+1%:R : R) <= 2 ^+ (Num.truncn (s0 / s)).+1.
    by rewrite -natrX ler_nat ltnW // ltn_expl.
  have h3 : s0 < s * (Num.truncn (s0 / s)).+1%:R.
    by rewrite mulrC -ltr_pdivrMr.
  apply: lt_le_trans h3 _; rewrite ler_pM2l //.
have [k hk hmin] := ex_minnP hP.
case: k hk hmin=> [|k] hk hmin.
  by move: hk; rewrite /P expr0 divr1 ltNge hss0.
exists k; split=> //.
rewrite leNgt; apply/negP=> hk'.
by have := hmin k hk'; rewrite ltnn.
Qed.

(** Source for [gms_dyadic_limit]: if [|m_(j+1) - m_j| <= A theta^j]
    with [0 <= theta < 1], then there is [y] with [|m_j - y| <=
    A (1 - theta)^-1 theta^j]; the limit is defined as the supremum of
    the nondecreasing sequence [m_j - c theta^j], blueprint lemma
    [lem:decay], equation [eq:decay:limit]. *)
Lemma gms_dyadic_limit (m : nat -> R) (A theta : R) :
  0 <= A -> 0 <= theta -> theta < 1 ->
  (forall j, `|m j.+1 - m j| <= A * theta ^+ j) ->
  exists y : R, forall j, `|m j - y| <= A / (1 - theta) * theta ^+ j.
Proof.
move=> hA ht ht1 hm.
pose c := A / (1 - theta).
have h1t : 0 < 1 - theta by rewrite subr_gt0.
have hc : 0 <= c by rewrite /c divr_ge0 // ltW.
have hcE : A + c * theta = c.
  by rewrite /c; field; rewrite subr_eq0 eq_sym lt_eqF.
pose lo j := m j - c * theta ^+ j.
pose hi j := m j + c * theta ^+ j.
have hstep j : lo j <= lo j.+1 /\ hi j.+1 <= hi j.
  have := hm j; rewrite ler_norml => /andP [h1 h2].
  have e : c * theta ^+ j.+1 = c * theta * theta ^+ j.
    by rewrite exprS mulrA.
  have hcj : c * theta ^+ j = (A + c * theta) * theta ^+ j by rewrite hcE.
  rewrite /lo /hi e; move: hcj; rewrite mulrDl => hcj.
  split; lra.
have hmono j d : lo j <= lo (j + d)%N /\ hi (j + d)%N <= hi j.
  elim: d=> [|d [ih1 ih2]]; first by rewrite addn0.
  have [s1 s2] := hstep (j + d)%N.
  rewrite addnS; split; [exact: le_trans ih1 s1|exact: le_trans s2 ih2].
have hlh j k : lo j <= hi k.
  have [l1 _] := hmono j k; have [_ l2] := hmono k j.
  have hjk : lo (j + k)%N <= hi (j + k)%N.
    rewrite /lo /hi; have : 0 <= c * theta ^+ (j + k)%N.
      by rewrite mulr_ge0 // exprn_ge0.
    lra.
  rewrite addnC in l2; exact: le_trans l1 (le_trans hjk l2).
pose E := [set z | exists j, z = lo j].
have hE : E !=set0 by exists (lo 0%N), 0%N.
have hub : has_ubound E.
  by exists (hi 0%N)=> z [j ->]; exact: hlh.
exists (sup E)=> j.
have h1 : lo j <= sup E by apply: (ub_le_sup hub); exists j.
have hubj : ubound E (hi j) by move=> z [k ->]; exact: hlh.
have h2 : sup E <= hi j := ge_sup hE hubj.
rewrite ler_norml; apply/andP; move: h1 h2; rewrite /lo /hi /c; lra.
Qed.

End Dyadic.
