(** Federer (1969), 4.5.15, pp. 510–511: the exponents
    in the application of the critical inequality
    4.5.9(31), p. 486, and Hölder's inequality 2.4.14,
    p. 88. *)
From mathcomp Require Import all_boot all_order all_algebra
  reals lra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [subgraph_sobolev_power_exponents]: the
    power eta/beta in Federer 4.5.15, p. 510, where
    beta = n/(n-1) comes from 4.5.9(31), p. 486. *)
Lemma subgraph_sobolev_power_exponents (R : realType) (n p : R) :
  1 < p -> p < n ->
  let beta := n/(n-1) in
  let eta := n * p / (n-p) in
  let theta := eta/beta in
  let q := p/(p-1) in
  (1 < beta /\ 0 < eta /\ 1 < theta /\ 1 < q /\ p^-1 + q^-1 = 1 /\
    theta * beta = eta /\ (theta-1) * q = eta /\ beta^-1 - q^-1 = eta^-1).
Proof.
move=> hp hn beta eta theta q.
have hn1 : 1 < n := lt_trans hp hn.
have hn0 : 0 < n := lt_trans ltr01 hn1.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hnN : n != 0 := lt0r_neq0 hn0.
have hpN : p != 0 := lt0r_neq0 hp0.
have hN : 0 < n-1 by rewrite subr_gt0.
have hP : 0 < p-1 by rewrite subr_gt0.
have hD : 0 < n-p by rewrite subr_gt0.
have hb : 1 < beta by rewrite /beta ltr_pdivlMr // mul1r; lra.
have he : 0 < eta by rewrite /eta divr_gt0 // mulr_gt0.
have hbn : beta != 0 := lt0r_neq0 (lt_trans ltr01 hb).
have hTheta : theta = p * (n-1) / (n-p).
  rewrite /theta /eta /beta.
  clear - hn0 hN hD.
  field; by repeat split; rewrite ?gt_eqF.
repeat apply conj.
- exact: hb.
- exact: he.
- rewrite hTheta ltr_pdivlMr // mul1r -subr_gt0.
  have h : p * (n-1)-(n-p) = n * (p-1) by ring.
  by rewrite h mulr_gt0.
- by rewrite /q ltr_pdivlMr // mul1r; lra.
- rewrite /q.
  clear - hp0 hP.
  field; by repeat split; rewrite ?gt_eqF.
- by rewrite /theta divfK.
- rewrite hTheta /q /eta.
  clear - hD hP.
  field; by repeat split; rewrite ?gt_eqF.
- rewrite /beta /q /eta.
  clear - hn0 hp0 hD hN hP.
  field; by repeat split; rewrite ?gt_eqF.
Qed.

(** Source for [subgraph_sobolev_morrey_exponents]: the
    exponent n*p/(n+p) used to bound the norm of f
    in Federer 4.5.15, p. 511, when n >= 2. *)
Lemma subgraph_sobolev_morrey_exponents (R : realType) (n p : R) :
  2 <= n -> n < p ->
  let q := n * p / (n+p) in
  [ /\ 1 < q, q < n, n * q / (n-q) = p & 0 < 1-n/p <= 1 ].
Proof.
move=> hn hp q.
have hn0 : 0 < n := lt_le_trans (@ltr0n R 2%N) hn.
have hp0 : 0 < p := lt_trans hn0 hp.
have hD : 0 < n+p := addr_gt0 hn0 hp0.
have hq1 : 1 < q.
  rewrite /q ltr_pdivlMr // mul1r.
  have hn1 : 1 <= n-1 by rewrite lerBrDl; exact: hn.
  have hpn := ler_wpM2l (ltW hp0) hn1.
  clear - hp hpn.
  nra.
have hqn : q < n.
  rewrite /q ltr_pdivrMr // ltr_pM2l //.
  have hPN : 0+p < n+p by rewrite ltrD2r.
  by rewrite add0r in hPN.
have hNQ : 0 < n-q by rewrite subr_gt0.
constructor=> //.
- have hA : n-q = n^+2/(n+p).
    rewrite /q.
    clear - hD.
    field; by rewrite gt_eqF.
  rewrite hA /q.
  clear - hn0 hD.
  field; by repeat split; rewrite ?gt_eqF.
- apply/andP; split.
  + by rewrite subr_gt0 ltr_pdivrMr ?mul1r.
  + by rewrite lerBlDr lerDl divr_ge0 ?ltW.
Qed.
