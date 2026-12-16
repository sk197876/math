(** OpenAI (2026), Proposition 4.3. Identification of the
    selected integer by comparison of two variations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From OpenAI2026aer Require Import InwardInteger.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationInteger.
Variable R : realType.
Variables (A H : \bar R) (h v : R).
Hypotheses (af : A \is a fin_num) (hf : H \is a fin_num)
  (hp : 0 < h) (vp : 0 < v) (vol : ((h*v)%:E <= H)%E).
Local Notation M := (fine A/fine H).
Let cmp (q : nat) (b : \bar R) := ((A <= b + (q%:R:R)%:E * H)%E /\
  ((q%:R:R)%:E * H <= b + A)%E).

(** Source for [aer_separation_integer_error]: blueprint
    eq:ct:cell-density. Test the order inequalities on the
    same ball for the given and the selected integers. *)
Lemma aer_separation_integer_error (q : nat) (b : \bar R) (e : R) :
  0 <= e -> cmp q b -> (b <= (e*v)%:E)%E ->
  `|M-q%:R| <= e/h.
Proof.
move=> en [hi lo] le.
have high := le_trans hi (leeD le (lexx _)).
have low := le_trans lo (leeD le (lexx _)).
have bound : h*v <= fine H by rewrite -lee_fin (fineK hf).
have pos := lt_le_trans (mulr_gt0 hp vp) bound.
rewrite -[A](fineK af) -[H](fineK hf) -EFinM -EFinD lee_fin in high.
rewrite -[A](fineK af) -[H](fineK hf) -EFinM -EFinD lee_fin in low.
have err : e*v <= e/h * fine H.
  rewrite mulrAC ler_pdivlMr //.
  by rewrite [e*v*h]mulrAC -mulrA; exact (ler_wpM2l en bound).
have eqn : (M-q%:R)*fine H = fine A-q%:R*fine H.
  by rewrite mulrBl divfK ?gt_eqF.
rewrite ler_norml; apply/andP; split; rewrite -(ler_pM2r pos) eqn.
- by rewrite mulNr; lra.
by lra.
Qed.

(** Source for [aer_separation_integer_direct]: blueprint
    eq:ct:cell-density and eq:ct:bottom-sup. The variation
    obtained from Lemma 2.5 grows at most linearly with the
    selected count. There is no lower bound on that count. *)
Theorem aer_separation_integer_direct (Q q : nat) (b d : \bar R) (C e : R) :
  0 <= C -> 0 <= e -> e/h <= 1/4 -> C*e/h*(1+Q%:R) <= 1/4 ->
  cmp Q b -> (b <= (e*v)%:E)%E ->
  cmp q d -> (d <= (C*(1+q%:R)*(e*v))%:E)%E ->
  q = Q.
Proof.
move=> cn en base small given gb picked pb.
have ce := mulr_ge0 cn en.
apply: (@aer_inward_selected_integer R q Q M _ (divr_ge0 ce (ltW hp)) small);
  last exact (le_trans (aer_separation_integer_error en given gb) base).
have pos := mulr_ge0 ce (addr_ge0 ler01 (ler0n R q)).
have eqn : C*(1+q%:R)*(e*v) = C*e*(1+q%:R)*v by ring.
rewrite eqn in pb.
by rewrite [C*e/h*_]mulrAC; exact (aer_separation_integer_error pos picked pb).
Qed.
End SeparationInteger.
