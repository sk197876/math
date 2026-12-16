(** OpenAI (2026), Lemma 2.7. Choose the width of the
    transition and the threshold for the energy before
    choosing the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section MajorityThreshold.
Variable R : realType.

(** Source for [aer_majority_threshold]: blueprint lt:config,
    second proof of finite selection. The two errors are
    the exceptional volume for the count and that for the
    matching on the remaining fibres. *)
Lemma aer_majority_threshold (A C G T L H w delta : R) :
  0 <= A -> 0 <= C -> 0 <= G -> 0 <= T -> 0 <= L -> 0 <= H ->
  0 < w -> 0 < delta -> exists J t : R, 0 < J /\ 0 < t /\
  forall d v : R, 0 <= d -> d <= t -> w <= v ->
    let b := G*(d+T*L*H/J) in
    [ /\ 0 <= b, A*d+C*b < v & A*d+C*b <= delta*v ].
Proof.
move=> an cn gn tn ln hn wp dp.
pose M := A+C*G.
pose P := C*G*T*L*H.
pose e := Num.min 1 delta*w/4.
have mn := addr_ge0 an (mulr_ge0 cn gn).
have pn := mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 cn gn) tn) ln) hn.
have ep : 0 < e by rewrite /e divr_gt0 // mulr_gt0 // lt_min ltr01 dp.
have mp : 0 < 1+M by apply: (lt_le_trans ltr01); rewrite lerDl.
have pp : 0 < 1+P by apply: (lt_le_trans ltr01); rewrite lerDl.
pose J := (1+P)/e.
pose t := e/(1+M).
have jp : 0 < J by rewrite /J divr_gt0.
have tp : 0 < t by rewrite /t divr_gt0.
exists J,t; split=> //; split=> // d v dn small wv b.
have ed : M*d <= e.
  have le : M <= 1+M by rewrite lerDr ler01.
  by apply: (le_trans (ler_pM mn dn le small)); rewrite /t mulrC divfK // (gt_eqF mp).
have ej : P/J <= e.
  by rewrite ler_pdivrMr // /J mulrC divfK ?(gt_eqF ep) // lerDr ler01.
have le : A*d+C*b <= e+e.
  apply: (le_trans _ (lerD ed ej)).
  by rewrite /M /P /b le_eqVlt; apply/orP; left; apply/eqP; ring.
have ew : e <= w/4.
  have low : Num.min 1 delta <= 1 by rewrite ge_min lexx.
  by rewrite /e ler_pM2r ?invr_gt0 //; apply: ler_piMl (ltW wp) low.
have ev : e <= delta*v/4.
  have low : Num.min 1 delta <= delta by rewrite ge_min lexx orbT.
  have non : 0 <= Num.min 1 delta by rewrite le_min ler01 (ltW dp).
  by rewrite /e ler_pM2r ?invr_gt0 //; exact (ler_pM non (ltW wp) low wv).
have twox : forall x y : R, 0 < x -> x <= y/4 -> x+x < y.
  clear; move=> x y xp le; lra.
split; [|exact (le_lt_trans le (lt_le_trans (twox _ _ ep ew) wv))|
  exact (le_trans le (ltW (twox _ _ ep ev)))].
exact (mulr_ge0 gn (addr_ge0 dn (divr_ge0 (mulr_ge0 (mulr_ge0 tn ln) hn) (ltW jp)))).
Qed.
End MajorityThreshold.
