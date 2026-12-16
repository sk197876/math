(** OpenAI (2026), Lemma 2.7. A finite set of directions
    suffices to compare two lists of Q normal heights. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From OpenAI2026aer Require Import CountGap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparateSlope.
Variable R : realType.

(** Source for [aer_slope_exception]: blueprint lt:config,
    joint multiplicities. At most one integral slope gives
    a sum whose absolute value is less than half that of b. *)
Lemma aer_slope_exception (a b : R) (u v : nat) :
  2 * `|a+u%:R*b| < `|b| -> 2 * `|a+v%:R*b| < `|b| -> u = v.
Proof.
move=> su sv; apply: contrapT=> ne.
have lo := ler_wpM2r (normr_ge0 b) (@aer_count_gap R u v ne).
rewrite mul1r -normrM mulrBl in lo.
have hi := ler_normD (a+u%:R*b) (- (a+v%:R*b)).
have eq : a+u%:R*b - (a+v%:R*b) = u%:R*b-v%:R*b by ring.
rewrite normrN eq in hi.
by lra.
Qed.
Local Open Scope set_scope.
Variable J : finType.
Local Notation slopes := 'I_(#|J|).+1.

(** Source for [aer_common_slope]: blueprint lt:config,
    joint multiplicities. Choose a slope which avoids
    cancellation for all pairs at once. *)
Lemma aer_common_slope (a b : J -> R) :
  exists t : slopes, forall j, `|b j| <= 2 * `|a j + t%:R*b j|.
Proof.
pose bad (j : J) (t : slopes) := 2 * `|a j+t%:R*b j| < `|b j|.
have pick j : exists u : slopes, forall t : slopes, bad j t -> u = t.
  case: (pselect (exists t : slopes, bad j t))=> [[u bu]|none].
  - exists u=> t bt; exact (val_inj (aer_slope_exception bu bt)).
  by exists ord0=> t bt; exfalso; apply: none; exists t.
have [u un] := choice pick.
have miss : exists t : slopes, t \notin [set u j | j in [set: J]].
  apply: contrapT=> no.
  have sub : [set: slopes] \subset [set u j | j in [set: J]].
    apply/fintype.subsetP=> t _; apply/negPn/negP=> nt.
    by apply: no; exists t.
  have le := leq_trans (subset_leq_card sub) (leq_imset_card u [set: J]).
  by rewrite !cardsT card_ord ltnn in le.
have [t nt] := miss.
exists t=> j; rewrite leNgt; apply/negP=> bt.
apply: (negP nt); rewrite -(un j t bt); apply/imsetP.
by exists j; rewrite ?inE.
Qed.
(** Source for [aer_slope_bound]: blueprint lt:config.
    For the chosen slope the same sum controls the first
    coordinate, with a bound independent of the two lists. *)
Lemma aer_slope_bound (a b : R) (t : slopes) :
  `|b| <= 2 * `|a+t%:R*b| ->
  `|a| <= (1+(#|J|)%:R*2) * `|a+t%:R*b|.
Proof.
move=> good.
have bd : (t%:R : R) <= (#|J|)%:R by rewrite ler_nat -ltnS; exact: ltn_ord.
have tri := ler_normD (a+t%:R*b) (- (t%:R*b)).
rewrite addrK normrN normrM normr_nat in tri.
rewrite mulrDl mul1r -mulrA.
by apply: (le_trans tri); rewrite lerD2l; exact: ler_pM (ler0n R t) (normr_ge0 _) bd good.
Qed.
End SeparateSlope.
