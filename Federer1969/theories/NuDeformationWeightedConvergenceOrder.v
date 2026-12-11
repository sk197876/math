(** Federer (1969), 4.2.26, p. 431. Two weakly lower
    bounded weighted masses have a common convergent subsequence
    when the lower limit of their sum is the sum of the targets. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal lra ring.
From Federer Require Import ExtendedRealBoundsUP ExtendedRealBounds
  ExtendedRealOrderTopology
  ExtendedRealOrderLimit ExtendedLowerLimitUP ExtendedLowerLimit
  ExtendedConvergentLowerLimit ExtendedRealReciprocalBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationWeightedConvergenceOrder.
Variable R : realType.
Local Notation eps j := ((j.+1%:R : R)^-1).

(** Source for [nu_deformation_add_lower_limits]: the lower
    limit comparison for the sum in the Fatou argument for
    4.2.26, p. 431, from eventual scalar bounds as in 2.4.6,
    p. 84. Both target numbers here are finite. *)
Lemma nu_deformation_add_lower_limits (u v : nat -> \bar R) a b :
  (a%:E <= extended_lower_limit u)%E ->
  (b%:E <= extended_lower_limit v)%E ->
  ((a + b)%:E <= extended_lower_limit (fun i => (u i + v i)%E))%E.
Proof.
move=> hu hv; apply/lee_addgt0Pr => e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 //; lra.
have ha : ((a - e / 2)%:E < extended_lower_limit u)%E.
  apply: lt_le_trans _ hu; by rewrite lte_fin; lra.
have hb : ((b - e / 2)%:E < extended_lower_limit v)%E.
  apply: lt_le_trans _ hv; by rewrite lte_fin; lra.
have [N hN] := extended_lower_limit_strict_eventual
  (extended_lower_limit_laws u) ha.
have [M hM] := extended_lower_limit_strict_eventual
  (extended_lower_limit_laws v) hb.
have hL : (((a - e / 2) + (b - e / 2))%:E <=
    extended_lower_limit (fun i => (u i + v i)%E))%E.
  apply: (extended_lower_limit_eventual_bound (extended_lower_limit_laws _)).
  exists (maxn N M) => i hi; rewrite EFinD.
  apply: leeD.
    exact: ltW (hN i (leq_trans (leq_maxl N M) hi)).
  exact: ltW (hM i (leq_trans (leq_maxr N M) hi)).
have := leeD hL (lexx e%:E); rewrite -EFinD.
by have -> : (a - e / 2) + (b - e / 2) + e = a + b by lra.
Qed.

(** Source for [nu_deformation_paired_weight_subsequence]: choose
    a common subsequence by approaching the finite lower limit
    of the sum in the deformation modulo nu, 4.2.26, p. 431.
    Each marginal approaches its own weight because of its
    eventual lower bounds. All selected terms are finite. *)
Lemma nu_deformation_paired_weight_subsequence (u v : nat -> \bar R) a b :
  (forall i, (0 <= u i)%E /\ (0 <= v i)%E) ->
  (a%:E <= extended_lower_limit u)%E ->
  (b%:E <= extended_lower_limit v)%E ->
  extended_lower_limit (fun i => (u i + v i)%E) = (a + b)%:E ->
  exists phi : nat -> nat,
    (forall i, (phi i < phi i.+1)%N) /\
    (forall i, (u (phi i) < +oo)%E /\ (v (phi i) < +oo)%E) /\
    extended_order_limit (fun i => u (phi i)) a%:E /\
    extended_order_limit (fun i => v (phi i)) b%:E.
Proof.
move=> hPos hu hv eSum.
have hEps j : 0 < eps j by rewrite invr_gt0 ltr0n.
have hPick (p : nat * nat) : exists i, (p.2 <= i)%N /\
    (u i + v i < (a + b + eps p.1)%:E)%E.
  case: (pselect (exists i, (p.2 <= i)%N /\
    (u i + v i < (a + b + eps p.1)%:E)%E)) => // hNo.
  exfalso; have hLower : ((a + b + eps p.1)%:E <= (a + b)%:E)%E.
    rewrite -eSum.
    apply: (extended_lower_limit_eventual_bound (extended_lower_limit_laws _)).
    exists p.2=> i hi; rewrite leNgt; apply/negP => hLt.
    apply: hNo; by exists i.
  move: hLower; rewrite lee_fin => hLower.
  have hL : a + b + eps p.1 <= a + b + 0 by rewrite addr0.
  move: hL; rewrite lerD2l leNgt.
  by rewrite hEps.
have [pick hChoice] := choice hPick.
pose phi i := nat_rect (fun _ => nat) (pick (0%N, 0%N))
  (fun j q => pick (j.+1, q.+1)) i.
have hStrict i : (phi i < phi i.+1)%N := (hChoice (i.+1, (phi i).+1)).1.
have hIndex i : (i <= phi i)%N.
  elim: i => [|i ih]; first exact: leq0n.
  exact: leq_ltn_trans ih (hStrict i).
have hWindow i : (u (phi i) + v (phi i) < (a + b + eps i)%:E)%E.
  case: i => [|i]; first exact: (hChoice (0%N, 0%N)).2.
  exact: (hChoice (i.+1, (phi i).+1)).2.
have hFinite i : (u (phi i) < +oo)%E /\ (v (phi i) < +oo)%E.
  have hFin := lt_trans (hWindow i) (ltry _).
  split; apply: le_lt_trans _ hFin.
    exact: (leeDl _ (hPos (phi i)).2).
  exact: (leeDr _ (hPos (phi i)).1).
have hUF i : u (phi i) \is a fin_num.
  by rewrite ge0_fin_numE ?(hPos (phi i)).1 ?(hFinite i).1.
have hVF i : v (phi i) \is a fin_num.
  by rewrite ge0_fin_numE ?(hPos (phi i)).2 ?(hFinite i).2.
have hOne (s t : nat -> \bar R) (x y : R) :
    (x%:E <= extended_lower_limit s)%E ->
    (y%:E <= extended_lower_limit t)%E ->
    (forall i, s (phi i) \is a fin_num) ->
    (forall i, t (phi i) \is a fin_num) ->
    (forall i, (s (phi i) + t (phi i) < (x + y + eps i)%:E)%E) ->
    extended_order_limit (fun i => s (phi i)) x%:E.
  move=> hs ht hsFin htFin hPair; split.
    move=> c hc.
    have [N hN] := extended_lower_limit_strict_eventual
      (extended_lower_limit_laws s) (lt_le_trans hc hs).
    exists N => i hi; exact: hN (phi i) (leq_trans hi (hIndex i)).
  move=> c hc.
  have [q [hq hqc]] := @extended_rationals_order_dense R x%:E c hc.
  have hqx : x < ratr q by move: hq; rewrite lte_fin.
  pose e := (ratr q - x) / 2.
  have he : 0 < e by rewrite /e divr_gt0 // subr_gt0.
  have [N hN] := positive_reciprocal_nat_small he.
  have hty : ((y - e)%:E < extended_lower_limit t)%E.
    apply: lt_le_trans _ ht; by rewrite lte_fin; lra.
  have [M hM] := extended_lower_limit_strict_eventual
    (extended_lower_limit_laws t) hty.
  exists (maxn N M) => i hi.
  have hNi := leq_trans (leq_maxl N M) hi.
  have hMi := leq_trans (leq_maxr N M) hi.
  have hEi : eps i <= eps N by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat.
  have hBelow : (s (phi i) < (ratr q : R)%:E)%E.
    have eS : s (phi i) = (fine (s (phi i)))%:E := esym (fineK (hsFin i)).
    have eT : t (phi i) = (fine (t (phi i)))%:E := esym (fineK (htFin i)).
    have hSum := hPair i; rewrite eS eT -EFinD lte_fin in hSum.
    have hTail := hM (phi i) (leq_trans hMi (hIndex i)).
    rewrite eT lte_fin in hTail.
    have hSmall := le_lt_trans hEi hN.
    have eQ : x + (e + e) = ratr q.
      by rewrite -mulr2n -mulr_natr /e divfK ?pnatr_eq0 // addrC subrK.
    have hOneSide : fine (s (phi i)) + (y - e) <
        fine (s (phi i)) + fine (t (phi i)).
      by rewrite ltrD2l.
    have hOtherSide : x + y + eps i < x + y + e by rewrite ltrD2l.
    have eCancel : (x + (e + e)) + (y - e) = x + y + e by ring.
    rewrite eS lte_fin -eQ -(ltrD2r (y - e)) eCancel.
    exact: (lt_trans hOneSide (lt_trans hSum hOtherSide)).
  exact: lt_trans hBelow hqc.
exists phi; split=> //; split=> //; split.
  exact: hOne hu hv hUF hVF hWindow.
apply: (hOne v u b a hv hu hVF hUF) => i.
by rewrite addeC [b + a]addrC; exact: hWindow i.
Qed.
End NuDeformationWeightedConvergenceOrder.
