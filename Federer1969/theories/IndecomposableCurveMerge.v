(** Federer (1969), 4.2.25, p. 421: the combinatorial argument for
    T in P_1(R^n).  Supporting file.

    The assertion (d) "may be verified in the special case when
    T in P_1(R^n) by a simple combinatorial argument".  Here an arc is
    a pair (f, L) with 0 <= L, Lip(f) <= 1 and f constant on
    {t : t <= 0} and on {t : t >= L}; its current is f#[0, L].  A
    representation of T by a finite sequence of arcs (f_i, L_i) means
      T = sum_i f_i#[0, L_i]   and   M(T) = sum_i L_i.
    By 4.1.32, p. 393, every T in P_1(R^n) has such a representation by
    segments traversed with unit speed (IndecomposableCurveCell.v).
    Two arcs (f, L), (g, K) with f(L) = g(0) are joined into the arc
    (h, L + K), h(t) = f(t) for t <= L and h(t) = g(t - L) for t > L,
    with h#[0, L + K] = f#[0, L] + g#[0, K] (4.1.11, 4.1.14, 4.1.15).
    A representation of minimal length admits no such join of two
    distinct members. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentMassSealed PolyhedralCurrentUnion
  IndecomposableCurveSegment IndecomposableCurvePath
  IndecomposableCurveCell.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [indecomposable_add_rearrange]: commutativity and
    associativity of addition, used for the sums of Federer 4.2.25,
    p. 421. *)
Lemma indecomposable_add_rearrange (V : zmodType) (a b x y z : V) :
  (a + b) + (x + (y + z)) = x + (a + (y + (b + z))).
Proof.
by rewrite -addrA [RHS]addrCA (addrCA y b z) (addrCA x b (y + z)).
Qed.

(** Source for [indecomposable_swap_rearrange]: commutativity and
    associativity of addition, used for the sums of Federer 4.2.25,
    p. 421. *)
Lemma indecomposable_swap_rearrange (V : zmodType) (a b x y z : V) :
  x + (a + (y + (b + z))) = x + (b + (y + (a + z))).
Proof. by rewrite (addrCA a y) (addrCA a b) [in RHS](addrCA b y). Qed.

Section IndecomposableCurveMerge.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Fu d := (fun _ : E d => True).
Local Notation hFu d :=
  (fun (x : E d) (_ : True) => @norm_full_domain_interior R (E d) (N d) x).
Local Notation C d p := (@current_space R h2 d (Fu d) (hFu d) p).
Local Notation M d p T := (@CurrentMass.value R h2 d p (Fu d) (hFu d) T).
Local Notation seg d a b := (@indecomposable_segment R h2 d a b).
Local Notation path := (@indecomposable_path R h2 n).
Local Notation plip := (@indecomposable_path_lipschitz R n).
Local Notation arc := ((R -> E n) * R)%type.

(** Source for [indecomposable_arc]: (f, L) with 0 <= L, Lip(f) <= 1,
    f constant on {t : t <= 0} and on {t : t >= L}; f#[0, L] is the
    current of 4.2.25, p. 421.  Definition. *)
Definition indecomposable_arc (c : arc) : Prop :=
  [/\ 0 <= c.2, plip c.1 1, (forall t, t <= 0 -> c.1 t = c.1 0) &
    (forall t, c.2 <= t -> c.1 t = c.1 c.2)].

(** Source for [indecomposable_arcs]: every member of a finite
    sequence is an arc, Federer 4.2.25, p. 421.  Definition. *)
Definition indecomposable_arcs (s : seq arc) : Prop :=
  foldr (fun c P => indecomposable_arc c /\ P) True s.

(** Source for [indecomposable_arc_family]: T = sum_i f_i#[0, L_i]
    and M(T) = sum_i L_i, the representations used for P_1(R^n) in
    4.2.25, p. 421.  Definition. *)
Definition indecomposable_arc_family (T : C n 1%N) (s : seq arc) : Prop :=
  [/\ indecomposable_arcs s, T = \sum_(c <- s) path c.1 0 c.2 &
    M n 1%N T = (\sum_(c <- s) c.2)%:E].

(** Source for [indecomposable_arc_join]: the arc h with h(t) = f(t)
    for t <= L and h(t) = g(t - L) for t > L, of length L + K, joining
    (f, L) and (g, K), Federer 4.2.25, p. 421.  Definition. *)
Definition indecomposable_arc_join (c1 c2 : arc) : arc :=
  (fun t => if t <= c1.2 then c1.1 t else c2.1 (t - c1.2), c1.2 + c2.2).

(** Source for [indecomposable_arcs_cat]: the arcs of s1 ++ s2,
    Federer 4.2.25, p. 421. *)
Lemma indecomposable_arcs_cat (s1 s2 : seq arc) :
  indecomposable_arcs (s1 ++ s2) <->
  indecomposable_arcs s1 /\ indecomposable_arcs s2.
Proof.
elim: s1=> [|c s1 ih] /=; first by split=> // [[_ h]].
split; first by move=> [hc /ih [h1 h3]].
by move=> [[hc h1] h3]; split=> //; apply/ih.
Qed.

(** Source for [indecomposable_shift_lipschitz]: Lip(f o tau) =
    Lip(f) for a translation tau, Federer 2.2.7, p. 63. *)
Lemma indecomposable_shift_lipschitz (f : R -> E n) (L c : R) :
  plip f L -> plip (fun t => f (t + c)) L.
Proof.
move=> [hL hf]; split=> // s t.
by have := hf (s + c) (t + c); rewrite opprD addrACA subrr addr0.
Qed.

(** Source for [indecomposable_arc_join_arc]: the join of two arcs
    with f(L) = g(0) is an arc, Federer 4.2.25, p. 421; its Lipschitz
    bound follows from the triangle inequality through f(L) = g(0). *)
Lemma indecomposable_arc_join_arc (c1 c2 : arc) :
  indecomposable_arc c1 -> indecomposable_arc c2 -> c1.1 c1.2 = c2.1 0 ->
  indecomposable_arc (indecomposable_arc_join c1 c2).
Proof.
move=> [h10 [_ h1L] h1a h1b] [h20 [_ h2L] h2a h2b] e.
have key s t : s <= c1.2 -> c1.2 < t ->
    N n (c1.1 s - c2.1 (t - c1.2)) <= 1 * `|s - t|.
  move=> hs ht.
  have t1 := h1L s c1.2; have t2 := h2L 0 (t - c1.2).
  rewrite e mul1r in t1; rewrite mul1r in t2.
  have a1 : `|s - c1.2| = c1.2 - s by rewrite distrC ger0_norm // subr_ge0.
  have a2 : `|0 - (t - c1.2)| = t - c1.2.
    by rewrite sub0r normrN gtr0_norm // subr_gt0.
  have a3 : `|s - t| = t - s by rewrite distrC gtr0_norm // subr_gt0; lra.
  rewrite a1 in t1; rewrite a2 in t2; rewrite a3 mul1r.
  have eq : c1.1 s - c2.1 (t - c1.2) =
      (c1.1 s - c2.1 0) + (c2.1 0 - c2.1 (t - c1.2)).
    by rewrite addrA subrK.
  rewrite eq; apply: le_trans (real_seminorm_triangle (hN n).1 _ _) _.
  lra.
rewrite /indecomposable_arc_join /=; split.
- exact: addr_ge0.
- split; first exact: ler01.
  move=> s t /=; case: (lerP s c1.2)=> hs; case: (lerP t c1.2)=> ht.
  + exact: h1L.
  + exact: key.
  + rewrite (real_seminorm_subtract (hN n).1) distrC; exact: key.
  + have := h2L (s - c1.2) (t - c1.2).
    by rewrite opprB addrA subrK.
- move=> t ht /=.
  have ht1 : t <= c1.2 by lra.
  by rewrite ht1 h10 (h1a t ht).
- move=> t /= ht.
  case: (lerP t c1.2)=> ht1.
    have et : t = c1.2 by lra.
    have eL : c1.2 + c2.2 = c1.2 by lra.
    by rewrite eL lexx et.
  rewrite (h2b (t - c1.2)); last by lra.
  case: (lerP (c1.2 + c2.2) c1.2)=> hL.
    have eL : c2.2 = 0 by lra.
    by rewrite eL addr0 e.
  by rewrite addrC addKr.
Qed.

(** Source for [indecomposable_arc_join_current]: h#[0, L + K] =
    f#[0, L] + g#[0, K] for the join h of (f, L) and (g, K), Federer
    4.1.11, p. 365, 4.1.14, p. 371, and 4.1.15, p. 373. *)
Lemma indecomposable_arc_join_current (c1 c2 : arc) :
  indecomposable_arc c1 -> indecomposable_arc c2 -> c1.1 c1.2 = c2.1 0 ->
  path (indecomposable_arc_join c1 c2).1 0 (indecomposable_arc_join c1 c2).2
    = path c1.1 0 c1.2 + path c2.1 0 c2.2.
Proof.
move=> hc1 hc2 e.
have [hj0 hjL _ _] := indecomposable_arc_join_arc hc1 hc2 e.
have [h10 h1L _ _] := hc1; have [h20 h2L _ _] := hc2.
change (path (indecomposable_arc_join c1 c2).1 0 (c1.2 + c2.2) =
  path c1.1 0 c1.2 + path c2.1 0 c2.2).
rewrite -(@indecomposable_path_add R h2 n _ 0 c1.2 (c1.2 + c2.2)).
congr (_ + _).
  apply: (@indecomposable_path_agree R h2 n _ _ 1 1 0 c1.2 h10 hjL h1L).
  by move=> t /andP [_ ht]; rewrite /= ht.
have hsL := indecomposable_shift_lipschitz (- c1.2) h2L.
have hle : c1.2 <= c1.2 + c2.2 by lra.
rewrite (@indecomposable_path_agree R h2 n _ _ 1 1 c1.2 (c1.2 + c2.2) hle hjL
  hsL); last first.
  move=> t /andP [ht0 ht1] /=.
  case: (lerP t c1.2)=> ht; last by [].
  have et : t = c1.2 by lra.
  by rewrite et subrr e.
rewrite (indecomposable_path_shift _ _ _ (- c1.2) h2L) subrr.
by rewrite addrC addKr.
Qed.

(** Source for [indecomposable_merge_sum]: replacing two members c1,
    c2 of a sequence by a member j with F(j) = F(c1) + F(c2) keeps the
    sum, for the representations of 4.2.25, p. 421. *)
Lemma indecomposable_merge_sum (V : zmodType) (F : arc -> V)
    (s1 s2 s3 : seq arc) (c1 c2 j : arc) :
  F j = F c1 + F c2 ->
  \sum_(c <- j :: s1 ++ s2 ++ s3) F c =
    \sum_(c <- s1 ++ c1 :: s2 ++ c2 :: s3) F c.
Proof.
move=> e.
by rewrite !(big_cons, big_cat) /= e indecomposable_add_rearrange.
Qed.

(** Source for [indecomposable_arc_family_merge]: joining two members
    c1, c2 of a representation of T with f_1(L_1) = f_2(0) gives a
    representation of T, Federer 4.2.25, p. 421. *)
Lemma indecomposable_arc_family_merge (T : C n 1%N) (s1 s2 s3 : seq arc)
    (c1 c2 : arc) :
  indecomposable_arc_family T (s1 ++ c1 :: s2 ++ c2 :: s3) ->
  c1.1 c1.2 = c2.1 0 ->
  indecomposable_arc_family T
    (indecomposable_arc_join c1 c2 :: s1 ++ s2 ++ s3).
Proof.
move=> [hA hS hL] e.
move: hA=> /indecomposable_arcs_cat [hs1 /= [hc1 /indecomposable_arcs_cat
  [hs2 /= [hc2 hs3]]]].
split.
- split; first exact: indecomposable_arc_join_arc.
  by apply/indecomposable_arcs_cat; split=> //;
    apply/indecomposable_arcs_cat.
- rewrite hS; symmetry; apply: indecomposable_merge_sum.
  exact: indecomposable_arc_join_current.
- rewrite hL; congr (_%:E); symmetry.
  by apply: indecomposable_merge_sum.
Qed.

(** Source for [indecomposable_arc_family_minimal]: a representation
    of T of minimal length admits no join of two distinct members,
    Federer 4.2.25, p. 421. *)
Lemma indecomposable_arc_family_minimal (T : C n 1%N) (s : seq arc) :
  indecomposable_arc_family T s ->
  exists s', indecomposable_arc_family T s' /\
    forall s1 c1 s2 c2 s3, s' = s1 ++ c1 :: s2 ++ c2 :: s3 ->
      c1.1 c1.2 <> c2.1 0 /\ c2.1 c2.2 <> c1.1 0.
Proof.
elim: (size s) {-2}s (leqnn (size s))=> [|k ih] {}s hs hT.
  exists s; split=> // s1 c1 s2 c2 s3 e; exfalso.
  by move: hs; rewrite e size_cat /= addnS ltn0.
case: (pselect (exists s1 c1 s2 c2 s3,
  s = s1 ++ c1 :: s2 ++ c2 :: s3 /\
  (c1.1 c1.2 = c2.1 0 \/ c2.1 c2.2 = c1.1 0))); last first.
  move=> hno; exists s; split=> // s1 c1 s2 c2 s3 e.
  by split=> h; apply: hno; exists s1, c1, s2, c2, s3; split=> //;
    [left|right].
move=> [s1 [c1 [s2 [c2 [s3 [e hm]]]]]].
have hsz (j : arc) : (size (j :: s1 ++ s2 ++ s3) <= k)%N.
  by move: hs; rewrite e /= !size_cat /= !size_cat /= !addnS !ltnS.
case: hm=> hm.
  apply: (ih (indecomposable_arc_join c1 c2 :: s1 ++ s2 ++ s3) (hsz _)).
  apply: indecomposable_arc_family_merge hm.
  by rewrite -e.
have [hA hS hL] := hT; rewrite e in hA hS hL.
have hT' : indecomposable_arc_family T (s1 ++ c2 :: s2 ++ c1 :: s3).
  move: hA=> /indecomposable_arcs_cat [hs1 /= [hc1 /indecomposable_arcs_cat
    [hs2 /= [hc2 hs3]]]].
  split.
  - by apply/indecomposable_arcs_cat; split=> //; split=> //;
      apply/indecomposable_arcs_cat.
  - rewrite hS !(big_cat, big_cons) /=.
    exact: indecomposable_swap_rearrange.
  - rewrite hL !(big_cat, big_cons) /=.
    by rewrite indecomposable_swap_rearrange.
apply: (ih (indecomposable_arc_join c2 c1 :: s1 ++ s2 ++ s3) (hsz _)).
exact: indecomposable_arc_family_merge hT' hm.
Qed.

(** Source for [indecomposable_clamp]: the map t |-> min(max(t, 0), l)
    of R onto [0, l], used to traverse a segment with unit speed in
    4.2.25, p. 421.  Definition. *)
Definition indecomposable_clamp (l t : R) : R :=
  if t <= 0 then 0 else if t <= l then t else l.

(** Source for [indecomposable_clamp_lipschitz]: the clamp is
    Lipschitzian with constant 1, Federer 2.2.7, p. 63. *)
Lemma indecomposable_clamp_lipschitz (l s t : R) : 0 <= l ->
  `|indecomposable_clamp l s - indecomposable_clamp l t| <= `|s - t|.
Proof.
move=> hl.
have H (u v : R) : u <= v ->
    0 <= indecomposable_clamp l v - indecomposable_clamp l u <= v - u.
  move=> huv; rewrite /indecomposable_clamp.
  case: (lerP u 0)=> hu; case: (lerP v 0)=> hv;
    case: (lerP u l)=> hul; case: (lerP v l)=> hvl /=;
    apply/andP; split; lra.
case: (lerP s t)=> hst.
  have /andP [h0 h1] := H s t hst.
  by rewrite distrC (ger0_norm h0).
have /andP [h0 h1] := H t s (ltW hst).
by rewrite (ger0_norm h0).
Qed.

(** Source for [indecomposable_segment_arc]: the segment [p, q]
    traversed with unit speed, t |-> p + (min(max(t,0),l)/l) (q - p),
    l = |q - p|, Federer 4.2.25, p. 421.  Definition. *)
Definition indecomposable_segment_arc (p q : E n) : arc :=
  (fun t => p + (indecomposable_clamp (N n (q - p)) t / N n (q - p)) *:
    (q - p), N n (q - p)).

(** Source for [indecomposable_segment_arc_arc]: the unit speed
    segment is an arc, Federer 4.2.25, p. 421. *)
Lemma indecomposable_segment_arc_arc (p q : E n) :
  indecomposable_arc (indecomposable_segment_arc p q).
Proof.
set l := N n (q - p).
have hl : 0 <= l by exact: (real_seminorm_nonnegative (hN n).1).
rewrite /indecomposable_segment_arc -/l; split=> //=.
- split; first exact: ler01.
  move=> s t; rewrite opprD addrACA subrr add0r -scalerBl.
  rewrite (real_seminorm_scale (hN n).1) -/l -mulrBl normrM.
  have hil : 0 <= l^-1 by rewrite invr_ge0.
  rewrite (ger0_norm hil) mul1r -mulrA.
  have [l0|lp] := eqVneq l 0.
    by rewrite l0 invr0 !mulr0 normr_ge0.
  by rewrite mulVf // mulr1; apply: indecomposable_clamp_lipschitz.
- move=> t ht; rewrite /indecomposable_clamp ht lexx.
  by [].
- move=> t ht; rewrite /indecomposable_clamp.
  case: (lerP l 0)=> hl0.
    have l0 : l = 0 by lra.
    by rewrite l0 invr0 !mulr0.
  have ht0 : 0 < t by lra.
  rewrite lexx; case: (lerP t 0)=> ht1; first by exfalso; lra.
  case: (lerP t l)=> htl //.
  by have -> : t = l by lra.
Qed.

(** Source for [indecomposable_segment_arc_current]: the unit speed
    segment carries the current [p, q], Federer 4.1.11, p. 366, and
    4.1.15, p. 373. *)
Lemma indecomposable_segment_arc_current (p q : E n) :
  path (indecomposable_segment_arc p q).1 0
    (indecomposable_segment_arc p q).2 = seg n p q.
Proof.
have [hl0 hL _ _] := indecomposable_segment_arc_arc p q.
rewrite /indecomposable_segment_arc /= in hl0 hL *.
set l := N n (q - p) in hl0 hL *.
have [l0|lp] := eqVneq l 0.
  have eqp : q = p.
    by apply/eqP; rewrite -subr_eq0; apply/eqP; apply: (hN n).2.
  by rewrite l0 indecomposable_path_point eqp indecomposable_segment_point.
pose v := l^-1 *: (q - p).
have hA : plip (fun t => p + t *: v) (N n v).
  split; first exact: (real_seminorm_nonnegative (hN n).1).
  move=> s t; rewrite opprD addrACA subrr add0r -scalerBl.
  by rewrite (real_seminorm_scale (hN n).1) mulrC.
rewrite (@indecomposable_path_agree R h2 n _ _ 1 (N n v) 0 l hl0 hL hA);
  last first.
  move=> t /andP [ht0 ht1].
  rewrite /v scalerA /indecomposable_clamp.
  case: (lerP t 0)=> h; last by rewrite ht1.
  by have -> : t = 0 by lra.
rewrite indecomposable_path_affine /v !scalerA mul0r mulfV // scale0r.
rewrite scale1r.
by rewrite addr0 addrC subrK.
Qed.

(** Source for [indecomposable_arcs_nseq]: k copies of an arc are
    arcs, Federer 4.2.25, p. 421. *)
Lemma indecomposable_arcs_nseq (k : nat) (c : arc) :
  indecomposable_arc c -> indecomposable_arcs (nseq k c).
Proof. by move=> hc; elim: k=> //= k ih; split. Qed.

(** Source for [indecomposable_sum_nseq]: the sum over k copies of c
    is k F(c), for the sums of 4.1.32, p. 393. *)
Lemma indecomposable_sum_nseq (V : zmodType) (F : arc -> V) (k : nat)
    (c : arc) :
  \sum_(x <- nseq k c) F x = F c *+ k.
Proof.
elim: k=> [|k ih]; first by rewrite big_nil mulr0n.
by rewrite /= big_cons ih mulrS.
Qed.

(** Source for [indecomposable_polyhedral_arc_family]: every T in
    P_1(R^n) has a representation by unit speed segments, from
    4.1.32, p. 393 (IndecomposableCurveCell.v), Federer 4.2.25,
    p. 421. *)
Lemma indecomposable_polyhedral_arc_family (T : C n 1%N) :
  @is_integral_polyhedral_current R h2 n 1%N (Fu n) (hFu n) T ->
  exists s, indecomposable_arc_family T s.
Proof.
move=> hT.
have [q [r [p0 [p1 [eT eM]]]]] :=
  @indecomposable_polyhedral_segments R h2 n T hT.
pose g i := indecomposable_segment_arc (p0 i) (p1 i).
exists (flatten [seq nseq (r i) (g i) | i <- index_enum 'I_q]); split.
- elim: (index_enum 'I_q)=> //= i l ih.
  apply/indecomposable_arcs_cat; split=> //.
  exact/indecomposable_arcs_nseq/indecomposable_segment_arc_arc.
- rewrite eT big_flatten big_map /=.
  apply: eq_bigr=> i _.
  by rewrite indecomposable_sum_nseq indecomposable_segment_arc_current
    scaler_nat.
- rewrite eM big_flatten big_map /=; congr (_%:E).
  apply: eq_bigr=> i _.
  by rewrite indecomposable_sum_nseq mulr_natl.
Qed.
End IndecomposableCurveMerge.
