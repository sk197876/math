(** Federer (1969), 4.2.6, p. 404: sigma_m on the set B.  For x in B,
    u_m(x) = x_(m+1) and
      sigma_m(x) = (x_1/x_(m+1), ..., x_m/x_(m+1), 1, ..., 1) in B
    in case x_(m+1) > 0; hence sigma_m agrees on B ~ W''_(n-m-1) with
    the central projection p_m of 4.2.4, and sigma_m = xi o p_m o xi^-1
    on xi(B ~ W''_(n-m-1)) for xi in Xi.  Further:
      B /\ W'_(m+1) = B /\ {x : x_i = 1 for i = m+2, ..., n},
      B /\ W''_(n-m-1) = B /\ {x : x_i = 0 for i = 1, ..., m+1},
      B /\ W'_(m+1) /\ W''_(n-m-1) = {c},
      x = (1 - x_(m+1)) c + x_(m+1) sigma_m(x)
        for x in B /\ W'_(m+1) ~ W''_(n-m-1),
    sigma_m is projective on xi(B ~ W''_(n-m-1)) (4.1.32), and for a
    simplex E in xi(B ~ W''_(n-m-1)) the set sigma_m(E) is the simplex
    spanned by the images of the vertices, while sigma_(m+1)(E) lies in
    the convex hull of {xi(c)} \/ sigma_m(E).
    Indexing: coordinates are indexed by 'I_n from 0, so Federer's
    x_(m+1) is [x k] with k : 'I_n and m = k. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals zify lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm AffineMaps InnerConvex ConvexHull ProjectiveSegmentMaps
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionOrder
  CubicalRetraction CubicalRetractionComposition CubicalRetractionSymmetry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalCentralProjection.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Local Notation B := (@cubical_chamber R n).
Local Notation Xi := (@cubical_symmetry_group R n).
Implicit Types (x y a b : X) (xi : X -> X) (k : 'I_n).

(** Source for [cubical_central_projection]: the central projection of
    Federer 4.2.4, p. 401, in the case used in 4.2.6, p. 404:
    p_m(x) = (x_1/x_(m+1), ..., x_m/x_(m+1), 1, ..., 1), with centre
    the plane {x : x_i = 0 for i <= m+1} and screen
    {x : x_i = 1 for i >= m+1}; here m = k. *)
Definition cubical_central_projection k x : X :=
  [ffun i : 'I_n => if (i < k)%N then x i / x k else 1].

Local Notation p := cubical_central_projection.

(** Source for [cubical_chamber_vertex]: the point c of Federer 4.2.6,
    p. 404, with c_i = 0 for i <= m+1 and c_i = 1 for i > m+1. *)
Definition cubical_chamber_vertex k : X :=
  [ffun i : 'I_n => if (i <= k)%N then 0 else 1].

Lemma cubical_combE a b (s t : R) i :
  (s *: a + t *: b) i = s * a i + t * b i.
Proof. by rewrite !ffunE. Qed.

Lemma cubical_chamber_entry x i : B x -> 0 <= x i <= 1.
Proof. by case=> h _; exact: h. Qed.

Lemma cubical_chamber_mono x (i j : 'I_n) : B x -> (i <= j)%N -> x i <= x j.
Proof. by case=> _ h; exact: h. Qed.

Lemma cubical_even0 : cubical_even (0 : R).
Proof. by apply/cubical_evenP; exists 0; rewrite mulr0z mulr0. Qed.

Let even_zero : cubical_even_point (0 : X).
Proof. by move=> i; rewrite ffunE cubical_even0. Qed.

Let close_zero x : B x -> forall i, `|x i - (0 : X) i| <= 1.
Proof.
move=> hx i; rewrite ffunE subr0.
have /andP [h0 h1] := cubical_chamber_entry i hx.
by rewrite ger0_norm.
Qed.

(** Source for [federer_4_2_6_weight_chamber]: "If x in B, then
    u_m(x) = x_(m+1)", Federer 4.2.6, p. 404 (m = k < n). *)
Theorem federer_4_2_6_weight_chamber k x : B x -> u k x = x k.
Proof.
move=> hx; rewrite (federer_4_2_6_weight_lattice (ltn_ord k) even_zero
  (close_zero hx)).
have -> : (fun i => `|x i - (0 : X) i|) = (fun i => x i).
  apply: funext=> i; rewrite ffunE subr0 ger0_norm //.
  by have /andP [] := cubical_chamber_entry i hx.
rewrite (cubical_order_statistic_sorted (ltn_ord k)).
  by congr (x _); apply: val_inj.
by move=> i j; exact: cubical_chamber_mono.
Qed.

(** Source for [federer_4_2_6_retraction_chamber]: sigma_m(x) =
    (x_1/x_(m+1), ..., x_m/x_(m+1), 1, ..., 1) for x in B with
    x_(m+1) > 0, Federer 4.2.6, p. 404. *)
Theorem federer_4_2_6_retraction_chamber k x :
  B x -> 0 < x k -> sigma k x = p k x.
Proof.
move=> hx hk.
have hu : 0 < u k x by rewrite federer_4_2_6_weight_chamber.
apply/ffunP=> i.
rewrite (federer_4_2_6_retraction_lattice even_zero (close_zero hx) hu).
rewrite federer_4_2_6_weight_chamber // !ffunE subr0 add0r.
have /andP [h0 h1] := cubical_chamber_entry i hx.
case: ltnP=> hik.
- apply: cubical_clamp_id; apply/andP; split.
    have : 0 <= x i / x k by rewrite divr_ge0 // ltW.
    lra.
  rewrite ler_pdivrMr // mul1r.
  exact: cubical_chamber_mono (ltnW hik).
- apply: cubical_clamp_ge1; rewrite ler_pdivlMr // mul1r.
  exact: cubical_chamber_mono.
Qed.

(** Source for [federer_4_2_6_central_projection_chamber]: the value
    p_m(x) lies in B, Federer 4.2.6, p. 404 ("... , 1) in B"). *)
Theorem federer_4_2_6_central_projection_chamber k x :
  B x -> 0 < x k -> B (p k x).
Proof.
move=> hx hk; split=> [i|i j hij]; rewrite !ffunE.
- case: ltnP=> hik; last by rewrite ler01 lexx.
  have /andP [h0 h1] := cubical_chamber_entry i hx.
  apply/andP; split; first by rewrite divr_ge0 // ltW.
  rewrite ler_pdivrMr // mul1r.
  exact: cubical_chamber_mono (ltnW hik).
- case: (ltnP i k)=> hik; case: (ltnP j k)=> hjk //.
  + by rewrite ler_pM2r ?invr_gt0 //; exact: cubical_chamber_mono.
  + by rewrite ler_pdivrMr // mul1r; exact: cubical_chamber_mono (ltnW hik).
  + by have := leq_trans hik hij; rewrite leqNgt hjk.
Qed.

(** Source for [federer_4_2_6_chamber_dual_skeleton]:
    B /\ W''_(n-m-1) = B /\ {x : x_(m+1) = 0}, the domain statement
    behind "sigma_m is projective on xi(B ~ W''_(n-m-1))", Federer
    4.2.6, p. 404. *)
Theorem federer_4_2_6_chamber_dual_skeleton k x :
  B x -> cubical_dual_skeleton n (n - k.+1) x <-> x k = 0.
Proof.
move=> hx; rewrite (federer_4_2_6_weight_zero R (ltn_ord k)) /=.
by rewrite federer_4_2_6_weight_chamber.
Qed.

(** Source for [federer_4_2_6_retraction_symmetry_chamber]: the
    statement sigma_m | xi(B ~ W''_(n-m-1)) = xi o p_m o xi^-1 for xi in
    Xi, Federer 4.2.6, p. 404 ("sigma_m agrees on B with the particular
    central projection discussed in 4.2.4"), in the form
    sigma_m(xi(y)) = xi(p_m(y)) for y in B with y_(m+1) > 0. *)
Theorem federer_4_2_6_retraction_symmetry_chamber k xi y :
  Xi xi -> B y -> 0 < y k -> sigma k (xi y) = xi (p k y).
Proof.
move=> [_ _ _ hs] hy hk.
rewrite hs ?federer_4_2_6_weight_chamber //; last exact: ltnW (ltn_ord k).
by rewrite federer_4_2_6_retraction_chamber.
Qed.

(** Supporting: u_m(xi(y)) = y_(m+1) for xi in Xi and y in B. *)
Lemma cubical_weight_symmetry_chamber k xi y :
  Xi xi -> B y -> u k (xi y) = y k.
Proof.
move=> [_ _ hu _] hy.
by rewrite hu ?federer_4_2_6_weight_chamber //; exact: ltnW (ltn_ord k).
Qed.

Let count_card (P : pred 'I_n) : count P (enum 'I_n) = #|[pred i | P i]|.
Proof. by rewrite cardE enumT /enum_mem size_filter. Qed.

Let card_ord_lt (l : nat) : (l <= n)%N ->
  #|[pred i : 'I_n | (i < l)%N]| = l.
Proof.
move=> hl; rewrite -count_card.
have -> : count (fun i : 'I_n => (i < l)%N) (enum 'I_n) =
    count (fun j => (j < l)%N) (map val (enum 'I_n)) by rewrite count_map.
by rewrite val_enum_ord count_iota_lt.
Qed.

Let card_ord_gt (l : nat) : (l < n)%N ->
  #|[pred i : 'I_n | (l < i)%N]| = (n - l.+1)%N.
Proof.
move=> hl; have hc := cardC [pred i : 'I_n | (i < l.+1)%N].
rewrite card_ord (card_ord_lt hl) in hc.
rewrite -[n in RHS]hc addKn; apply: eq_card=> i.
by rewrite !inE ltnS ltnNge.
Qed.

Lemma cubical_unit_odd (t : R) : 0 <= t <= 1 -> cubical_odd t = (t == 1).
Proof.
move=> /andP [h0 h1]; rewrite -cubical_even_distance1.
by rewrite (cubical_even_distance_eq cubical_even0) ?subr0 ?ger0_norm.
Qed.

Lemma cubical_unit_even (t : R) : 0 <= t <= 1 -> cubical_even t = (t == 0).
Proof.
move=> /andP [h0 h1]; rewrite -cubical_even_distance0.
by rewrite (cubical_even_distance_eq cubical_even0) ?subr0 ?ger0_norm.
Qed.

(** Source for [federer_4_2_6_chamber_skeleton]:
    B /\ W'_(m+1) = B /\ {x : x_i = 1 for i = m+2, ..., n}, Federer
    4.2.6, p. 404. *)
Theorem federer_4_2_6_chamber_skeleton k x :
  B x -> cubical_skeleton n k.+1 x <-> forall i : 'I_n, (k < i)%N -> x i = 1.
Proof.
move=> hx; rewrite federer_4_2_5_skeleton /=.
have -> : #|[pred i | cubical_odd (x i)]| = #|[pred i | x i == 1]|.
  apply: eq_card=> i; rewrite !inE cubical_unit_odd //.
  exact: cubical_chamber_entry.
split=> h.
- move=> i hi; apply/eqP; apply/negP=> hne.
  have hsub : [pred j | x j == 1] \subset [pred j : 'I_n | (i < j)%N].
    apply/fintype.subsetP=> j; rewrite !inE=> /eqP hj.
    rewrite ltnNge; apply/negP=> hji; apply: hne.
    have := cubical_chamber_mono hx hji.
    have /andP [_ h1] := cubical_chamber_entry i hx.
    by rewrite hj=> h2; apply/eqP; apply: le_anti; rewrite h1 h2.
  have := leq_trans h (subset_leq_card hsub).
  rewrite card_ord_gt //; have := ltn_ord i; lia.
- apply: (leq_trans _ (subset_leq_card (_ : [pred j : 'I_n | (k < j)%N]
    \subset [pred j | x j == 1]))).
    by rewrite card_ord_gt.
  by apply/fintype.subsetP=> j; rewrite !inE=> /h ->.
Qed.

(** Source for [federer_4_2_6_chamber_dual_zero]:
    B /\ W''_(n-m-1) = B /\ {x : x_i = 0 for i = 1, ..., m+1}, Federer
    4.2.6, p. 404. *)
Theorem federer_4_2_6_chamber_dual_zero k x :
  B x -> cubical_dual_skeleton n (n - k.+1) x <->
    forall i : 'I_n, (i <= k)%N -> x i = 0.
Proof.
move=> hx; rewrite federer_4_2_5_dual_skeleton /= subKn ?ltn_ord //.
have -> : #|[pred i | cubical_even (x i)]| = #|[pred i | x i == 0]|.
  apply: eq_card=> i; rewrite !inE cubical_unit_even //.
  exact: cubical_chamber_entry.
split=> h.
- move=> i hi; apply/eqP; apply/negP=> hne.
  have hsub : [pred j | x j == 0] \subset [pred j : 'I_n | (j < i)%N].
    apply/fintype.subsetP=> j; rewrite !inE=> /eqP hj.
    rewrite ltnNge; apply/negP=> hij; apply: hne.
    have := cubical_chamber_mono hx hij.
    have /andP [h0 _] := cubical_chamber_entry i hx.
    by rewrite hj=> h2; apply/eqP; apply: le_anti; rewrite h0 h2.
  have := leq_trans h (subset_leq_card hsub).
  rewrite card_ord_lt; last exact: ltnW (ltn_ord i).
  lia.
- apply: (leq_trans _ (subset_leq_card (_ : [pred j : 'I_n | (j < k.+1)%N]
    \subset [pred j | x j == 0]))).
    by rewrite card_ord_lt ?ltn_ord.
  by apply/fintype.subsetP=> j; rewrite !inE ltnS=> /h ->.
Qed.

(** Source for [federer_4_2_6_chamber_vertex]: B /\ W'_(m+1) /\
    W''_(n-m-1) consists of the single point c, Federer 4.2.6, p. 404. *)
Theorem federer_4_2_6_chamber_vertex k :
  B `&` cubical_skeleton n k.+1 `&` cubical_dual_skeleton n (n - k.+1) =
    [set cubical_chamber_vertex k].
Proof.
have hc : B (cubical_chamber_vertex k).
  split=> [i|i j hij]; rewrite !ffunE.
  - by case: ifP; rewrite ?lexx ?ler01.
  - case: (leqP i k)=> hik; case: (leqP j k)=> hjk //; rewrite ?ler01.
    by have := leq_trans hij hjk; rewrite leqNgt hik.
apply/seteqP; split=> x.
- move=> [[hx hs] hd]; apply/ffunP=> i; rewrite ffunE.
  case: leqP=> hik.
  + exact: (iffLR (federer_4_2_6_chamber_dual_zero k hx) hd i hik).
  + exact: (iffLR (federer_4_2_6_chamber_skeleton k hx) hs i hik).
- move=> ->; split; first split=> //.
  + apply/(federer_4_2_6_chamber_skeleton k hc)=> i hi.
    by rewrite ffunE leqNgt hi.
  + apply/(federer_4_2_6_chamber_dual_zero k hc)=> i hi.
    by rewrite ffunE hi.
Qed.

(** Source for [federer_4_2_6_chamber_segment]: x = (1 - x_(m+1)) c +
    x_(m+1) sigma_m(x) for x in B /\ W'_(m+1) ~ W''_(n-m-1), Federer
    4.2.6, p. 404. *)
Theorem federer_4_2_6_chamber_segment k x :
  B x -> cubical_skeleton n k.+1 x -> 0 < x k ->
  x = (1 - x k) *: cubical_chamber_vertex k + x k *: sigma k x.
Proof.
move=> hx hs hk; rewrite federer_4_2_6_retraction_chamber //.
have h1 := iffLR (federer_4_2_6_chamber_skeleton k hx) hs.
apply/ffunP=> i; rewrite cubical_combE !ffunE.
case: (ltngtP i k)=> hik.
- by rewrite mulr0 add0r mulrC divfK ?gt_eqF.
- by rewrite !mulr1 subrK h1.
- by rewrite mulr0 add0r mulr1 (val_inj hik).
Qed.

Lemma cubical_chamber_convex a b (s : R) :
  B a -> B b -> 0 <= s <= 1 -> B ((1 - s) *: a + s *: b).
Proof.
move=> ha hb /andP [hs0 hs1]; split=> [i|i j hij]; rewrite !cubical_combE.
- have /andP [a0 a1] := cubical_chamber_entry i ha.
  have /andP [b0 b1] := cubical_chamber_entry i hb.
  apply/andP; split; nra.
- have := cubical_chamber_mono ha hij; have := cubical_chamber_mono hb hij.
  nra.
Qed.

Let pos_comb (s c d : R) : 0 < c -> 0 < d -> 0 <= s <= 1 ->
  0 < (1 - s) * c + s * d.
Proof.
move=> hc hd /andP [hs0 hs1]; have [hs|hs] := ltrP s 1.
- have : 0 < (1 - s) * c by rewrite mulr_gt0 // subr_gt0.
  have : 0 <= s * d by rewrite mulr_ge0 // ltW.
  lra.
- have -> : s = 1 by apply: le_anti; rewrite hs1 hs.
  by rewrite subrr mul0r add0r mul1r.
Qed.

(** Supporting: the central projection maps the segment from a to b
    onto the segment from p(a) to p(b), with the explicit parameter. *)
Lemma cubical_central_projection_segment k a b (s : R) :
  0 < a k -> 0 < b k -> 0 <= s <= 1 ->
  p k ((1 - s) *: a + s *: b) =
    (1 - s * b k / ((1 - s) * a k + s * b k)) *: p k a +
    (s * b k / ((1 - s) * a k + s * b k)) *: p k b.
Proof.
move=> ha hb hs; have hD := pos_comb ha hb hs.
apply/ffunP=> i; rewrite ffunE !cubical_combE !ffunE.
case: ltnP=> _.
- by field; rewrite ?gt_eqF.
- by rewrite mulr1 mulr1 subrK.
Qed.

Lemma cubical_segment_parameter (s c d : R) : 0 < c -> 0 < d ->
  0 <= s <= 1 -> 0 <= s * d / ((1 - s) * c + s * d) <= 1.
Proof.
move=> hc hd hs; have hD := pos_comb hc hd hs.
have /andP [hs0 hs1] := hs.
apply/andP; split; first by rewrite divr_ge0 ?mulr_ge0 // ltW.
rewrite ler_pdivrMr // mul1r.
have : 0 <= (1 - s) * c by rewrite mulr_ge0 ?subr_ge0 // ltW.
lra.
Qed.

Lemma cubical_symmetric_domain_convex k xi : Xi xi ->
  is_inner_convex (xi @` [set y | B y /\ 0 < y k]).
Proof.
move=> hxi a b [a' [ha' hak] <-] [b' [hb' hbk] <-] s hs0 hs1.
have hs : 0 <= s <= 1 by rewrite hs0 hs1.
exists ((1 - s) *: a' + s *: b').
  split; first exact: cubical_chamber_convex.
  by rewrite cubical_combE; exact: pos_comb.
by rewrite (federer_4_2_6_symmetry_affine hxi) // subrK.
Qed.

(** Source for [federer_4_2_6_retraction_projective]: "sigma_m is
    projective on xi(B ~ W''_(n-m-1)) whenever xi in Xi", Federer 4.2.6,
    p. 404, with the definition of projective of 4.1.32, p. 392. *)
Theorem federer_4_2_6_retraction_projective k xi : Xi xi ->
  is_projective_on (xi @` [set y | B y /\ 0 < y k]) (sigma k).
Proof.
move=> hxi a b [a' [ha' hak] <-] [b' [hb' hbk] <-] s hs0 hs1.
have hs : 0 <= s <= 1 by rewrite hs0 hs1.
have haff := federer_4_2_6_symmetry_affine hxi.
have hy := cubical_chamber_convex ha' hb' hs.
have hyk : 0 < ((1 - s) *: a' + s *: b') k.
  by rewrite cubical_combE; exact: pos_comb.
set t := s * b' k / ((1 - s) * a' k + s * b' k).
have /andP [ht0 ht1] := cubical_segment_parameter hak hbk hs.
exists t; split=> //; split=> //.
rewrite -(haff _ _ _ _ (subrK s 1)).
rewrite !federer_4_2_6_retraction_symmetry_chamber //.
by rewrite cubical_central_projection_segment // haff // subrK.
Qed.

(** Source for [federer_4_2_6_retraction_simplex]: "for every j
    dimensional simplex E in xi(B ~ W''_(n-m-1)), sigma_m(E) is a
    simplex with dimension at most j", Federer 4.2.6, p. 404: the image
    of the convex hull of v_0, ..., v_j is the convex hull of
    sigma_m(v_0), ..., sigma_m(v_j). *)
Theorem federer_4_2_6_retraction_simplex k xi j (v : 'I_j.+1 -> X) :
  Xi xi -> (forall i, (xi @` [set y | B y /\ 0 < y k]) (v i)) ->
  sigma k @` convex_hull [set x | exists i, v i = x] =
    convex_hull [set x | exists i, sigma k (v i) = x].
Proof.
move=> hxi hv.
set D := xi @` [set y | B y /\ 0 < y k].
set S := [set x | exists i, v i = x].
have hD := cubical_symmetric_domain_convex (k := k) hxi.
have hSD : S `<=` D by move=> x [i <-]; exact: hv.
have hED : convex_hull S `<=` D by exact: convex_hull_least.
have himg : sigma k @` S = [set x | exists i, sigma k (v i) = x].
  apply/seteqP; split=> x.
  - by case=> y [i <-] <-; exists i.
  - by case=> i <-; exists (v i)=> //; exists i.
apply/seteqP; split.
  rewrite -himg; apply: (projective_convex_hull_image hD hSD).
  exact: (federer_4_2_6_retraction_projective (k := k) hxi).
apply: convex_hull_least.
  by move=> x [i <-]; exists (v i)=> //; apply: convex_hull_includes; exists i.
move=> _ _ [a ha <-] [b hb <-] t ht0 ht1.
have ht : 0 <= t <= 1 by rewrite ht0 ht1.
have [a' [ha' hak] ea] := hED a ha.
have [b' [hb' hbk] eb] := hED b hb.
set s := t * a' k / ((1 - t) * b' k + t * a' k).
have hs : 0 <= s <= 1.
  have := cubical_segment_parameter (s := t) hbk hak ht.
  by rewrite /s.
have /andP [hs0 hs1] := hs.
exists ((1 - s) *: a + s *: b).
  exact: convex_hull_convex.
have haff := federer_4_2_6_symmetry_affine hxi.
have hy := cubical_chamber_convex ha' hb' hs.
have hyk : 0 < ((1 - s) *: a' + s *: b') k.
  by rewrite cubical_combE; exact: pos_comb.
rewrite -ea -eb -(haff _ _ _ _ (subrK s 1)).
rewrite !federer_4_2_6_retraction_symmetry_chamber //.
rewrite cubical_central_projection_segment // -(haff _ _ _ _ (subrK t 1)).
have hDt := pos_comb hbk hak ht.
congr (xi (_ *: _ + _ *: _)); rewrite /s.
- by field; rewrite ?gt_eqF //; nra.
- by field; rewrite ?gt_eqF //; nra.
Qed.

(** Supporting: sigma_m maps B ~ W''_(n-m-1) into B. *)
Lemma cubical_retraction_chamber_closed m y : (m <= n)%N ->
  B y -> 0 < u m y -> B (sigma m y).
Proof.
move=> hmn hy hu; case: (ltnP m n)=> hm.
  have hk : 0 < y (Ordinal hm).
    by rewrite -(federer_4_2_6_weight_chamber (Ordinal hm) hy).
  have -> : sigma m y = sigma (Ordinal hm) y by [].
  rewrite federer_4_2_6_retraction_chamber //.
  exact: federer_4_2_6_central_projection_chamber.
have em : m = n by apply/eqP; rewrite eqn_leq hmn hm.
have hsk : cubical_skeleton n m y.
  by rewrite federer_4_2_5_skeleton /= em subnn.
by have [_ ->] := federer_4_2_6_skeleton_fixed hmn hsk.
Qed.

(** Source for [federer_4_2_6_retraction_simplex_hull]: "sigma_(m+1)(E)
    is contained in the convex hull of {xi(c)} \/ sigma_m(E)" for every
    simplex E in xi(B ~ W''_(n-m-1)), Federer 4.2.6, p. 404; obtained
    by replacing x by sigma_(m+1)(x) in the segment identity. *)
Theorem federer_4_2_6_retraction_simplex_hull k xi j (v : 'I_j.+1 -> X) :
  Xi xi -> (forall i, (xi @` [set y | B y /\ 0 < y k]) (v i)) ->
  sigma k.+1 @` convex_hull [set x | exists i, v i = x] `<=`
    convex_hull ([set xi (cubical_chamber_vertex k)] `|`
      sigma k @` convex_hull [set x | exists i, v i = x]).
Proof.
move=> hxi hv _ [x hx <-].
have hD := cubical_symmetric_domain_convex (k := k) hxi.
have hED : convex_hull [set x | exists i, v i = x] `<=`
    xi @` [set y | B y /\ 0 < y k].
  by apply: convex_hull_least=> // y [i <-]; exact: hv.
have [y [hy hyk] ex] := hED x hx.
have hk1 : (k.+1 <= n)%N := ltn_ord k.
have huk : 0 < u k y by rewrite federer_4_2_6_weight_chamber.
have hu1 : 0 < u k.+1 y.
  exact: lt_le_trans huk (federer_4_2_6_weight_succ y (ltn_ord k)).
have [_ _ _ hs] := hxi.
have hkn : (k <= n)%N := ltnW (ltn_ord k).
have [hpos hcomp] := federer_4_2_6_retraction_compose (ltn_ord k) huk.
set y' := sigma k.+1 y.
have hy' : B y' := cubical_retraction_chamber_closed hk1 hy hu1.
have hy'k : 0 < y' k by rewrite -federer_4_2_6_weight_chamber.
have hsk : cubical_skeleton n k.+1 y'.
  exact: federer_4_2_6_retraction_skeleton.
have hseg := federer_4_2_6_chamber_segment hy' hsk hy'k.
have /andP [t0 t1] := cubical_chamber_entry k hy'.
rewrite -ex hs // -/y' hseg (federer_4_2_6_symmetry_affine hxi) ?subrK //.
rewrite /y' hcomp -hs // ex.
apply: convex_hull_convex=> //.
- by apply: convex_hull_includes; left.
- by apply: convex_hull_includes; right; exists x.
Qed.

End CubicalCentralProjection.
