(** Federer (1969), 4.2.6, p. 404: "A is the union of an L^n almost
    disjointed family of 2^n n! images of B under transformations in Xi,
    and R^n = U{xi(B) : xi in Xi}"; moreover Xi is countable.  The images
    are those under the signed permutations, indexed by the 2^n n!
    elements of {ffun 'I_n -> bool} * 'S_n; distinct indices give images
    meeting in an L^n null set, because at a generic point x (see
    CubicalRetractionNull.v) the index is recovered from the signs of the
    coordinates and the order of the |x_i|.  Countability: every xi in Xi
    maps the vertex set W'_0 into itself, is affine, and is therefore
    determined by the n + 1 integral points xi(b_j), b_j = (1, ..., 3,
    ..., 1) or (1, ..., 1).  Federer uses the countability in the words
    "since Xi is countable". *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets cardinality reals constructive_ereal zify lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic EuclideanLebesgueDimensions AffineMaps
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionOrder
  CubicalRetraction CubicalRetractionSymmetry CubicalRetractionNull
  CubicalRetractionSignedPermutation CubicalRetractionCentral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalChambers.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Local Notation B := (@cubical_chamber R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation Xi := (@cubical_symmetry_group R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation xi := (@cubical_signed_permutation R n).
Local Notation J := ({ffun 'I_n -> bool} * 'S_n)%type.
Implicit Types (x y z : X) (p q : J).

(** Supporting: every family a is b o pi for an increasing b and a
    permutation pi. *)
Lemma cubical_sort_permutation (a : 'I_n -> R) :
  exists (b : 'I_n -> R) (pi : 'S_n),
    (forall i, a i = b (pi i)) /\
    (forall j j' : 'I_n, (j <= j')%N -> b j <= b j').
Proof.
pose s := [seq a i | i <- enum 'I_n].
have hs : size (sort <=%R s) == n.
  by rewrite size_sort size_map size_enum_ord.
pose t := Tuple hs.
have hp : perm_eq s t by rewrite perm_sym perm_sort.
have [pi hpi] := tuple_permP hp.
exists (fun j => tnth t j), pi; split.
- move=> i; have := congr1 (fun r : seq R => nth 0 r i) hpi.
  rewrite /= /s (nth_map i) ?size_enum_ord // nth_ord_enum=> ->.
  by rewrite ?nth_mktuple.
- move=> j j' hjj'; rewrite !(tnth_nth 0).
  apply: (sorted_leq_nth le_trans lexx 0 (sort_sorted le_total s))=> //;
    by rewrite inE size_sort size_map size_enum_ord.
Qed.

Lemma cubical_signed_permutation_abs (s : {ffun 'I_n -> bool}) (pi : 'S_n)
    (b : X) (i : 'I_n) :
  0 <= b (pi i) -> `|xi s pi b i| = b (pi i).
Proof.
move=> hb; rewrite ffunE normrM normrX normrN normr1 expr1n mul1r.
exact: ger0_norm.
Qed.

(** Source for [federer_4_2_6_cube_union]: A is the union of the images
    of B under the 2^n n! signed permutations, Federer 4.2.6, p. 404. *)
Theorem federer_4_2_6_cube_union :
  A = \bigcup_(p in [set: J]) xi p.1 p.2 @` B.
Proof.
apply/seteqP; split=> x.
- move=> hx.
  have [b [pi [hab hb]]] := cubical_sort_permutation (fun i => `|x i|).
  pose bb : X := [ffun j => b j].
  pose s : {ffun 'I_n -> bool} := [ffun i => x i < 0].
  exists (s, pi)=> //; exists bb.
    split=> [j|j j' hjj']; rewrite !ffunE; last exact: hb.
    have e : b j = `|x (pi^-1 j)%g| by rewrite hab permKV.
    by rewrite e normr_ge0 hx.
  apply/ffunP=> i; rewrite !ffunE -hab.
  case: ltrP=> hxi.
  + by rewrite expr1 mulN1r ltr0_norm // opprK.
  + by rewrite expr0 mul1r ger0_norm.
- move=> [[s pi] _ [b [hb _] <-]] i /=.
  have /andP [b0 b1] := hb (pi i).
  by rewrite cubical_signed_permutation_abs.
Qed.

(** Source for [federer_4_2_6_cube_chamber_count]: the family of images
    of B in [federer_4_2_6_cube_union] has 2^n n! indices, Federer 4.2.6,
    p. 404. *)
Theorem federer_4_2_6_cube_chamber_count : #|{: J}| = (2 ^ n * n`!)%N.
Proof. by rewrite card_prod card_ffun card_bool card_ord card_Sn. Qed.

Let generic_index p q x : cubical_generic_point x ->
  (xi p.1 p.2 @` B) x -> (xi q.1 q.2 @` B) x -> p = q.
Proof.
case: p q=> [s pi] [s' pi'] [hint hdist] /= [b hb eb] [b' hb' eb'].
have hA : A x.
  by rewrite federer_4_2_6_cube_union; exists (s, pi)=> //; exists b.
have hd i : cubical_even_distance (x i) = `|x i|.
  by rewrite (cubical_even_distance_eq (cubical_even0 R)) ?subr0 // hA.
have hx0 i : 0 < `|x i|.
  rewrite normr_gt0; apply: contra (hint i)=> /eqP ->.
  exact: rpred0.
have hb0 (c : X) j : B c -> 0 <= c j.
  by move=> hc; have /andP [] := cubical_chamber_entry j hc.
have ha i : `|x i| = b (pi i).
  by rewrite -eb cubical_signed_permutation_abs // hb0.
have ha' i : `|x i| = b' (pi' i).
  by rewrite -eb' cubical_signed_permutation_abs // hb0.
have hth (c : X) (rho : 'S_n) (j : 'I_n) : B c ->
    (forall i, `|x i| = c (rho i)) ->
    c j = cubical_order_statistic (fun i => `|x i|) j.
  move=> hc hrho.
  have -> : (fun i => `|x i|) = (fun i => c (rho i)).
    by apply: funext=> i; exact: hrho.
  rewrite (cubical_order_statistic_perm (fun i => c i)).
  rewrite (cubical_order_statistic_sorted (ltn_ord j)); last first.
    by move=> i i'; exact: cubical_chamber_mono.
  by congr (c _); apply: val_inj.
have ebb : b = b'.
  by apply/ffunP=> j; rewrite (hth b pi) // (hth b' pi').
have hinj : forall j j', b j = b j' -> j = j'.
  move=> j j' e; apply/eqP; apply/negPn/negP=> hne.
  have hne' : (pi^-1 j)%g != (pi^-1 j')%g.
    by apply: contra hne=> /eqP /perm_inj ->.
  have := hdist _ _ hne'; rewrite !hd !ha !permKV e eqxx.
  by [].
have epi : pi = pi'.
  apply/permP=> i; apply: hinj; rewrite -ha ebb -ha'.
  by [].
subst pi'; congr pair.
apply/ffunP=> i.
have e : (-1) ^+ s i * b (pi i) = (-1) ^+ s' i * b (pi i).
  have := congr1 (fun c : X => c i) eb; have := congr1 (fun c : X => c i) eb'.
  by rewrite !ffunE ebb=> <- ->.
have hbp : 0 < b (pi i) by rewrite -ha.
set c := b (pi i); move: e hbp; case: (s i); case: (s' i)=> //= e hc;
  exfalso; move: e; rewrite ?expr1 ?expr0 ?mulN1r ?mul1r=> e;
  clear -e hc; lra.
Qed.

(** Source for [federer_4_2_6_cube_chambers_disjoint]: the images of B
    under distinct signed permutations meet in an L^n null set ("an L^n
    almost disjointed family"), Federer 4.2.6, p. 404. *)
Theorem federer_4_2_6_cube_chambers_disjoint p q : p != q ->
  Leb (xi p.1 p.2 @` B `&` xi q.1 q.2 @` B) = 0%E.
Proof.
move=> hpq; have hm := euclidean_lebesgue_is_measure R n.
apply: (measure_null_subset hm _ (cubical_generic_point_almost R n)).
move=> x [hp hq] hg; move/negP: hpq; apply; apply/eqP.
exact: generic_index hg hp hq.
Qed.

(** Source for [federer_4_2_6_symmetry_cover]: R^n = U{xi(B) : xi in
    Xi}, Federer 4.2.6, p. 404. *)
Theorem federer_4_2_6_symmetry_cover :
  [set: X] = \bigcup_(e in Xi) e @` B.
Proof.
apply/seteqP; split=> x // _.
pose z : X := [ffun i => cubical_even_round (x i)].
have hz : cubical_lattice n n z.
  apply/cubical_even_point_lattice=> i; rewrite ffunE.
  exact: cubical_even_round_even.
have hA : A (x - z).
  by move=> i; rewrite !ffunE cubical_even_round_close1.
move: hA; rewrite federer_4_2_6_cube_union=> [[[s pi] _ [b hb eb]]].
exists (cubical_translation z \o xi s pi).
  apply: federer_4_2_6_symmetry_comp.
    exact: federer_4_2_6_translation_symmetry.
  exact: federer_4_2_6_signed_permutation_symmetry.
by exists b=> //; rewrite /= eb /cubical_translation subrK.
Qed.

(** Supporting: the points b_j, j = 0, ..., n, with coordinates 1
    except the j-th, which is 3 (b_n = (1, ..., 1)). *)
Let base (j : 'I_n.+1) : X := [ffun i : 'I_n => if (i == j :> nat) then 3
  else 1].

Let skeleton0_int y : cubical_skeleton n 0 y -> forall i, y i \is a Num.int.
Proof.
rewrite federer_4_2_5_skeleton /= subn0=> h i.
apply: cubical_odd_int; apply: contraTT h=> hi.
rewrite -ltnNge.
apply: (@leq_ltn_trans #|predC1 i|).
  apply: subset_leq_card; apply/fintype.subsetP=> j; rewrite !inE.
  by apply: contraTneq=> ->.
by rewrite cardC1 card_ord; have := ltn_ord i; lia.
Qed.

Let base_skeleton j : cubical_skeleton n 0 (base j).
Proof.
rewrite federer_4_2_5_skeleton /= subn0.
rewrite -[X in (X <= _)%N]card_ord; apply: subset_leq_card.
apply/fintype.subsetP=> i _; rewrite inE ffunE.
apply/cubical_oddP; case: ifP=> _; [exists 1 | exists 0];
  rewrite ?mulr0z ?mulr1z; lra.
Qed.

Let symmetry_skeleton0 e y : Xi e -> cubical_skeleton n 0 y ->
  cubical_skeleton n 0 (e y).
Proof.
move=> [_ _ hu hs] hy.
have [hu1 hs1] := federer_4_2_6_skeleton_fixed (leq0n n) hy.
have hu' : 0 < u 0 (e y) by rewrite hu // hu1.
have -> : e y = sigma 0 (e y).
  by rewrite hs ?leq0n ?hu1 ?ltr01 // hs1.
exact: federer_4_2_6_retraction_skeleton (leq0n n) hu'.
Qed.

Let base_decomposition (y : X) :
  y = \sum_(j < n) (y j / 2) *: (base (widen_ord (leqnSn n) j) - base ord_max).
Proof.
apply/ffunP=> i; rewrite sum_ffunE (bigD1 i) //= big1 ?addr0; last first.
  move=> j hji; rewrite !ffunE /=.
  have -> : (i == j :> nat) = false by apply/negbTE; rewrite eq_sym.
  by rewrite (ltn_eqF (ltn_ord i)) subrr scaler0.
rewrite !ffunE /= eqxx (ltn_eqF (ltn_ord i)) /GRing.scale /=.
have -> : (3 - 1 : R) = 2 by lra.
by rewrite divfK // pnatr_eq0.
Qed.

(** Source for [federer_4_2_6_symmetry_countable]: Xi is countable,
    Federer 4.2.6, p. 404 (printed "since Xi is countable"). *)
Theorem federer_4_2_6_symmetry_countable : countable Xi.
Proof.
pose Phi (e : X -> X) : {ffun 'I_n.+1 -> {ffun 'I_n -> int}} :=
  [ffun j => [ffun i => Num.floor (e (base j) i)]].
apply/countable_injP; exists (fun e => pickle (Phi e)).
move=> e e'; rewrite !in_setE=> he he' /(pcan_inj pickleK) hPhi.
have hval j : e (base j) = e' (base j).
  have := congr1 (fun F : {ffun 'I_n.+1 -> {ffun 'I_n -> int}} => F j) hPhi.
  rewrite /= !ffunE=> hj; apply/ffunP=> i.
  have := congr1 (fun F : {ffun 'I_n -> int} => F i) hj.
  rewrite !ffunE=> hi.
  have hi1 := skeleton0_int (symmetry_skeleton0 he (base_skeleton j)) i.
  have hi2 := skeleton0_int (symmetry_skeleton0 he' (base_skeleton j)) i.
  by rewrite -(floorK hi1) -(floorK hi2) hi.
have ha := federer_4_2_6_symmetry_affine he.
have ha' := federer_4_2_6_symmetry_affine he'.
pose o := base ord_max.
pose g y := e (o + y) - e' (o + y).
have hga : is_affine_map g.
  move=> v w a b hab.
  have eo : o + (a *: v + b *: w) = a *: (o + v) + b *: (o + w).
    by rewrite !scalerDr addrACA -scalerDl hab scale1r.
  rewrite /g eo ha // ha' // !scalerBr.
  by rewrite opprD addrACA.
have hg0 : g 0 = 0 by rewrite /g addr0 hval subrr.
have hgl := affine_map_zero_linear hga hg0.
have hadd y y' : g (y + y') = g y + g y'.
  by have := hgl 1 y y'; rewrite !scale1r.
have hscl c y : g (c *: y) = c *: g y.
  by have := hgl c y 0; rewrite !addr0 hg0 addr0.
have hgb j : g (base (widen_ord (leqnSn n) j) - o) = 0.
  by rewrite /g [o + _]addrC subrK hval subrr.
apply: funext=> x.
have hx : g (x - o) = 0.
  rewrite (base_decomposition (x - o)).
  elim/big_ind: _=> [|y y' hy hy'|j _]; first exact: hg0.
  - by rewrite hadd hy hy' addr0.
  - by rewrite hscl hgb scaler0.
by apply/eqP; rewrite -subr_eq0; move: hx; rewrite /g [o + _]addrC subrK=> ->.
Qed.

End CubicalChambers.
