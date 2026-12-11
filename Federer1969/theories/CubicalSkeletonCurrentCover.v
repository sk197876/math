(** Federer (1969), 4.2.5, p. 402: the closed cubes Clos W'(z),
    z in Z^n_m, and the skeletons.  Proved here: Clos W'(z) lies in
    W'_m and Clos W'(z) ~ W'(z) lies in W'_(m-1); every point of W'_m
    lies in some Clos W'(z) with z in Z^n_m, and every point of W'_(m-1)
    in some Clos W'(z) ~ W'(z); the family of the closed cubes is
    locally finite, so that only finitely many of them meet a compact
    set; these are listed by an injective finite sequence.  These are
    the set-theoretic hypotheses of 4.2.3 for the currents in the
    skeletons. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality finmap reals topology zify lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  NormMetric LocallyFiniteFamilyUP LocallyFiniteFamilyCompact
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionSignedPermutation
  CubicalRetractionGeometry CubicalSkeletonTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonCurrentCover.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Implicit Types (x y z : X) (k m : nat).

(** Source for [cubical_closed_cell_skeleton]: Clos W'(z) lies in
    W'_m for z in Z^n_m, Federer 4.2.5, p. 402. *)
Lemma cubical_closed_cell_skeleton m z : cubical_lattice n m z ->
  cubical_closed_cell z `<=` cubical_skeleton n m.
Proof.
move=> hz x hx; rewrite federer_4_2_5_skeleton /=.
have [_ <-] := hz.
apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE=> ho.
by have := hx i; rewrite (negbTE (cubical_odd_even ho))=> ->.
Qed.

(** Source for [cubical_closed_cell_frontier_skeleton]:
    Clos W'(z) ~ W'(z) lies in W'_k for z in Z^n_(k+1), Federer 4.2.5,
    p. 402. *)
Lemma cubical_closed_cell_frontier_skeleton k z :
  cubical_lattice n k.+1 z ->
  cubical_closed_cell z `\` cubical_cell z `<=` cubical_skeleton n k.
Proof.
move=> hz x [hx hnx]; rewrite federer_4_2_5_skeleton /=.
have [i hi] : exists i, ~ (if cubical_even (z i)
    then is_true (`|x i - z i| < 1) else x i = z i).
  exact/existsNP.
move: hi; have := hx i; case: ifP=> hze; last by move=> -> [].
move=> hle hnlt.
have hxo : cubical_odd (x i).
  rewrite -cubical_even_distance1 (cubical_even_distance_eq hze hle).
  by rewrite eq_le hle /= leNgt; exact/negP.
have [_ hmn] := cubical_lattice_integer hz.
have [_ hzo] := hz.
have hsub : [predU1 i & [pred j | cubical_odd (z j)]] \subset
    [pred j | cubical_odd (x j)].
  apply/fintype.subsetP=> j; rewrite !inE=> /orP [/eqP -> //|ho].
  by have := hx j; rewrite (negbTE (cubical_odd_even ho))=> ->.
have := subset_leq_card hsub.
rewrite cardU1 !inE (negbTE (cubical_even_odd hze)) /= hzo=> h.
by apply: (leq_trans _ h); lia.
Qed.

(** Source for [cubical_skeleton_closed_cells]: every point of W'_m
    lies in Clos W'(z) for some z in Z^n_m, Federer 4.2.5, p. 402 (the
    cubes of lower dimension are faces of the m dimensional ones). *)
Lemma cubical_skeleton_closed_cells m x : (m <= n)%N ->
  cubical_skeleton n m x ->
  exists2 z, cubical_lattice n m z & cubical_closed_cell z x.
Proof.
rewrite federer_4_2_5_skeleton /= => hmn hx.
set P := [pred i : 'I_n | cubical_odd (x i)] in hx.
set s := take (n - m) (enum P).
have hs : uniq s by rewrite take_uniq ?enum_uniq.
have hsize : size s = (n - m)%N.
  rewrite size_take -cardE; case: ifP=> // /negbT.
  by rewrite -leqNgt=> h; apply/eqP; rewrite eqn_leq h hx.
have hmem i : i \in s -> cubical_odd (x i).
  by move=> /mem_take; rewrite mem_enum.
pose z : X := [ffun i => if i \in s then x i else cubical_even_round (x i)].
have hzodd i : cubical_odd (z i) = (i \in s).
  rewrite ffunE; case: ifP=> hi; first exact: hmem.
  exact/negbTE/cubical_even_odd/cubical_even_round_even.
have hzeven i : cubical_even (z i) = (i \notin s).
  rewrite ffunE; case: ifP=> hi /=.
    exact/negbTE/cubical_odd_even/hmem.
  exact: cubical_even_round_even.
have e2 : #|[pred i | i \in s]| = (n - m)%N.
  by rewrite -hsize -(card_uniqP hs); apply: eq_card.
exists z; last first.
  move=> i; rewrite hzeven ffunE; case hi: (i \in s)=> //=.
  exact: cubical_even_round_close1.
split; last by rewrite -e2; apply: eq_card=> i; rewrite !inE hzodd.
have hc := cardC [pred i | i \in s]; rewrite card_ord e2 in hc.
have e1 : #|[pred i | cubical_even (z i)]| =
    #|[predC [pred i | i \in s]]|.
  by apply: eq_card=> i; rewrite !inE hzeven.
rewrite e1; apply/eqP.
by rewrite -(eqn_add2l (n - m)) hc subnK.
Qed.

(** Source for [cubical_skeleton_frontier_cells]: every point of
    W'_k lies in Clos W'(z) ~ W'(z) for some z in Z^n_(k+1),
    Federer 4.2.5, p. 402. *)
Lemma cubical_skeleton_frontier_cells k x : (k.+1 <= n)%N ->
  cubical_skeleton n k x ->
  exists2 z, cubical_lattice n k.+1 z &
    (cubical_closed_cell z `\` cubical_cell z) x.
Proof.
move=> hkn hx.
have [z hz hzx] := cubical_skeleton_closed_cells hkn
  (cubical_skeleton_mono (leqnSn k) hx).
exists z=> //; split=> // hc.
have : (cubical_skeleton n k.+1 `\` cubical_skeleton n k) x.
  by rewrite federer_4_2_5_stratum; exists z.
by case.
Qed.

(** Source for [int_window]: supporting lemma; an integer within distance 2 of t
    is one of four consecutive integers determined by t; used for the local
    finiteness of the cubes W'(z), Federer 4.2.5, p. 402. *)
Let int_window (t w : R) : w \is a Num.int -> `|w - t| < 2 ->
  exists k : 'I_4, w = (Num.floor t - 1)%:~R + (k : nat)%:R.
Proof.
case/intrP=> c -> hw.
have /andP [f1 f2] := Num.Theory.floor_itv t.
set f := Num.floor t in f1 f2 *.
move: hw; rewrite ltr_norml=> /andP [h1 h2].
rewrite intrD mulr1z in f2.
have hlo : (- 2 < c - f)%R.
  by rewrite -(ltr_int R) intrB intrN mulrz_nat; lra.
have hhi : (c - f < 3)%R.
  by rewrite -(ltr_int R) intrB mulrz_nat; lra.
have hd0 : (0 <= c - (f - 1))%R by lia.
have hd3 : (absz (c - (f - 1))%R < 4)%N by lia.
exists (Ordinal hd3) => /=.
by rewrite natr_absz ger0_norm // !intrB mulr1z; lra.
Qed.

(** Source for [cubical_closed_cells_locally_finite]: the family
    {Clos W'(z) : z in Z^n_m} is locally finite, Federer 4.2.5,
    p. 402. *)
Lemma cubical_closed_cells_locally_finite m :
  @is_locally_finite_family_on XT X [set: X] (cubical_lattice n m)
    (@cubical_closed_cell R n).
Proof.
move=> x _; exists (cubical_open_cube x); split.
  exact: cubical_open_cube_open.
split; first exact: cubical_open_cube_centre.
pose f (k : {ffun 'I_n -> 'I_4}) : X :=
  [ffun i => (Num.floor (x i) - 1)%:~R + (k i : nat)%:R].
apply: (@sub_finite_set _ _ (f @` [set: {ffun 'I_n -> 'I_4}])).
  move=> z [hz [y [hy hzy]]]; have [hzi _] := cubical_lattice_integer hz.
  have hw i : exists k : 'I_4,
      z i = (Num.floor (x i) - 1)%:~R + (k : nat)%:R.
    apply: int_window; first exact: hzi.
    have h1 : `|z i - y i| <= 1.
      rewrite distrC; have := hzy i.
      by case: ifP=> _ // ->; rewrite subrr normr0 ler01.
    have h3 : `|z i - x i| <= `|z i - y i| + `|y i - x i| :=
      ler_distD _ _ _.
    have := hy i; lra.
  have [g hg] := choice hw.
  exists (finfun g)=> //; apply/ffunP=> i; rewrite !ffunE.
  by rewrite -hg.
exact/finite_image/finite_finset.
Qed.

(** Source for [cubical_closed_cells_enumeration]: the cubes
    Clos W'(z), z in Z^n_m, meeting a compact set K are finitely many;
    they are listed by an injective sequence z_1, ..., z_q of members of
    Z^n_m, Federer 4.2.5, p. 402. *)
Lemma cubical_closed_cells_enumeration m (K : set X) : @compact XT K ->
  exists q (e : 'I_q -> X), injective e /\
    (forall j, cubical_lattice n m (e j)) /\
    forall z, cubical_lattice n m z ->
      (exists x, K x /\ cubical_closed_cell z x) -> exists j, e j = z.
Proof.
move=> hK.
have := locally_finite_family_compact
  (cubical_closed_cells_locally_finite m) hK (fun _ _ => I).
case/finite_fsetP=> B hB.
have hBl z : z \in B -> cubical_lattice n m z.
  by move=> hz; have : [set` B] z by []; rewrite -hB=> -[].
exists (size B), (fun j : 'I_(size B) => nth 0 B j); split.
  move=> j j' /eqP; rewrite nth_uniq ?fset_uniq //.
  by move/eqP/val_inj.
split; first by move=> j; apply: hBl; exact: mem_nth.
move=> z hz hzK.
have hzB : z \in B by have : [set` B] z by rewrite -hB.
have hj : (index z B < size B)%N by rewrite index_mem.
by exists (Ordinal hj); rewrite /= nth_index.
Qed.

End CubicalSkeletonCurrentCover.
