(** Federer (1969), 4.2.5, p. 402: the affine charts of the cubes
    W'(z), z in Z^n_m, used to apply 4.2.3 to the currents in the
    skeletons.  For z in Z^n_m let lambda(1) < ... < lambda(m) be the
    indices i with z_i even.  The chart L_z : R^m -> R^n is
    L_z(u) = z + sum_j u_j e_(lambda(j)), and W is the open box
    (-1, 1)^m.  Proved here: L_z is affine and univalent,
    L_z(W) = W'(z), L_z(Clos W) = Clos W'(z) and
    L_z(Clos W ~ W) = Clos W'(z) ~ W'(z). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness InnerMetric
  RealNormUP NormMetric AffineMaps EuclideanOpenCoordinateBoxUP
  EuclideanLebesgueBoxes ClosedCoordinateBoxConvex
  ClosedCoordinateBoxGeometry
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonCurrentChart.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation YT := (real_norm_metric_space hNY).
Implicit Types (x z : X) (u v : Y).

(** Source for [cubical_even_indices]: the increasing list
    lambda(1) < ... < lambda(m) of the indices i with z_i even,
    Federer 4.2.5, p. 402 ("im lambda = {i : z_i is even}"). *)
Definition cubical_even_indices z : seq nat :=
  [seq val i | i <- enum [pred i : 'I_n | cubical_even (z i)]].

(** Source for [cubical_cube_chart]: the affine map
    L_z(u) = z + sum_j u_j e_(lambda(j)) of R^m into R^n; it maps the
    open box (-1, 1)^m onto W'(z), Federer 4.2.5, p. 402. *)
Definition cubical_cube_chart z (u : Y) : X :=
  [ffun i => z i +
    \sum_(j < m) u j * (nth 0%N (cubical_even_indices z) j == i)%:R].

(** Source for [cubical_unit_corner]: definition; the corners (c, ..., c) of the
    box W = (-1, 1)^m of Federer 4.2.3, p. 399, used for the cubes of 4.2.5, p.
    402. *)
Definition cubical_unit_corner (c : R) : Y := [ffun _ => c].

(** Source for [cubical_unit_box]: the open box W = (-1, 1)^m of
    Federer 4.2.3, p. 399, used for the cubes of 4.2.5, p. 402. *)
Definition cubical_unit_box : set Y := [set u | forall j, -1 < u j < 1].

(** Source for [cubical_closed_unit_box]: definition; Clos W = [-1, 1]^m for the
    box W = (-1, 1)^m of Federer 4.2.3, p. 399. *)
Definition cubical_closed_unit_box : set Y :=
  [set u | forall j, -1 <= u j <= 1].

(** Source for [cubical_unit_box_coordinate]: W is the open coordinate
    box with corners (-1, ..., -1) and (1, ..., 1), Federer 4.2.3,
    p. 399. *)
Lemma cubical_unit_box_coordinate :
  is_euclidean_open_coordinate_box (cubical_unit_corner (-1))
    (cubical_unit_corner 1) cubical_unit_box.
Proof.
split=> [i|u]; first by rewrite !ffunE; lra.
by split=> h j; have := h j; rewrite !ffunE.
Qed.

(** Source for [cubical_unit_box_closure]: supporting lemma; Clos W = [-1, 1]^m
    for the box W = (-1, 1)^m of Federer 4.2.3, p. 399. *)
Lemma cubical_unit_box_closure :
  @closure YT cubical_unit_box = cubical_closed_unit_box.
Proof.
rewrite (proper_coordinate_box_closure cubical_unit_box_coordinate).
apply/seteqP; split=> u h j; have := h j; by rewrite /= !ffunE.
Qed.

(** Source for [cubical_cube_chart_affine]: supporting lemma; L_z is affine, as
    the maps L_j of the third proposition of Federer 4.2.3, p. 400, must be;
    used for 4.2.5, p. 402. *)
Lemma cubical_cube_chart_affine z : is_affine_map (cubical_cube_chart z).
Proof.
move=> v w a b hab; apply/ffunP=> i.
rewrite /cubical_cube_chart !ffunE.
under eq_bigr=> j _ do rewrite !ffunE.
rewrite /GRing.scale /=.
pose d := fun j : 'I_m => ((nth 0%N (cubical_even_indices z) j == i)%:R : R).
rewrite (eq_bigr (fun j => a * (v j * d j) + b * (w j * d j))); last first.
  by move=> j _; rewrite /d; ring.
rewrite big_split /= -!mulr_sumr /d.
have -> : b = 1 - a by rewrite -hab addrAC subrr add0r.
by ring.
Qed.

(** Source for [cubical_even_indices_uniq]: supporting lemma; the list lambda(1)
    < ... < lambda(m) of the indices i with z_i even has no repetition, Federer
    4.2.5, p. 402. *)
Lemma cubical_even_indices_uniq z : uniq (cubical_even_indices z).
Proof. by rewrite map_inj_uniq ?enum_uniq //; exact: val_inj. Qed.

(** Source for [cubical_even_indicesP]: supporting lemma; i belongs to the list
    of the indices of z with even coordinate exactly when z_i is even, Federer
    4.2.5, p. 402. *)
Lemma cubical_even_indicesP z (i : 'I_n) :
  (val i \in cubical_even_indices z) = cubical_even (z i).
Proof. by rewrite mem_map ?mem_enum //; exact: val_inj. Qed.

(** Source for [cubical_even_indices_size]: supporting lemma; for z in Z^n_m the
    list of the indices i with z_i even has m members, by the definition of
    Z^n_m in Federer 4.2.5, p. 401. *)
Lemma cubical_even_indices_size z :
  cubical_lattice n m z -> size (cubical_even_indices z) = m.
Proof. by move=> [he _]; rewrite size_map -cardE. Qed.

Section Lattice.
Variable z : X.
Hypothesis hz : cubical_lattice n m z.
Local Notation E := (cubical_even_indices z).

(** Source for [cubical_even_indices_nth]: supporting lemma; for z in Z^n_m the
    j-th member of the list of even indices is an index i with z_i even, Federer
    4.2.5, p. 402. *)
Lemma cubical_even_indices_nth (j : 'I_m) :
  exists2 i : 'I_n, nth 0%N E j = i & cubical_even (z i).
Proof.
have hj : (j < size E)%N by rewrite cubical_even_indices_size.
have := mem_nth 0%N hj; rewrite {1}/cubical_even_indices.
case/mapP=> i hi ->; exists i=> //.
by move: hi; rewrite mem_enum.
Qed.

(** Source for [cubical_even_index_exists]: supporting lemma; for z in Z^n_m
    every index i with z_i even is lambda(j) for some j, Federer 4.2.5, p. 402.
    *)
Lemma cubical_even_index_exists (i : 'I_n) :
  cubical_even (z i) -> exists j : 'I_m, nth 0%N E j = i.
Proof.
move=> he; have hi : val i \in E by rewrite cubical_even_indicesP.
have hj : (index (val i) E < m)%N.
  by rewrite -(cubical_even_indices_size hz) index_mem.
by exists (Ordinal hj); rewrite /= nth_index.
Qed.

(** Source for [cubical_cube_chart_nth]: supporting lemma; L_z(u)_(lambda(j)) =
    z_(lambda(j)) + u_j, Federer 4.2.5, p. 402. *)
Lemma cubical_cube_chart_nth u (j : 'I_m) (i : 'I_n) :
  nth 0%N E j = i -> cubical_cube_chart z u i = z i + u j.
Proof.
move=> e; rewrite ffunE (bigD1 j) //= e eqxx mulr1 big1 ?addr0 //.
move=> j' hj'; have -> : (nth 0%N E j' == i) = false; last by rewrite mulr0.
apply/negbTE; rewrite -e; apply: contra hj'=> /eqP h.
apply/eqP/val_inj/eqP.
have hs : size E = m := cubical_even_indices_size hz.
by rewrite -(nth_uniq 0%N _ _ (cubical_even_indices_uniq z)) ?hs ?ltn_ord
  // h.
Qed.

(** Source for [cubical_cube_chart_odd]: supporting lemma; L_z(u)_i = z_i
    whenever z_i is not even, Federer 4.2.5, p. 402. *)
Lemma cubical_cube_chart_odd u (i : 'I_n) :
  ~~ cubical_even (z i) -> cubical_cube_chart z u i = z i.
Proof.
move=> ho; rewrite ffunE big1 ?addr0 // => j _.
have -> : (nth 0%N E j == i) = false; last by rewrite mulr0.
apply/negbTE/negP=> /eqP e; move: ho.
have [i' e' he'] := cubical_even_indices_nth j.
by rewrite e in e'; rewrite (val_inj e') he'.
Qed.

(** Source for [cubical_cube_chart_injective]: supporting lemma; L_z is
    univalent, as the maps L_j of the third proposition of Federer 4.2.3, p.
    400, must be; used for 4.2.5, p. 402. *)
Lemma cubical_cube_chart_injective : injective (cubical_cube_chart z).
Proof.
move=> u v e; apply/ffunP=> j.
have [i hi _] := cubical_even_indices_nth j.
have := congr1 (fun F : X => F i) e.
by rewrite /= !(cubical_cube_chart_nth _ hi) => /addrI.
Qed.

(** Source for [cubical_cube_chart_surjective]: supporting lemma; every x with
    x_i = z_i whenever z_i is not even equals L_z(u), where u_j = x_(lambda(j))
    - z_(lambda(j)), Federer 4.2.5, p. 402. *)
Lemma cubical_cube_chart_surjective x :
  (forall i, ~~ cubical_even (z i) -> x i = z i) ->
  exists u, cubical_cube_chart z u = x /\
    forall (j : 'I_m) (i : 'I_n), nth 0%N E j = i -> u j = x i - z i.
Proof.
move=> hx.
pose u : Y := [ffun j : 'I_m =>
  \sum_(i < n) (nth 0%N E j == i)%:R * (x i - z i)].
have hu (j : 'I_m) (i : 'I_n) : nth 0%N E j = i -> u j = x i - z i.
  move=> e; rewrite ffunE (bigD1 i) //= e eqxx mul1r big1 ?addr0 //.
  move=> i' hi'; have -> : (val i == i') = false; last by rewrite mul0r.
  by apply/negbTE; rewrite eq_sym; apply: contra hi'=> /eqP/val_inj ->.
exists u; split=> //; apply/ffunP=> i.
case he: (cubical_even (z i)).
  have [j hj] := cubical_even_index_exists he.
  by rewrite (cubical_cube_chart_nth _ hj) (hu j i hj) addrC subrK.
by rewrite cubical_cube_chart_odd ?he // hx ?he.
Qed.

(** Source for [cubical_cube_chart_image]: L_z(W) = W'(z),
    Federer 4.2.5, p. 402. *)
Lemma cubical_cube_chart_image :
  cubical_cube_chart z @` cubical_unit_box = cubical_cell z.
Proof.
apply/seteqP; split=> [x [u hu <-] i|x hx].
- case: ifP=> he.
    have [j hj] := cubical_even_index_exists he.
    rewrite (cubical_cube_chart_nth _ hj) addrC addKr ltr_norml.
    exact: hu.
  by rewrite cubical_cube_chart_odd ?he.
- have hodd i : ~~ cubical_even (z i) -> x i = z i.
    by move=> ho; have := hx i; rewrite (negbTE ho).
  have [u [hux hu]] := cubical_cube_chart_surjective hodd.
  exists u=> // j; have [i hi he] := cubical_even_indices_nth j.
  by rewrite (hu j i hi); have := hx i; rewrite he /= ltr_norml.
Qed.

(** Source for [cubical_cube_chart_closed_image]:
    L_z(Clos W) = Clos W'(z), Federer 4.2.5, p. 402. *)
Lemma cubical_cube_chart_closed_image :
  cubical_cube_chart z @` cubical_closed_unit_box = cubical_closed_cell z.
Proof.
apply/seteqP; split=> [x [u hu <-] i|x hx].
- case: ifP=> he.
    have [j hj] := cubical_even_index_exists he.
    rewrite (cubical_cube_chart_nth _ hj) addrC addKr ler_norml.
    exact: hu.
  by rewrite cubical_cube_chart_odd ?he.
- have hodd i : ~~ cubical_even (z i) -> x i = z i.
    by move=> ho; have := hx i; rewrite (negbTE ho).
  have [u [hux hu]] := cubical_cube_chart_surjective hodd.
  exists u=> // j; have [i hi he] := cubical_even_indices_nth j.
  by rewrite (hu j i hi); have := hx i; rewrite he /= ler_norml.
Qed.

(** Source for [cubical_cube_chart_frontier]:
    L_z(Clos W ~ W) = Clos W'(z) ~ W'(z), Federer 4.2.5, p. 402. *)
Lemma cubical_cube_chart_frontier :
  cubical_cube_chart z @` (cubical_closed_unit_box `\` cubical_unit_box) =
    cubical_closed_cell z `\` cubical_cell z.
Proof.
rewrite -cubical_cube_chart_image -cubical_cube_chart_closed_image.
apply/seteqP; split=> x.
- move=> [u [hu hnu] <-]; split; first by exists u.
  by move=> [v hv /cubical_cube_chart_injective e]; apply: hnu; rewrite -e.
- by move=> [[u hu <-] hn]; exists u=> //; split=> // hW; apply: hn; exists u.
Qed.

End Lattice.

End CubicalSkeletonCurrentChart.
