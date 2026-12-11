(** Federer (1969), 4.2.5, p. 402: the topological assertions on the
    standard dual cubical subdivisions.  Proved here:
    - the skeletons W'_k and W''_k are closed sets;
    - the families {W'(z) : z in Z^n} and {W''(z) : z in Z^n} are locally
      finite (they are partitions by CubicalSkeleton.v);
    - W'_m ~ W'_(m-1) = U{W'(z) : z in Z^n_m}, a disjoint union; each
      W'(z), z in Z^n_m, is convex, and on the open cube
      T_z = {x : |x_i - z_i| < 1 for all i} the set W'_m ~ W'_(m-1)
      coincides with W'(z) and with the affine m-plane
      {x : x_i = z_i whenever z_i is odd}; hence W'(z) is relatively
      open in W'_m ~ W'_(m-1);
    - the closure of W'(c) is the closed cube used in the geometric
      description of 4.2.6, p. 402.
    The submanifold and component assertions are in
    CubicalSkeletonStrata.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals topology zify lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  NormMetric NormDifferentialUP NormBoundedLinearTopology
  LocallyFiniteFamilyUP EuclideanSubmanifoldUP InnerConvex
  EuclideanCoordinateMetric
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonTopology.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Implicit Types (x y z : X) (k m : nat).

Let open_of_interior (A : set X) :
  (forall y, A y -> norm_domain_interior NX A y) -> @open XT A.
Proof.
move=> h; rewrite openE=> y hy.
exact: (norm_domain_interior_neighbourhood hNX _ y).1 (h y hy).
Qed.

Let coord_small h i (r : R) : NX h < r -> `|h i| < r.
Proof. exact: le_lt_trans (euclidean_coordinate_norm_bound i h). Qed.

Let coord_add x h i : (x + h) i = x i + h i.
Proof. by rewrite ffunE. Qed.

(** Supporting: a positive lower bound of finitely many positive
    numbers. *)
Let finite_min (w : 'I_n -> R) : (forall i, 0 < w i) ->
  exists2 r : R, 0 < r & forall i, r <= w i.
Proof.
move=> hw; exists (\big[Num.min/1]_(i < n) w i).
  elim/big_ind: _=> [|p q hp hq|i _]; [exact: ltr01 | | exact: hw].
  by rewrite lt_min hp hq.
by move=> i; exact: bigmin_le.
Qed.

(** Supporting: the sets {x : card{i : P(x_i)} <= c}, P the set of odd
    or of even integers, are open. *)
Let parity_count_open (P : R -> bool) (dP : R -> R) (c : nat) :
  (forall t, (dP t == 0) = P t) -> (forall s t, `|dP s - dP t| <= `|s - t|) ->
  (forall t, 0 <= dP t) ->
  @open XT [set x | (#|[pred i | P (x i)]| < c)%N].
Proof.
move=> h0 hL hpos; apply: open_of_interior=> x hx.
have hw i : 0 < (if P (x i) then 1 else dP (x i)).
  case: ifP=> hi; first exact: ltr01.
  by rewrite lt_neqAle hpos eq_sym h0 hi.
have [r hr hrw] := finite_min hw.
exists r; split=> // h hh /=.
apply: leq_ltn_trans hx; apply: subset_leq_card.
apply/fintype.subsetP=> i; rewrite !inE coord_add; apply: contraTT=> hi.
have hd := hrw i; rewrite (negbTE hi) in hd.
have hlt := coord_small i hh.
rewrite -h0; apply/negP=> /eqP e.
have := hL (x i + h i) (x i).
rewrite e sub0r normrN addrC addKr (ger0_norm (hpos _)).
lra.
Qed.

(** Source for [federer_4_2_5_skeleton_closed]: W'_k is a closed set,
    Federer 4.2.5, p. 402 ("the closed sets"). *)
Theorem federer_4_2_5_skeleton_closed k :
  @closed XT (cubical_skeleton n k).
Proof.
rewrite federer_4_2_5_skeleton -[X in closed X]setCK closedC.
have -> : ~` [set x : X | (n - k <= #|[pred i | cubical_odd (x i)]|)%N] =
    [set x | (#|[pred i | cubical_odd (x i)]| < n - k)%N].
  by apply/seteqP; split=> x /=; rewrite ltnNge=> /negP.
apply: (parity_count_open (dP := fun t => cubical_even_distance (t - 1))).
- by move=> t; rewrite cubical_even_distance0 -cubical_odd_shift.
- move=> s t; have -> : s - t = (s - 1) - (t - 1) by lra.
  exact: cubical_even_distance_lipschitz.
- by move=> t; exact: cubical_even_distance_ge0.
Qed.

(** Source for [federer_4_2_5_dual_skeleton_closed]: W''_k is a closed
    set, Federer 4.2.5, p. 402 ("the closed sets"). *)
Theorem federer_4_2_5_dual_skeleton_closed k :
  @closed XT (cubical_dual_skeleton n k).
Proof.
rewrite federer_4_2_5_dual_skeleton -[X in closed X]setCK closedC.
have -> : ~` [set x : X | (n - k <= #|[pred i | cubical_even (x i)]|)%N] =
    [set x | (#|[pred i | cubical_even (x i)]| < n - k)%N].
  by apply/seteqP; split=> x /=; rewrite ltnNge=> /negP.
apply: (parity_count_open (dP := fun t => cubical_even_distance t)).
- by move=> t; rewrite cubical_even_distance0.
- exact: cubical_even_distance_lipschitz.
- by move=> t; exact: cubical_even_distance_ge0.
Qed.

(** Supporting: an integer within distance 2 of t is one of four
    consecutive integers determined by t. *)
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

(** Source for [cubical_open_cube]: the open cube
    T_z = {x : |x_i - z_i| < 1 for all i} about z, used for the local
    description of W'_m ~ W'_(m-1) in Federer 4.2.5, p. 402. *)
Definition cubical_open_cube z : set X :=
  [set x | forall i, `|x i - z i| < 1].

(** Supporting: T_z is open and contains z. *)
Lemma cubical_open_cube_open z : @open XT (cubical_open_cube z).
Proof.
apply: open_of_interior=> y hy.
have hw i : 0 < 1 - `|y i - z i| by rewrite subr_gt0; exact: hy.
have [r hr hrw] := finite_min hw.
exists r; split=> // h hh i; rewrite coord_add addrAC.
have := ler_normD (y i - z i) (h i); have := coord_small i hh.
have := hrw i; lra.
Qed.

Lemma cubical_open_cube_centre z : cubical_open_cube z z.
Proof. by move=> i; rewrite subrr normr0 ltr01. Qed.

(** Supporting: a family of sets F z, z in Z^n, with F z contained in
    T_z is locally finite; the neighbourhood of x is T_x. *)
Let locally_finite_close (F : X -> set X) :
  (forall z y, F z y -> forall i, `|y i - z i| < 1) ->
  @is_locally_finite_family_on XT X [set: X] (cubical_integer_lattice n) F.
Proof.
move=> hF x _; exists (cubical_open_cube x); split.
  exact: cubical_open_cube_open.
split; first exact: cubical_open_cube_centre.
pose f (k : {ffun 'I_n -> 'I_4}) : X :=
  [ffun i => (Num.floor (x i) - 1)%:~R + (k i : nat)%:R].
apply: (@sub_finite_set _ _ (f @` [set: {ffun 'I_n -> 'I_4}])).
  move=> z [hz [y [hy hzy]]].
  have hw i : exists k : 'I_4,
      z i = (Num.floor (x i) - 1)%:~R + (k : nat)%:R.
    apply: int_window; first exact: hz.
    have h3 : `|z i - x i| <= `|y i - z i| + `|y i - x i|.
      by rewrite -[`|y i - z i|]distrC; exact: ler_distD.
    have := hy i; have := hF z y hzy i; lra.
  have [g hg] := choice hw.
  exists [ffun i => g i]=> //; apply/ffunP=> i; rewrite !ffunE.
  by rewrite -hg.
exact/finite_image/finite_finset.
Qed.

(** Source for [federer_4_2_5_cells_locally_finite]: the family
    {W'(z) : z in Z^n} is locally finite, Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_cells_locally_finite :
  @is_locally_finite_family_on XT X [set: X] (cubical_integer_lattice n)
    (@cubical_cell R n).
Proof.
apply: locally_finite_close=> z y hy i; have := hy i.
by case: ifP=> _ // ->; rewrite subrr normr0 ltr01.
Qed.

(** Source for [federer_4_2_5_dual_cells_locally_finite]: the family
    {W''(z) : z in Z^n} is locally finite, Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_dual_cells_locally_finite :
  @is_locally_finite_family_on XT X [set: X] (cubical_integer_lattice n)
    (@cubical_dual_cell R n).
Proof.
apply: locally_finite_close=> z y hy i; have := hy i.
by case: ifP=> _ // ->; rewrite subrr normr0 ltr01.
Qed.

(** Supporting: a point of W'(z) has the same odd coordinates as z. *)
Let cell_odd z x : cubical_cell z x ->
  [pred i | cubical_odd (x i)] =i [pred i | cubical_odd (z i)].
Proof.
move=> hx i; rewrite !inE; have := hx i.
case ez: (cubical_even (z i)); last by move=> ->.
move=> /= h; rewrite (negbTE (cubical_even_odd ez)).
apply/negbTE/negP=> ho.
have := cubical_even_odd_far ez ho; rewrite distrC; lra.
Qed.

(** Supporting: the points with exactly n - m odd coordinates form the
    union of the cubes W'(z), z in Z^n_m. *)
Lemma cubical_stratum_count m :
  [set x : X | #|[pred i | cubical_odd (x i)]| = (n - m)%N /\ (m <= n)%N]
    = \bigcup_(z in cubical_lattice n m) cubical_cell z.
Proof.
apply/seteqP; split=> x.
- move=> [hx hmn].
  have [z [[hz hzx] _]] := federer_4_2_5_cell_partition x.
  exists z=> //.
  have ho : #|[pred i | cubical_odd (z i)]| = (n - m)%N.
    by rewrite -hx; apply: eq_card=> i; exact: esym (cell_odd hzx i).
  split=> //.
  have hc := cardC [pred i | cubical_even (z i)]; rewrite card_ord in hc.
  have : #|[pred i | cubical_odd (z i)]| =
      #|[predC [pred i | cubical_even (z i)]]|.
    exact: eq_card (cubical_integer_odd_even hz).
  move=> e; rewrite -e ho in hc; apply/eqP.
  by rewrite -(eqn_add2r (n - m)) hc subnKC.
- move=> [z hz hzx]; have [hzi hmn] := cubical_lattice_integer hz.
  split=> //; have [_ <-] := hz.
  exact: eq_card (cell_odd hzx).
Qed.

(** Source for [federer_4_2_5_stratum]: W'_(m+1) ~ W'_m is the union
    of the cubes W'(z), z in Z^n_(m+1), Federer 4.2.5, p. 402; the
    union is disjoint by [federer_4_2_5_cell_partition]. *)
Theorem federer_4_2_5_stratum m :
  cubical_skeleton n m.+1 `\` cubical_skeleton n m =
    \bigcup_(z in cubical_lattice n m.+1) cubical_cell z :> set X.
Proof.
rewrite -cubical_stratum_count !federer_4_2_5_skeleton.
apply/seteqP; split=> x /=; set c := #|[pred i | cubical_odd (x i)]|.
- move=> [h1 h2]; have h3 : (c < n - m)%N by rewrite ltnNge; exact/negP.
  split; lia.
- move=> [h1 h2]; split; first lia.
  apply/negP; rewrite -ltnNge; lia.
Qed.

(** Source for [federer_4_2_5_stratum0]: the case m = 0, with
    W'_(-1) empty: W'_0 is the union of the W'(z), z in Z^n_0,
    Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_stratum0 :
  cubical_skeleton n 0 =
    \bigcup_(z in cubical_lattice n 0) cubical_cell z :> set X.
Proof.
rewrite -cubical_stratum_count federer_4_2_5_skeleton.
apply/seteqP; split=> x /=; set c := #|[pred i | cubical_odd (x i)]|.
- move=> h; have hc : (c <= n)%N.
    by rewrite -[X in (_ <= X)%N]card_ord; exact: max_card.
  split; lia.
- by move=> [h _]; lia.
Qed.

(** Source for [federer_4_2_5_stratum_local]: for z in Z^n_m the
    stratum U{W'(w) : w in Z^n_m} meets the open cube T_z exactly in
    W'(z), Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_stratum_local m z : cubical_lattice n m z ->
  cubical_open_cube z `&` \bigcup_(w in cubical_lattice n m) cubical_cell w
    = cubical_cell z.
Proof.
move=> hz; have [hzi _] := cubical_lattice_integer hz.
apply/seteqP; split=> x.
- move=> [hxz [w hw hxw]]; have [hwi _] := cubical_lattice_integer hw.
  have hsub : [pred i | cubical_odd (w i)] \subset
      [pred i | cubical_odd (z i)].
    apply/fintype.subsetP=> i; rewrite !inE=> hwo.
    have := hxw i; rewrite (negbTE (cubical_odd_even hwo))=> e.
    have := cubical_int_parity (hzi i); case/orP=> // hze.
    have := cubical_even_odd_far hze hwo; have := hxz i.
    rewrite e distrC; lra.
  have hcard : #|[pred i | cubical_odd (w i)]| =
      #|[pred i | cubical_odd (z i)]|.
    by have [_ ->] := hw; have [_ ->] := hz.
  have heq := subset_cardP hcard hsub.
  move=> i; have := hxz i; case: ifP=> hze // hxi.
  have hzo : cubical_odd (z i).
    by have := cubical_int_parity (hzi i); rewrite hze.
  have hwo : cubical_odd (w i).
    by have := heq i; rewrite !inE hzo=> ->.
  have := hxw i; rewrite (negbTE (cubical_odd_even hwo))=> e.
  rewrite e; rewrite e in hxi.
  by apply: cubical_odd_near_eq=> //; lra.
- move=> hx; split; last by exists z.
  move=> i; have := hx i; case: ifP=> _ // ->.
  by rewrite subrr normr0 ltr01.
Qed.

(** Source for [federer_4_2_5_cell_plane]: for z in Z^n, W'(z) is the
    intersection of T_z with the affine plane {x : x_i = z_i whenever
    z_i is odd}, Federer 4.2.5, p. 401. *)
Theorem federer_4_2_5_cell_plane z : cubical_integer_lattice n z ->
  cubical_cell z = cubical_open_cube z `&`
    [set x | forall i, cubical_odd (z i) -> x i = z i].
Proof.
move=> hz; apply/seteqP; split=> x.
- move=> hx; split=> i.
    by have := hx i; case: ifP=> _ // ->; rewrite subrr normr0 ltr01.
  by move=> ho; have := hx i; rewrite (negbTE (cubical_odd_even ho)).
- move=> [hxz hxo] i; case: ifP=> hze; first exact: hxz.
  apply: hxo; have := cubical_int_parity (hz i); by rewrite hze.
Qed.

(** Supporting: |(1 - t) u + t v| < 1 whenever |u| < 1, |v| < 1 and
    0 <= t <= 1. *)
Let convex_lt1 (t u v : R) : 0 <= t -> t <= 1 -> `|u| < 1 -> `|v| < 1 ->
  `|(1 - t) * u + t * v| < 1.
Proof.
move=> t0 t1 hu hv; apply: le_lt_trans (ler_normD _ _) _.
have t1' : 0 <= 1 - t by lra.
rewrite !normrM (ger0_norm t0) (ger0_norm t1').
have [hab|hab] := leP `|u| `|v|.
- have : (1 - t) * `|u| <= (1 - t) * `|v| by exact: ler_wpM2l.
  nra.
- have : t * `|v| <= t * `|u| by apply: ler_wpM2l=> //; exact: ltW.
  nra.
Qed.

Let comb_coord x y (s t : R) i : (s *: x + t *: y) i = s * x i + t * y i.
Proof. by rewrite !ffunE. Qed.

(** Source for [federer_4_2_5_cell_convex]: each cube W'(z) is a convex
    set, Federer 4.2.5, p. 401 (W'(z) is a product of open intervals
    and points). *)
Theorem federer_4_2_5_cell_convex z : is_inner_convex (cubical_cell z).
Proof.
move=> x y hx hy t t0 t1 i; rewrite comb_coord.
have := hx i; have := hy i; case: ifP=> _.
- move=> hyi hxi.
  rewrite (_ : _ - z i = (1 - t) * (x i - z i) + t * (y i - z i)).
    exact: convex_lt1.
  by ring.
- by move=> -> ->; ring.
Qed.

(** Source for [federer_4_2_5_cell_relatively_open]: for z in Z^n_m,
    W'(z) is relatively open in W'_m ~ W'_(m-1), Federer 4.2.5,
    p. 402; the stratum is written as U{W'(w) : w in Z^n_m} by
    [federer_4_2_5_stratum] and [federer_4_2_5_stratum0]. *)
Theorem federer_4_2_5_cell_relatively_open m z : cubical_lattice n m z ->
  @relatively_open_set XT
    (\bigcup_(w in cubical_lattice n m) cubical_cell w) (cubical_cell z).
Proof.
move=> hz; exists (cubical_open_cube z); split.
  exact: cubical_open_cube_open.
by rewrite setIC federer_4_2_5_stratum_local.
Qed.

(** Supporting: the closed cube Clos W'(c) is a closed set. *)
Lemma cubical_closed_cell_closed c : @closed XT (cubical_closed_cell c).
Proof.
rewrite -[X in closed X]setCK closedC; apply: open_of_interior=> y hy.
have [i hi] := (existsNP _).2 hy.
have key (h : X) : `|y i - c i| <= `|y i + h i - c i| + `|h i|.
  have := ler_normD (y i + h i - c i) (- h i); rewrite normrN.
  by rewrite (_ : y i + h i - c i + - h i = y i - c i) //; ring.
move: hi; case: ifP=> he hi.
- have hlt : 1 < `|y i - c i| by rewrite ltNge; exact/negP.
  exists (`|y i - c i| - 1); split; first lra.
  move=> h hh hall; have := hall i; rewrite he coord_add=> hle.
  have := key h; have := coord_small i hh; lra.
- have hne : 0 < `|y i - c i| by rewrite normr_gt0 subr_eq0; exact/eqP.
  exists `|y i - c i|; split=> // h hh hall.
  have := hall i; rewrite he coord_add=> e.
  have : `|y i - c i| = `|h i|.
    by rewrite (_ : y i - c i = - h i) ?normrN //; lra.
  have := coord_small i hh; lra.
Qed.

(** Source for [federer_4_2_6_cell_closure]: Clos W'(c) is the closed
    cube {x : |x_i - c_i| <= 1 for even c_i, x_i = c_i for odd c_i},
    Federer 4.2.6, p. 402. *)
Theorem federer_4_2_6_cell_closure c :
  @closure XT (cubical_cell c) = cubical_closed_cell c.
Proof.
apply/seteqP; split.
- have hsub : cubical_cell c `<=` cubical_closed_cell c.
    by move=> x hx i; have := hx i; case: ifP=> _ // /ltW.
  move=> x /(@closureS XT _ _ hsub).
  by rewrite -((closure_id _).1 (@cubical_closed_cell_closed c)).
- move=> x hx B /(norm_domain_interior_neighbourhood hNX B x).2 [r [hr hB]].
  set N := NX (c - x).
  have hN : 0 <= N by exact: inner_norm_nonnegative.
  pose s := r / (r + N).
  have hs0 : 0 < s by rewrite divr_gt0 //; lra.
  have hs1 : s <= 1 by rewrite ler_pdivrMr; lra.
  have hsN : s * N < r.
    by rewrite /s mulrAC ltr_pdivrMr; nra.
  have e i : (x + s *: (c - x)) i = x i + s * (c i - x i).
    by rewrite !ffunE.
  exists (x + s *: (c - x)); split; last first.
    by apply: hB; rewrite inner_normZ gtr0_norm.
  move=> i; rewrite e; have := hx i; case: ifP=> _.
  + move=> hxi.
    rewrite (_ : x i + s * (c i - x i) - c i = (1 - s) * (x i - c i)).
      rewrite normrM ger0_norm; last lra.
      nra.
    by ring.
  + by move=> ->; rewrite subrr mulr0 addr0.
Qed.

End CubicalSkeletonTopology.
