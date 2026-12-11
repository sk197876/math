(** Federer (1969), 4.2.5, pp. 401–402: the sets Z^n_j, the cubes
    W'(z) and W''(z), the standard dual cubical subdivisions of R^n and
    their skeletons W'_k, W''_k.  Proved here: Z^n is the union of the
    Z^n_j; both families of cubes are partitions of R^n; each skeleton
    has the second, coordinatewise description printed on p. 402.  The
    topological assertions (closedness, local finiteness, the strata
    W'_m ~ W'_(m-1)) are in CubicalSkeletonTopology.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import GrassmannAbbreviations CubicalSkeletonParity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeleton.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Implicit Types (x y z w : X) (j k : nat).

(** Source for [cubical_lattice]: Z^n_j, the set of n termed
    sequences z with card{i : z_i even} = j and card{i : z_i odd} =
    n - j, Federer 4.2.5, p. 401. *)
Definition cubical_lattice j : set X :=
  [set z | #|[pred i | cubical_even (z i)]| = j /\
    #|[pred i | cubical_odd (z i)]| = (n - j)%N].

(** Source for [cubical_integer_lattice]: Z^n, the integer
    sequences, Federer 4.2.5, p. 402 ("Clearly Z^n = ..."). *)
Definition cubical_integer_lattice : set X :=
  [set z | forall i, z i \is a Num.int].

(** Source for [cubical_cell]: the j dimensional cube W'(z),
    Federer 4.2.5, p. 401. *)
Definition cubical_cell z : set X :=
  [set x | forall i, if cubical_even (z i) then is_true (`|x i - z i| < 1)
    else x i = z i].

(** Source for [cubical_dual_cell]: the n - j dimensional cube W''(z),
    Federer 4.2.5, p. 402. *)
Definition cubical_dual_cell z : set X :=
  [set x | forall i, if cubical_even (z i) then x i = z i
    else is_true (`|x i - z i| < 1)].

(** Source for [cubical_skeleton]: the k dimensional skeleton
    W'_k = U{W'(z) : z in Z^n_j with j <= k}, Federer 4.2.5, p. 402. *)
Definition cubical_skeleton k : set X :=
  \bigcup_(z in [set z | exists2 j, (j <= k)%N & cubical_lattice j z])
    cubical_cell z.

(** Source for [cubical_dual_skeleton]: the k dimensional skeleton
    W''_k = U{W''(z) : z in Z^n_j with n - j <= k},
    Federer 4.2.5, p. 402. *)
Definition cubical_dual_skeleton k : set X :=
  \bigcup_(z in [set z | exists2 j, (n - j <= k)%N & cubical_lattice j z])
    cubical_dual_cell z.

(** Supporting: for integer sequences the odd indices are the
    complement of the even ones. *)
Lemma cubical_integer_odd_even z :
  cubical_integer_lattice z ->
  [pred i | cubical_odd (z i)] =i [predC [pred i | cubical_even (z i)]].
Proof.
move=> hz i; rewrite !inE.
have := cubical_int_parity (hz i).
case he: (cubical_even (z i)); last by [].
by rewrite (negbTE (cubical_even_odd he)).
Qed.

Let card_predC_eq (P Q : pred 'I_n) : Q =i [predC P] ->
  #|Q| = (n - #|P|)%N.
Proof.
move=> hQ; have h := cardC P; rewrite card_ord in h.
by rewrite -[X in (X - _)%N]h addKn; apply: eq_card.
Qed.

(** Supporting: members of Z^n_j are integer sequences and j <= n. *)
Lemma cubical_lattice_integer j z :
  cubical_lattice j z -> cubical_integer_lattice z /\ (j <= n)%N.
Proof.
move=> [he ho].
have hj : (j <= n)%N by rewrite -he -[X in (_ <= X)%N]card_ord max_card.
split=> // i.
have hU : #|[predU [pred i | cubical_even (z i)] &
    [pred i | cubical_odd (z i)]]| = #|'I_n|.
  have hI : #|[predI [pred i | cubical_even (z i)] &
      [pred i | cubical_odd (z i)]]| = 0%N.
    apply: eq_card0=> l; rewrite !inE.
    case he': (cubical_even (z l)) => //=.
    exact: negbTE (cubical_even_odd he').
  have := cardUI [pred i | cubical_even (z i)] [pred i | cubical_odd (z i)].
  by rewrite hI addn0 he ho subnKC // card_ord.
have /subset_cardP h := hU.
have hi : i \in [predU [pred i | cubical_even (z i)] &
    [pred i | cubical_odd (z i)]].
  by rewrite (h (subset_predT _)).
move: hi; rewrite !inE=> /orP [|]; first exact: cubical_even_int.
exact: cubical_odd_int.
Qed.

(** Source for [federer_4_2_5_lattice_union]: "Clearly
    Z^n = U{Z^n_j : j = 0, 1, ..., n}", Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_lattice_union :
  cubical_integer_lattice =
    \bigcup_(j in [set j | (j <= n)%N]) cubical_lattice j.
Proof.
apply/seteqP; split=> z.
- move=> hz; exists #|[pred i | cubical_even (z i)]|.
    by rewrite /= -[X in (_ <= X)%N]card_ord max_card.
  split=> //; exact: card_predC_eq (cubical_integer_odd_even hz).
- by move=> [j _ /cubical_lattice_integer []].
Qed.

(** Supporting: the parity predicates of the chosen centres. *)
Let cell_centre x : X :=
  [ffun i => if cubical_odd (x i) then x i else cubical_even_round (x i)].

Let cell_centre_even x i :
  cubical_even (cell_centre x i) = ~~ cubical_odd (x i).
Proof.
rewrite /cell_centre ffunE; case ho: (cubical_odd (x i)).
- exact/negbTE/cubical_odd_even.
- exact: cubical_even_round_even.
Qed.

Let cell_centre_odd x i :
  cubical_odd (cell_centre x i) = cubical_odd (x i).
Proof.
rewrite /cell_centre ffunE; case ho: (cubical_odd (x i)) => //.
exact/negbTE/cubical_even_odd/cubical_even_round_even.
Qed.

Let cell_centre_integer x : cubical_integer_lattice (cell_centre x).
Proof.
move=> i; rewrite /cell_centre ffunE; case ho: (cubical_odd (x i)).
- exact: cubical_odd_int ho.
- exact: cubical_even_int (cubical_even_round_even _).
Qed.

Let cell_centre_cell x : cubical_cell (cell_centre x) x.
Proof.
move=> i; rewrite cell_centre_even /cell_centre ffunE.
case ho: (cubical_odd (x i)) => //=.
by rewrite -/(cubical_even_distance _) cubical_even_distance_lt1 ho.
Qed.

Let dual_centre x : X :=
  [ffun i => if cubical_even (x i) then x i else cubical_odd_round (x i)].

Let dual_centre_even x i :
  cubical_even (dual_centre x i) = cubical_even (x i).
Proof.
rewrite /dual_centre ffunE; case he: (cubical_even (x i)) => //.
exact/negbTE/cubical_odd_even/cubical_odd_round_odd.
Qed.

Let dual_centre_odd x i :
  cubical_odd (dual_centre x i) = ~~ cubical_even (x i).
Proof.
rewrite /dual_centre ffunE; case he: (cubical_even (x i)).
- exact/negbTE/cubical_even_odd.
- exact: cubical_odd_round_odd.
Qed.

Let dual_centre_cell x : cubical_dual_cell (dual_centre x) x.
Proof.
move=> i; rewrite dual_centre_even /dual_centre ffunE.
case he: (cubical_even (x i)) => //=.
by apply: cubical_odd_round_distance; rewrite he.
Qed.

Let card_odd_le x : (#|[pred i | cubical_odd (x i)]| <= n)%N.
Proof. by rewrite -[X in (_ <= X)%N]card_ord max_card. Qed.

Let card_even_le x : (#|[pred i | cubical_even (x i)]| <= n)%N.
Proof. by rewrite -[X in (_ <= X)%N]card_ord max_card. Qed.

(** Source for [federer_4_2_5_skeleton]: the second description
    W'_k = R^n cap {x : card{i : x_i is an odd integer} >= n - k},
    Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_skeleton k :
  cubical_skeleton k =
    [set x | (n - k <= #|[pred i | cubical_odd (x i)]|)%N].
Proof.
apply/seteqP; split=> x.
- move=> [z [j hjk hz] hx] /=.
  have [hzi hjn] := cubical_lattice_integer hz.
  have [_ ho] := hz.
  apply: leq_trans (leq_sub2l _ hjk) _; rewrite -ho.
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE=> hzo.
  have := hx i; rewrite (negbTE (cubical_odd_even hzo))=> ->.
  exact: hzo.
- move=> /= hx; exists (cell_centre x); last exact: cell_centre_cell.
  exists (n - #|[pred i | cubical_odd (x i)]|)%N.
    by rewrite leq_subLR addnC -leq_subLR.
  split.
  + apply: card_predC_eq=> i; rewrite !inE; exact: cell_centre_even.
  + rewrite subKn //; apply: eq_card=> i; rewrite !inE.
    exact: cell_centre_odd.
Qed.

(** Source for [federer_4_2_5_dual_skeleton]: the second description
    W''_k = R^n cap {x : card{i : x_i is an even integer} >= n - k},
    Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_dual_skeleton k :
  cubical_dual_skeleton k =
    [set x | (n - k <= #|[pred i | cubical_even (x i)]|)%N].
Proof.
apply/seteqP; split=> x.
- move=> [z [j hjk hz] hx] /=.
  have [hzi hjn] := cubical_lattice_integer hz.
  have [he _] := hz.
  have hnk : (n - k <= j)%N by rewrite leq_subLR addnC -leq_subLR.
  apply: leq_trans hnk _; rewrite -he.
  apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE=> hze.
  by have := hx i; rewrite hze=> ->.
- move=> /= hx; exists (dual_centre x); last exact: dual_centre_cell.
  exists #|[pred i | cubical_even (x i)]|.
    by rewrite leq_subLR addnC -leq_subLR.
  split.
  + by apply: eq_card=> i; rewrite !inE dual_centre_even.
  + apply: card_predC_eq=> i; rewrite !inE; exact: dual_centre_odd.
Qed.

(** Supporting: the centre of a cell containing x is unique. *)
Lemma cubical_cell_centre_unique z w x :
  cubical_integer_lattice z -> cubical_integer_lattice w ->
  cubical_cell z x -> cubical_cell w x -> z = w.
Proof.
move=> hz hw hxz hxw; apply/ffunP=> i.
have := hxz i; have := hxw i.
have pz := cubical_int_parity (hz i); have pw := cubical_int_parity (hw i).
case ez: (cubical_even (z i)); case ew: (cubical_even (w i)) => /=.
- move=> h1 h2; apply: cubical_even_near_eq=> //.
  have := ler_distD (x i) (z i) (w i); rewrite [`|z i - x i|]distrC; lra.
- rewrite ew /= in pw=> e h; rewrite e in h; exfalso.
  have := cubical_even_odd_far ez pw; rewrite distrC; lra.
- rewrite ez /= in pz=> h e; rewrite e in h; exfalso.
  have := cubical_even_odd_far ew pz; rewrite distrC; lra.
- by move=> h1 h2; rewrite -h2 h1.
Qed.

(** Source for [federer_4_2_5_cell_partition]: the family
    {W'(z) : z in Z^n} is a partition of R^n, Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_cell_partition x :
  exists! z, cubical_integer_lattice z /\ cubical_cell z x.
Proof.
exists (cell_centre x); split; first by split; [exact: cell_centre_integer|
  exact: cell_centre_cell].
by move=> w [hw hxw]; apply: cubical_cell_centre_unique hxw.
Qed.

(** Supporting: each cube contains its centre. *)
Lemma cubical_cell_centre z : cubical_cell z z.
Proof. by move=> i; case: (cubical_even (z i)); rewrite ?subrr ?normr0. Qed.

Lemma cubical_dual_cell_centre z : cubical_dual_cell z z.
Proof. by move=> i; case: (cubical_even (z i)); rewrite ?subrr ?normr0. Qed.

(** Supporting: the centre of a dual cell containing x is unique. *)
Lemma cubical_dual_cell_centre_unique z w x :
  cubical_integer_lattice z -> cubical_integer_lattice w ->
  cubical_dual_cell z x -> cubical_dual_cell w x -> z = w.
Proof.
move=> hz hw hxz hxw; apply/ffunP=> i.
have := hxz i; have := hxw i.
have pz := cubical_int_parity (hz i); have pw := cubical_int_parity (hw i).
case ez: (cubical_even (z i)); case ew: (cubical_even (w i)) => /=.
- by move=> h1 h2; rewrite -h2 h1.
- rewrite ew /= in pw=> h e; rewrite e in h; exfalso.
  have := cubical_even_odd_far ez pw; lra.
- rewrite ez /= in pz=> e h; rewrite e in h; exfalso.
  have := cubical_even_odd_far ew pz; lra.
- move=> h1 h2; apply: cubical_odd_near_eq; rewrite ?ez ?ew //=.
  + by move: pz; rewrite ez.
  + by move: pw; rewrite ew.
  have := ler_distD (x i) (z i) (w i); rewrite [`|z i - x i|]distrC; lra.
Qed.

(** Source for [federer_4_2_5_dual_cell_partition]: the family
    {W''(z) : z in Z^n} is a partition of R^n, Federer 4.2.5, p. 402. *)
Theorem federer_4_2_5_dual_cell_partition x :
  exists! z, cubical_integer_lattice z /\ cubical_dual_cell z x.
Proof.
exists (dual_centre x); split.
- split=> // i; rewrite /dual_centre ffunE.
  case he: (cubical_even (x i)); first exact: cubical_even_int.
  exact: cubical_odd_int (cubical_odd_round_odd _).
- by move=> w [hw hxw]; apply: cubical_dual_cell_centre_unique hxw;
    first (move=> i; rewrite /dual_centre ffunE;
      case he: (cubical_even (x i)); [exact: cubical_even_int|
        exact: cubical_odd_int (cubical_odd_round_odd _)]).
Qed.

(** Supporting: the skeletons increase with k. *)
Lemma cubical_skeleton_mono k l :
  (k <= l)%N -> cubical_skeleton k `<=` cubical_skeleton l.
Proof.
move=> hkl x; rewrite !federer_4_2_5_skeleton /=.
by apply: leq_trans; apply: leq_sub2l.
Qed.

Lemma cubical_dual_skeleton_mono k l :
  (k <= l)%N -> cubical_dual_skeleton k `<=` cubical_dual_skeleton l.
Proof.
move=> hkl x; rewrite !federer_4_2_5_dual_skeleton /=.
by apply: leq_trans; apply: leq_sub2l.
Qed.

End CubicalSkeleton.

Arguments cubical_lattice {R} n j.
Arguments cubical_integer_lattice {R} n.
Arguments cubical_skeleton {R} n k.
Arguments cubical_dual_skeleton {R} n k.
