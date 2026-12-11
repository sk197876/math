(** Federer (1969), 4.2.6, p. 404: "all those linear automorphisms of
    R^n which permute the set consisting of the standard base vectors and
    their negatives belong to Xi, and tau_z in Xi whenever z in Z^n_n".
    Such an automorphism is written x |-> ((-1)^(s_i) x_(pi(i)))_i with
    s : 'I_n -> bool and pi a permutation of 'I_n.  Every map of this
    form is a linear bijection sending e_j to +-e_(pi^-1(j)); conversely
    every univalent linear map sending each e_j to some +-e_i has this
    form ([federer_4_2_6_base_permutation_symmetry]).  The proofs use the
    invariance of the order statistic under permutations of the indices,
    d(-t) = d(t) and d(t + w) = d(t) for even w, where d is the distance
    to the even integers, and the defining condition of sigma_m with a
    transformed even lattice point. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets reals lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionOrder
  CubicalRetraction CubicalRetractionSymmetry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalParityMoves.
Variable R : realType.
Implicit Types (s t w : R).

Lemma cubical_even_opp t : cubical_even t -> cubical_even (- t).
Proof.
by case/cubical_evenP=> k ->; apply/cubical_evenP; exists (- k);
  rewrite mulrNz mulrN.
Qed.

Lemma cubical_even_add s t :
  cubical_even s -> cubical_even t -> cubical_even (s + t).
Proof.
case/cubical_evenP=> k ->; case/cubical_evenP=> l ->.
by apply/cubical_evenP; exists (k + l); rewrite intrD mulrDr.
Qed.

Lemma cubical_even_round_close1 t :
  `|t - cubical_even_round t| <= 1.
Proof.
have [h1 h2] := cubical_even_round_bounds t.
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Supporting: d(-t) = d(t). *)
Lemma cubical_even_distance_opp t :
  cubical_even_distance (- t) = cubical_even_distance t.
Proof.
have he := cubical_even_opp (cubical_even_round_even t).
have e : - t - - cubical_even_round t = - (t - cubical_even_round t).
  by rewrite opprB opprK addrC.
rewrite (cubical_even_distance_eq he); last first.
  by rewrite e normrN cubical_even_round_close1.
by rewrite e normrN.
Qed.

(** Supporting: d(t + w) = d(t) for even w. *)
Lemma cubical_even_distance_shift t w :
  cubical_even w -> cubical_even_distance (t + w) = cubical_even_distance t.
Proof.
move=> hw.
have he := cubical_even_add (cubical_even_round_even t) hw.
have e : t + w - (cubical_even_round t + w) = t - cubical_even_round t.
  by rewrite opprD addrACA subrr addr0.
rewrite (cubical_even_distance_eq he); last first.
  by rewrite e cubical_even_round_close1.
by rewrite e.
Qed.

Lemma cubical_sign_sqr (b : bool) : (-1) ^+ b * (-1) ^+ b = 1 :> R.
Proof. by case: b; rewrite ?expr1 ?expr0 ?mulN1r ?opprK ?mul1r. Qed.

Lemma cubical_even_distance_sign (b : bool) t :
  cubical_even_distance ((-1) ^+ b * t) = cubical_even_distance t.
Proof.
by case: b; rewrite ?expr1 ?expr0 ?mulN1r ?mul1r ?cubical_even_distance_opp.
Qed.

Lemma cubical_even_sign (b : bool) t :
  cubical_even t -> cubical_even ((-1) ^+ b * t).
Proof.
by case: b; rewrite ?expr1 ?expr0 ?mulN1r ?mul1r //; exact: cubical_even_opp.
Qed.

Lemma cubical_clamp_opp s : cubical_clamp (- s) = - cubical_clamp s.
Proof.
case: (cubical_clamp_cases s)=> [[h ->]|[h ->]|[h ->]].
- by apply: cubical_clamp_id; move: h=> /andP [h1 h2]; apply/andP; split;
    lra.
- by apply: cubical_clamp_le1; lra.
- by rewrite opprK; apply: cubical_clamp_ge1; lra.
Qed.

Lemma cubical_clamp_sign (b : bool) s :
  cubical_clamp ((-1) ^+ b * s) = (-1) ^+ b * cubical_clamp s.
Proof.
by case: b; rewrite ?expr1 ?expr0 ?mulN1r ?mul1r ?cubical_clamp_opp.
Qed.

End CubicalParityMoves.

Section CubicalOrderPermutation.
Variable R : realType.
Variable n : nat.

(** Supporting: theta_m is invariant under permutations of the
    indices. *)
Lemma cubical_order_statistic_perm (a : 'I_n -> R) (pi : 'S_n) m :
  cubical_order_statistic (fun i => a (pi i)) m =
    cubical_order_statistic a m.
Proof.
rewrite /cubical_order_statistic; congr nth.
apply/perm_sortP; [exact: le_total | exact: le_trans | exact: le_anti |].
have -> : [seq a (pi i) | i <- enum 'I_n] =
    [seq a i | i <- [seq pi i | i <- enum 'I_n]].
  by elim: (enum 'I_n)=> //= ? ? ->.
apply: perm_map; apply: uniq_perm.
- by rewrite map_inj_uniq ?enum_uniq //; exact: perm_inj.
- exact: enum_uniq.
- move=> i; rewrite mem_enum.
  have hi : i \in [seq pi i | i <- enum 'I_n].
    by apply/mapP; exists (pi^-1 i)%g; rewrite ?mem_enum ?permKV.
  by rewrite hi.
Qed.

End CubicalOrderPermutation.

Section CubicalSignedPermutation.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Local Notation Xi := (@cubical_symmetry_group R n).
Implicit Types (x y z : X) (m : nat) (s : {ffun 'I_n -> bool})
  (pi : 'S_n).

(** Source for [cubical_signed_permutation]: the linear automorphisms of
    R^n permuting {e_1, ..., e_n, -e_1, ..., -e_n}, Federer 4.2.6,
    p. 404, in the form x |-> ((-1)^(s_i) x_(pi(i)))_i. *)
Definition cubical_signed_permutation s pi x : X :=
  [ffun i => (-1) ^+ s i * x (pi i)].

Local Notation xi := cubical_signed_permutation.

Lemma cubical_signed_permutation_is_linear s pi : linear (xi s pi).
Proof.
move=> a x y; apply/ffunP=> i; rewrite !ffunE.
by rewrite /GRing.scale /=; ring.
Qed.

HB.instance Definition _ s pi :=
  GRing.isLinear.Build R X X *:%R (xi s pi)
    (cubical_signed_permutation_is_linear s pi).

(** Supporting: the image of e_j is +-e_(pi^-1(j)). *)
Lemma cubical_signed_permutation_basis s pi (j : 'I_n) :
  xi s pi [ffun l => (l == j)%:R] =
    (-1) ^+ s (pi^-1 j)%g *: [ffun l => (l == (pi^-1 j)%g)%:R].
Proof.
apply/ffunP=> i; rewrite !ffunE /GRing.scale /=.
have -> : (pi i == j) = (i == (pi^-1 j)%g).
  by apply/eqP/eqP=> [<-|->]; rewrite ?permK ?permKV.
by case: eqP=> [->|_]; rewrite ?mulr1 ?mulr0.
Qed.

Definition cubical_signed_permutation_inverse s pi : {ffun 'I_n -> bool} :=
  [ffun j => s (pi^-1 j)%g].

Lemma cubical_signed_permutationK s pi :
  cancel (xi s pi) (xi (cubical_signed_permutation_inverse s pi) pi^-1).
Proof.
move=> x; apply/ffunP=> j; rewrite !ffunE permKV mulrA.
by rewrite cubical_sign_sqr mul1r.
Qed.

Lemma cubical_signed_permutationKV s pi :
  cancel (xi (cubical_signed_permutation_inverse s pi) pi^-1) (xi s pi).
Proof.
move=> x; apply/ffunP=> i; rewrite !ffunE permK mulrA.
by rewrite cubical_sign_sqr mul1r.
Qed.

Lemma cubical_signed_permutation_norm s pi x : NX (xi s pi x) = NX x.
Proof.
apply: inner_norm_value; first exact: inner_norm_nonnegative.
rewrite inner_norm_sqr /euclidean_inner_product.
rewrite (reindex_inj (@perm_inj _ pi)) /=.
apply: eq_bigr=> i _; rewrite !ffunE mulrACA cubical_sign_sqr mul1r.
by [].
Qed.

Lemma cubical_signed_permutation_weight s pi m x :
  u m (xi s pi x) = u m x.
Proof.
rewrite /cubical_retraction_weight; case: ltnP=> // hm.
have -> : (fun i => cubical_even_distance (xi s pi x i)) =
    (fun i => cubical_even_distance (x (pi i))).
  by apply: funext=> i; rewrite ffunE cubical_even_distance_sign.
exact: (cubical_order_statistic_perm
  (fun i => cubical_even_distance (x i))).
Qed.

(** Source for [federer_4_2_6_signed_permutation_symmetry]: "all those
    linear automorphisms of R^n which permute the set consisting of the
    standard base vectors and their negatives belong to Xi", Federer
    4.2.6, p. 404. *)
Theorem federer_4_2_6_signed_permutation_symmetry s pi : Xi (xi s pi).
Proof.
split.
- exists (xi (cubical_signed_permutation_inverse s pi) pi^-1).
    exact: cubical_signed_permutationK.
  exact: cubical_signed_permutationKV.
- by move=> x y; rewrite -linearB cubical_signed_permutation_norm.
- by move=> m x _; rewrite cubical_signed_permutation_weight.
- move=> m x _ hu.
  pose z : X := [ffun i => cubical_even_round (x i)].
  pose z' : X := xi s pi z.
  have hz' : cubical_even_point z'.
    move=> i; rewrite !ffunE; apply: cubical_even_sign.
    exact: cubical_even_round_even.
  have hclose i : `|xi s pi x i - z' i| <= 1.
    rewrite !ffunE -mulrBr normrM normrX normrN normr1 expr1n mul1r.
    exact: cubical_even_round_close1.
  have hu' : 0 < u m (xi s pi x) by rewrite cubical_signed_permutation_weight.
  apply/ffunP=> i.
  rewrite (federer_4_2_6_retraction_lattice hz' hclose hu').
  rewrite cubical_signed_permutation_weight !ffunE -mulrBr -mulrA.
  by rewrite cubical_clamp_sign -mulrDr.
Qed.

(** Source for [cubical_translation]: the translation tau_z,
    tau_z(x) = x + z, Federer 4.2.6, p. 404 (notation of 4.1.7). *)
Definition cubical_translation z x : X := x + z.

(** Source for [federer_4_2_6_translation_symmetry]: "tau_z in Xi
    whenever z in Z^n_n", Federer 4.2.6, p. 404. *)
Theorem federer_4_2_6_translation_symmetry z :
  cubical_lattice n n z -> Xi (cubical_translation z).
Proof.
move=> /cubical_even_point_lattice hz.
have hw m x : u m (cubical_translation z x) = u m x.
  rewrite /cubical_retraction_weight; case: ltnP=> // hm.
  congr cubical_order_statistic; apply: funext=> i.
  by rewrite /cubical_translation ffunE cubical_even_distance_shift.
split.
- exists (cubical_translation (- z))=> x.
    by rewrite /cubical_translation addrK.
  by rewrite /cubical_translation subrK.
- move=> x y; rewrite /cubical_translation.
  by rewrite opprD addrACA subrr addr0.
- by move=> m x _; rewrite hw.
- move=> m x _ hu.
  pose z' : X := [ffun i => cubical_even_round (x i) + z i].
  have hz' : cubical_even_point z'.
    move=> i; rewrite ffunE; apply: cubical_even_add=> //.
    exact: cubical_even_round_even.
  have e i : cubical_translation z x i - z' i = x i - cubical_even_round (x i).
    by rewrite /cubical_translation !ffunE opprD addrACA subrr addr0.
  have hclose i : `|cubical_translation z x i - z' i| <= 1.
    by rewrite e cubical_even_round_close1.
  have hu' : 0 < u m (cubical_translation z x) by rewrite hw.
  apply/ffunP=> i.
  rewrite (federer_4_2_6_retraction_lattice hz' hclose hu') e hw.
  rewrite /cubical_translation !ffunE; ring.
Qed.

Local Notation ee j := ([ffun l : 'I_n => (l == j)%:R] : X).

(** Source for [federer_4_2_6_base_permutation_symmetry]: "all those
    linear automorphisms of R^n which permute the set consisting of the
    standard base vectors and their negatives belong to Xi", Federer
    4.2.6, p. 404.  Such an automorphism f is univalent and maps each e_j
    to some +-e_i; these two properties suffice: f = xi s pi for suitable
    s and pi. *)
Theorem federer_4_2_6_base_permutation_symmetry (f : {linear X -> X}) :
  injective f ->
  (forall j : 'I_n, exists (i : 'I_n) (b : bool), f (ee j) = (-1) ^+ b *: ee i)
  -> Xi f.
Proof.
move=> hinj hf.
have [g hg] := choice hf.
have [c hc] := choice hg.
have hginj : injective g.
  move=> j j' hjj; case: (eqVneq j j')=> // hne; exfalso.
  have h1 : f (ee j) = f (((-1) ^+ c j * (-1) ^+ c j') *: ee j').
    rewrite linearZ /= !hc -hjj scalerA -mulrA cubical_sign_sqr mulr1.
    by [].
  have := congr1 (fun F : X => F j) (hinj _ _ h1).
  rewrite /= !ffunE eqxx (negbTE hne) /GRing.scale /= mulr0=> /eqP.
  by rewrite oner_eq0.
pose pi : 'S_n := perm hginj.
pose s' : {ffun 'I_n -> bool} := [ffun i => c ((pi^-1)%g i)].
have hdec x : x = \sum_(j < n) x j *: ee j.
  apply/ffunP=> i; rewrite sum_ffunE (bigD1 i) //= big1 => [|j hj].
    by rewrite !ffunE eqxx /GRing.scale /= mulr1 addr0.
  by rewrite !ffunE eq_sym (negbTE hj) /GRing.scale /= mulr0.
have hfx : f =1 xi s' (pi^-1)%g.
  move=> x; rewrite (hdec x) !linear_sum; apply: eq_bigr=> j _.
  rewrite !linearZ /= hc cubical_signed_permutation_basis invgK ffunE.
  by rewrite permK permE.
have -> : (f : X -> X) = xi s' (pi^-1)%g := funext hfx.
exact: federer_4_2_6_signed_permutation_symmetry.
Qed.

End CubicalSignedPermutation.
