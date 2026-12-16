(** Menne (2010), proof of Lemma 3.6, p. 382. Partition the centre
    set by the components of the unit ball union. Translate each
    part along a line normal to the comparison plane, with a bound
    depending only on the slope and the original number of centres. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultilayerBallComponents MultilayerRelocation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComponentDecomposition.
Variables (R : realType) (X : metricType R) (F : {fset X}).
Local Notation root := (@menne_unit_ball_root R X F).
Local Notation B x t := (@metric_open_ball R X x t).

Definition menne_component_ball_union (a : F -> X) (i : F) (t : R) : set X :=
  \bigcup_(j in [set j : F | root j == i]) B (a j) t.

Lemma menne_component_ball_union_open a i t : open (menne_component_ball_union a i t).
Proof. by apply: bigcup_open=> j _; exact: metric_open_ball_open. Qed.

Lemma menne_component_ball_union_cover a t :
  \bigcup_(i : F) menne_component_ball_union a i t = \bigcup_(j : F) B (a j) t.
Proof.
apply/seteqP; split=> z.
- by move=> [i _ [j _ close]]; exists j.
- move=> [j _ close]; exists (root j)=> //.
  exists j; [exact: (eqxx (root j)) | exact: close].
Qed.

Lemma menne_component_ball_union_disjoint a t :
  t <= 1 -> (forall i j : F, root i <> root j -> 2 <= mdist (a i) (a j)) ->
  forall i j, i <> j -> menne_component_ball_union a i t `&` menne_component_ball_union a j t = set0.
Proof.
move=> t1 separated i j different; apply/seteqP; split=> z; last by [].
move=> [[p /eqP pi pz] [q /eqP qj qz]].
have different_roots : root p <> root q by rewrite pi qj.
have lower := separated p q different_roots.
have triangle := metric_triangle (a p) z (a q).
rewrite (metric_sym z (a q)) in triangle.
change (is_true (mdist (a p) z < t)) in pz.
change (is_true (mdist (a q) z < t)) in qz.
lra.
Qed.

Lemma menne_original_component_separation (i j : F) : root i <> root j -> 2 <= mdist (val i) (val j).
Proof.
move=> different; rewrite leNgt; apply/negP=> overlap.
apply: different.
exact: (elimT (@fingraph.rootP F (@menne_unit_ball_edge R X F)
  (@menne_unit_ball_connect_symmetric R X F) i j) (connect1 overlap)).
Qed.

End ComponentDecomposition.

Section BoundedRelocation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variables (F : {fset X}) (T : projection_grassmann R n k) (s : R).
Local Notation root := (@menne_unit_ball_root R X F).
Local Notation P := (set_val T : Hom E E).

Theorem menne_3_6_bounded_relocation (Q : nat) :
  (k < n)%N -> 0 < s -> (#|` F | <= Q)%N ->
  (forall i j : F, N (P (val j-val i)) <= s*N (val j-val i)) ->
  let D := (2:R)*Q%:R in
  let L := 2+2*D+2*D/s in
  exists shift : F -> E,
    let b (i : F) := val i+shift (root i) in
    [ /\ (forall i, N (b i) <= D+L*Q%:R),
         (forall i j, N (P (b j-b i)) <= s*N (b j-b i)) &
         (forall i j, root i <> root j -> (2:R) <= N (b j-b i)) ].
Proof.
move=> codimension s0 cardinal slopes D L.
have [v [norm_v normal_v]] := @menne_multilayer_unit_normal R n k T codimension.
pose rank (i : F) : nat := val (enum_rank i).
pose label (i : F) : R := (rank i)%:R.
have upper_rank i : (rank i < #|`F|)%N by rewrite cardfE; exact: ltn_ord.
have injective_rank : injective rank.
  by move=> i j equal; apply: enum_rank_inj; exact: val_inj equal.
have label_bounds i : 0 <= label i <= Q%:R.
  by rewrite /label ler0n ler_nat (leq_trans (ltnW (upper_rank i)) cardinal).
have label_difference i j : i <> j -> 1 <= `|label j-label i|.
  move=> different.
  have different_rank : rank i != rank j.
    by apply/eqP=> equal; apply: different; exact: injective_rank equal.
  have greater a b : (rank a < rank b)%N -> 1 <= label b-label a.
    move=> smaller.
    change (is_true (((1%N)%:R : R) <= (rank b)%:R - (rank a)%:R)).
    by rewrite lerBrDl -natrD ler_nat addn1.
  case: (ltP (label i) (label j))=> order.
  - have smaller : (rank i < rank j)%N by move: order; rewrite /label ltr_nat.
    by rewrite ger0_norm; [exact: greater | rewrite subr_ge0 /label ler_nat ltnW].
  - have smaller : (rank j < rank i)%N.
      by rewrite ltn_neqAle eq_sym different_rank /=; move: order; rewrite /label ler_nat.
    by rewrite distrC ger0_norm; [exact: greater | rewrite subr_ge0 /label ler_nat ltnW].
have distance i : N (val i-val (root i)) <= D.
  rewrite -inner_metric_distanceE metric_sym.
  apply: le_trans (@menne_3_6_unit_ball_root_radius R X F i) _.
  by rewrite /D ler_pM2l ?ltr0n // ler_nat.
have D0 : 0 <= D by rewrite /D mulr_ge0 ?ler0n.
have [shift [_ [bounded [new_slopes apart]]]] :=
  @menne_3_6_relocate_transverse_centres R n k F F T val root val label s D Q%:R v
    s0 D0 norm_v normal_v label_bounds label_difference distance slopes.
by exists shift; split.
Qed.

End BoundedRelocation.

Section RelocatedSubunions.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Variable F : {fset X}.
Local Notation root := (@menne_unit_ball_root R X F).
Local Notation B a u := (@metric_open_ball R X a u).
Local Notation C := (@menne_component_ball_union R X F).
Variables (a : F -> X) (shift : F -> E).
Local Notation g i := (fun x : X => (x+shift i : X)).
Local Notation b := (fun i : F => g (root i) (a i)).

Lemma menne_3_6_translated_component_preimage_balls (i : F) (u : R) :
  g i @^-1` (C b i u) = C a i u.
Proof.
have distance x y : mdist (g i x) (g i y) = mdist x y.
  by rewrite !inner_metric_distanceE opprD addrACA addrN addr0.
apply/seteqP; split=> x.
- move=> [j /eqP ji near]; exists j; first by rewrite /mkset ji eqxx.
  change (is_true (mdist (g (root j) (a j)) (g i x) < u)) in near.
  by move: near; rewrite ji distance.
- move=> [j /eqP ji near]; exists j; first by rewrite /mkset ji eqxx.
  change (is_true (mdist (g (root j) (a j)) (g i x) < u)).
  by rewrite ji distance.
Qed.

Lemma menne_3_6_translated_union_preimage_balls (i : F) (u : R) :
  u <= 1 -> (forall j, i <> j -> C b i 1 `&` C b j 1 = set0) ->
  (g i @^-1` (\bigcup_(j : F) B (b j) u)) `&` C a i 1 = C a i u.
Proof.
move=> u1 disjoint.
have preimage := menne_3_6_translated_component_preimage_balls i.
rewrite -(preimage u) -(preimage 1); apply/seteqP; split=> z.
- move=> [[j _ close] in_i].
  have in_j : C b (root j) 1 (g i z).
    exists j; first by rewrite /mkset eqxx.
    by apply: lt_le_trans close u1.
  have same : i = root j.
    apply: contrapT=> different.
    have overlap : (C b i 1 `&` C b (root j) 1) (g i z) := conj in_i in_j.
    by move: overlap; rewrite (disjoint (root j) different).
  exists j; first by rewrite /mkset same eqxx.
  exact: close.
- move=> [j same close]; split; first by exists j.
  by exists j=> //; exact: lt_le_trans close u1.
Qed.

End RelocatedSubunions.
