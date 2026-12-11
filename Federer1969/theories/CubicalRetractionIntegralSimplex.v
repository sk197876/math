(** Federer (1969), 4.2.7, printed p. 405, supporting computation: the
    chamber B = R^n /\ {x : 0 <= x_1 <= ... <= x_n <= 1} of 4.2.6 has
    L^n(B) = 1/n!. Federer uses the volumes of the simplices
    {0 <= y_1 <= ... <= y_m <= t} and {t <= y_(m+1) <= ... <= y_(n-1) <= 1}
    in the computation of int_B (x_(m+1))^{-m} dL^n x on p. 405 (2.7.16,
    p. 136). Here the value is derived from 4.2.6, p. 404: the cube
    A = [-1,1]^n, of measure 2^n, is the union of an L^n almost
    disjointed family of 2^n n! images of B under signed permutations,
    which are orthogonal maps and preserve L^n (2.7.16, p. 135). *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets cardinality reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm FiniteCoordinates OrthogonalMaps
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanLebesgueLinear
  TopologicalBorel EuclideanCoordinateMetric CubicalRetractionIntegralWeight
  CubicalRetraction CubicalRetractionSymmetry
  CubicalRetractionSignedPermutation CubicalRetractionChambers.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [measure_null_overlap_union]: phi(U_(j in s) S_j) =
    sum_(j in s) phi(S_j) for phi measurable sets S_j with
    phi(S_i /\ S_j) = 0 whenever i <> j, by 2.1.2, p. 54, and 2.1.3,
    p. 55; supporting Federer 4.2.7, p. 405. *)
Lemma measure_null_overlap_union (R : realType) (X : choiceType)
    (J : countType) (mu : set X -> \bar R) (hm : is_measure mu)
    (S : J -> set X) (s : seq J) :
  uniq s -> (forall j, measure_measurable mu (S j)) ->
  (forall i j, i != j -> mu (S i `&` S j) = 0%E) ->
  mu (\bigcup_(j in [set j | j \in s]) S j) = (\sum_(j <- s) mu (S j))%E.
Proof.
move=> + hmeas hnull; elim: s=> [|j s ih] /=.
  move=> _; rewrite big_nil.
  have -> : \bigcup_(j in [set j | j \in [::]]) S j = set0.
    by apply/seteqP; split=> x // [i].
  exact: (measure_empty hm).
move=> /andP [hjs hs]; rewrite big_cons -(ih hs).
pose U := \bigcup_(i in [set i | i \in s]) S i.
have -> : \bigcup_(i in [set i | i \in j :: s]) S i = S j `|` U.
  apply/seteqP; split=> x.
    by move=> [i /=]; rewrite in_cons=> /orP [/eqP ->|hi] hx; [left|right;
      exists i].
  by move=> [hx|[i /= hi hx]]; [exists j=> //=; rewrite in_cons eqxx|
    exists i=> //=; rewrite in_cons hi orbT].
have hU0 : mu (U `&` S j) = 0%E.
  have -> : U `&` S j = \bigcup_(i in [set i | i \in s]) (S i `&` S j).
    apply/seteqP; split=> x.
      by move=> [[i hi hx] hj]; exists i.
    by move=> [i hi [hx hj]]; split=> //; exists i.
  apply: (measure_null_countable_union hm (countableP _))=> i /= hi.
  apply: hnull; apply/eqP=> hij; move: hjs; rewrite -hij hi.
  by [].
rewrite (hmeas j (S j `|` U)) (hmeas j U) hU0 add0e.
congr (_ + _)%E.
  by congr mu; apply/seteqP; split=> x; [move=> []|move=> hx; split=> //;
    left].
by congr mu; apply/seteqP; split=> x; [move=> [[]]|move=> [hx hj];
  split=> //; right].
Qed.

Section CubicalChamberMeasure.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation B := (@cubical_chamber R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation xi := (@cubical_signed_permutation R n).
Local Notation J := ({ffun 'I_n -> bool} * 'S_n)%type.

(** Source for [cubical_signed_permutation_orthogonal]: the signed
    permutations are orthogonal maps, Federer 4.2.6, p. 404 (they are
    isometries in Xi); supporting 4.2.7, p. 405. *)
Lemma cubical_signed_permutation_orthogonal s pi :
  is_orthogonal_map (@euclidean_inner_product R n)
    (@euclidean_inner_product R n) (xi s pi).
Proof.
move=> x y; rewrite /euclidean_inner_product.
apply/esym; rewrite (reindex_inj (@perm_inj _ pi)) /=.
by apply: eq_bigr=> i _; rewrite !ffunE mulrACA cubical_sign_sqr mul1r.
Qed.

(** Source for [cubical_signed_permutation_preimage]: L^n[g^{-1}(S)] =
    L^n(S) for every signed permutation g, by 2.7.16, p. 135;
    supporting Federer 4.2.7, p. 405. *)
Lemma cubical_signed_permutation_preimage s pi (S : set X) :
  Leb (xi s pi @^-1` S) = Leb S.
Proof.
exact: (euclidean_orthogonal_pushforward
  (cubical_signed_permutation_orthogonal s pi)).
Qed.

(** Source for [cubical_signed_permutation_image]: the image of S under
    a signed permutation is the inverse image of S under the inverse
    signed permutation; supporting Federer 4.2.7, p. 405. *)
Lemma cubical_signed_permutation_image s pi (S : set X) :
  xi s pi @` S =
    xi (cubical_signed_permutation_inverse s pi) pi^-1 @^-1` S.
Proof.
apply/seteqP; split=> x.
  by move=> [y hy <-] /=; rewrite cubical_signed_permutationK.
move=> hx; exists (xi (cubical_signed_permutation_inverse s pi) pi^-1 x)=> //.
exact: cubical_signed_permutationKV.
Qed.

(** Source for [cubical_signed_permutation_measurable]: images of L^n
    measurable sets under signed permutations are L^n measurable, by
    2.1.2, p. 54, and 2.7.16, p. 135; supporting Federer 4.2.7,
    p. 405. *)
Lemma cubical_signed_permutation_measurable s pi (S : set X) :
  measure_measurable Leb S -> measure_measurable Leb (xi s pi @` S).
Proof.
move=> hS T; rewrite cubical_signed_permutation_image.
pose g := xi (cubical_signed_permutation_inverse s pi) pi^-1.
pose f := xi s pi.
have hfg : cancel f g := cubical_signed_permutationK s pi.
have hgf : cancel g f := cubical_signed_permutationKV s pi.
have e1 : T `&` g @^-1` S = g @^-1` (f @^-1` T `&` S).
  apply/seteqP; split=> x /= [h1 h2]; split=> //.
    by rewrite hgf.
  by move: h1; rewrite hgf.
have e2 : T `\` g @^-1` S = g @^-1` (f @^-1` T `\` S).
  apply/seteqP; split=> x /= [h1 h2]; split=> //.
    by rewrite hgf.
  by move: h1; rewrite hgf.
rewrite e1 e2 !cubical_signed_permutation_preimage -hS.
by rewrite cubical_signed_permutation_preimage.
Qed.

(** Source for [cubical_unit_cube_measure]: L^n(A) = 2^n for
    A = [-1,1]^n, by 2.7.16, p. 135 (the measure of a box); supporting
    Federer 4.2.7, p. 404. *)
Lemma cubical_unit_cube_measure : Leb A = (2 ^+ n)%:R%:E.
Proof.
have -> : A = [set x : X | forall i, -1 <= x i <= 1].
  by apply/seteqP; split=> x hx i; have := hx i; rewrite ler_norml.
rewrite (@euclidean_closed_box R n (fun _ => -1) (fun _ => 1)).
  by rewrite opprK prodr_const card_ord natrX.
by move=> _; apply: (@le_trans _ _ 0); [rewrite lerN10|exact: ler01].
Qed.

(** Local: the sets {x : a x_i + b x_j < c} are open, because the
    function [x |-> a x_i + b x_j] is Lipschitzian. *)
Let coordinate_lipschitz (a b c : R) (i j : 'I_n) :
  open [set x : inner_metric_space (@euclidean_inner_productP R n) |
    a * x i + b * x j < c].
Proof.
apply: (@metric_lipschitz_sublevel_open R _ _ (`|a| + `|b|)).
  by rewrite addr_ge0.
move=> x y; rewrite inner_metric_distanceE.
have e : a * x i + b * x j - (a * y i + b * y j) =
    a * (x - y) i + b * (x - y) j by rewrite !ffunE; ring.
rewrite e (le_trans (ler_normD _ _)) // !normrM mulrDl.
apply: lerD; apply: ler_wpM2l=> //; exact: euclidean_coordinate_norm_bound.
Qed.

(** Local: the sets {x : c <= a x_i + b x_j} are closed. *)
Let coordinate_closed (a b c : R) (i j : 'I_n) :
  closed [set x : inner_metric_space (@euclidean_inner_productP R n) |
    c <= a * x i + b * x j].
Proof.
have -> : [set x : inner_metric_space (@euclidean_inner_productP R n) |
    c <= a * x i + b * x j] = ~` [set x | a * x i + b * x j < c].
  by apply/seteqP; split=> x /=; rewrite leNgt=> /negP.
rewrite closedC; exact: coordinate_lipschitz.
Qed.

(** Source for [cubical_chamber_closed]: B is closed, as the
    intersection of the closed half-spaces {x : 0 <= x_i},
    {x : x_i <= 1} and {x : x_i <= x_j} (i <= j); supporting Federer
    4.2.7, p. 405. *)
Lemma cubical_chamber_closed :
  closed (B : set (inner_metric_space (@euclidean_inner_productP R n))).
Proof.
have -> : B = \bigcap_(i in [set: 'I_n])
    ([set x : inner_metric_space (@euclidean_inner_productP R n) |
      0 <= 1 * x i + 0 * x i] `&`
     [set x | -1 <= -1 * x i + 0 * x i] `&`
     \bigcap_(j in [set j : 'I_n | (i <= j)%N])
       [set x | 0 <= -1 * x i + 1 * x j]).
  apply/seteqP; split=> x.
    move=> [h1 h2] i _; have /andP [a b] := h1 i.
    rewrite /= !mul0r !addr0 !mul1r !mulN1r lerN2; split=> [|j hj] //.
    by rewrite /= mul1r mulN1r addrC subr_ge0; exact: h2.
  move=> h; split=> [i|i j hij].
    have [[a b] _] := h i I; move: a b.
    by rewrite /= !mul0r !addr0 !mul1r !mulN1r lerN2=> -> ->.
  have [_ c] := h i I; have := c j hij.
  by rewrite /= mul1r mulN1r addrC subr_ge0.
apply: closed_bigI=> i _; apply: closedI; first apply: closedI.
- exact: coordinate_closed.
- exact: coordinate_closed.
- by apply: closed_bigI=> j _; exact: coordinate_closed.
Qed.

(** Source for [cubical_chamber_measurable]: B is closed, hence a Borel
    set and L^n measurable, by 2.2.3, p. 60, and 2.7.16, p. 135;
    supporting Federer 4.2.7, p. 405. *)
Lemma cubical_chamber_measurable : measure_measurable Leb B.
Proof.
apply: euclidean_borel_measurable; apply: closed_borel_set.
exact: cubical_chamber_closed.
Qed.

(** Source for [cubical_unit_cube_closed]: A = [-1,1]^n is closed;
    supporting Federer 4.2.7, p. 405. *)
Lemma cubical_unit_cube_closed :
  closed (A : set (inner_metric_space (@euclidean_inner_productP R n))).
Proof.
have -> : A = \bigcap_(i in [set: 'I_n])
    ([set x : inner_metric_space (@euclidean_inner_productP R n) |
      -1 <= 1 * x i + 0 * x i] `&` [set x | -1 <= -1 * x i + 0 * x i]).
  apply/seteqP; split=> x.
    move=> hx i _; have := hx i; rewrite ler_norml=> /andP [h1 h2].
    by rewrite /= !mul0r !addr0 mul1r mulN1r lerN2.
  move=> h i; have [h1 h2] := h i I; move: h1 h2.
  by rewrite /= !mul0r !addr0 mul1r mulN1r lerN2 ler_norml=> -> ->.
apply: closed_bigI=> i _; apply: closedI; exact: coordinate_closed.
Qed.

(** Source for [cubical_unit_cube_measurable]: A is L^n measurable, by
    2.2.3, p. 60, and 2.7.16, p. 135; supporting Federer 4.2.7,
    p. 405. *)
Lemma cubical_unit_cube_measurable : measure_measurable Leb A.
Proof.
apply: euclidean_borel_measurable; apply: closed_borel_set.
exact: cubical_unit_cube_closed.
Qed.

(** Source for [cubical_chamber_measure]: L^n(B) = 1/n!, Federer 4.2.6,
    p. 404, and 4.2.7, p. 405: the 2^n n! images of B under signed
    permutations have the measure of B, meet in L^n null sets and cover
    A, whose measure is 2^n. *)
Lemma cubical_chamber_measure : Leb B = ((n`!)%:R^-1)%:E.
Proof.
have hLm := euclidean_lebesgue_is_measure R n.
have hch (p : J) : Leb (xi p.1 p.2 @` B) = Leb B.
  by rewrite cubical_signed_permutation_image
    cubical_signed_permutation_preimage.
have hmeas (p : J) : measure_measurable Leb (xi p.1 p.2 @` B).
  exact: cubical_signed_permutation_measurable cubical_chamber_measurable.
have hsum : Leb A = (\sum_(p <- enum {: J}) Leb B)%E.
  rewrite federer_4_2_6_cube_union.
  have -> : [set: J] = [set p | p \in enum {: J}].
    by apply/seteqP; split=> p //= _; rewrite mem_enum.
  rewrite (measure_null_overlap_union hLm (enum_uniq _) hmeas).
    by apply: eq_bigr=> p _; exact: hch.
  exact: federer_4_2_6_cube_chambers_disjoint.
have hBA : B `<=` A.
  by move=> x [hx _] i; have /andP [h0 h1] := hx i; rewrite ger0_norm.
have hB0 : (0 <= Leb B)%E := measure_nonnegative hLm B.
have hB1 : (Leb B <= (2 ^+ n)%:R%:E)%E.
  by rewrite -cubical_unit_cube_measure; exact: (measure_mono hLm hBA).
have [r hr] : exists r, Leb B = r%:E.
  exists (fine (Leb B)); rewrite fineK // ge0_fin_numE //.
  exact: (le_lt_trans hB1 (ltry _)).
move: hsum; rewrite hr cubical_unit_cube_measure sumEFin=> /eqP.
rewrite eqe big_const_seq count_predT -cardE federer_4_2_6_cube_chamber_count.
rewrite iter_addr_0 natrXE -[r *+ _]mulr_natr natrM=> /eqP h.
congr (_%:E).
have h2 : (2 ^ n)%N%:R != 0 :> R by rewrite pnatr_eq0 expn_eq0.
have hf : (n`!)%:R != 0 :> R by rewrite pnatr_eq0 -lt0n fact_gt0.
apply: (mulIf hf); rewrite mulVf //; apply: (mulIf h2).
by rewrite mul1r -mulrA (mulrC (n`!)%:R) -h.
Qed.

End CubicalChamberMeasure.
