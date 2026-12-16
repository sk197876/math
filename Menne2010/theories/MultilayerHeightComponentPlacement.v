(** Menne (2010), proof of Lemma 3.12(1)–(2), pp. 387–388.
    After normalising the outer radius, put the components along a
    normal line. All original centres have the same tangent coordinate,
    so this placement keeps the tangent coordinate common to all centres. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness RealNormUP.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultilayerBallComponents MultilayerRelocation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightComponentPlacement.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variables (F : {fset X}) (T : projection_grassmann R n k).
Local Notation P := (set_val T : Hom E E).
Local Notation root := (@menne_unit_ball_root R X F).

Theorem menne_3_12_parallel_component_placement (Q : nat) :
  (k < n)%N -> (#|`F| <= Q)%N -> (forall x y, x \in F -> y \in F -> P (y-x) = 0) ->
  let D := 2*Q%:R in
  let L := 2+2*D in
  exists shift : F -> E,
    let b (i : F) : X := val i+shift (root i) in
    [ /\ (forall i, N (b i) <= D+L*Q%:R), (forall i, P (b i) = 0) &
      forall i j, root i <> root j -> 2 <= mdist (b i) (b j) ].
Proof.
move=> codimension card_F fixed D L.
have [v [unit_v normal_v]] := @menne_multilayer_unit_normal R n k T codimension.
pose rank (i : F) : nat := val (enum_rank i).
pose label (i : F) : R := (rank i)%:R.
have label_range i : 0 <= label i <= Q%:R.
  have size_i : (rank i < #|`F|)%N by rewrite cardfE; exact: ltn_ord.
  by rewrite /label ler0n ler_nat (leq_trans (ltnW size_i) card_F).
have rank_injective : injective rank.
  by move=> i j equal; apply: enum_rank_inj; exact: val_inj equal.
have label_gap i j : i <> j -> 1 <= `|label j-label i|.
  move=> different.
  have gap a b : (rank a < rank b)%N -> 1 <= label b-label a.
    move=> order.
    change (is_true (((1%N)%:R : R) <= (rank b)%:R-(rank a)%:R)).
    by rewrite lerBrDl -natrD ler_nat addn1.
  have rank_diff : rank i != rank j by apply/eqP=> equal; apply: different; exact: rank_injective equal.
  case: (ltnP (rank i) (rank j))=> order.
  - by rewrite ger0_norm; [exact: gap order | rewrite subr_ge0 /label ler_nat ltnW].
  - have greater : (rank j < rank i)%N by rewrite ltn_neqAle eq_sym rank_diff order.
    by rewrite distrC ger0_norm; [exact: gap greater | rewrite subr_ge0 /label ler_nat ltnW].
have D0 : 0 <= D by rewrite /D mulr_ge0 ?ler0n.
have L0 : 0 <= L by rewrite /L addr_ge0 ?mulr_ge0 ?ler0n.
pose shift (i : F) := (L*label i)*:v-val i.
pose b (i : F) : X := val i+shift (root i).
pose r (i : F) : E := val i-val (root i).
have coordinate i : (b i : E) = r i+(L*label (root i))*:v.
  by rewrite /b /shift /r addrA addrAC.
have radius i : N (r i) <= D.
  rewrite /r -inner_metric_distanceE metric_sym.
  apply: le_trans (@menne_3_6_unit_ball_root_radius R X F i) _.
  by rewrite /D ler_pM2l ?ltr0n // ler_nat.
have norm_laws := (inner_norm_real_norm IP).1.
exists shift; split.
- move=> i; change (is_true (N (b i) <= D+L*Q%:R)); rewrite coordinate.
  have [small big] := andP (label_range (root i)).
  have axis : N ((L*label (root i))*:v) = L*label (root i).
    by rewrite inner_normZ unit_v mulr1 ger0_norm ?mulr_ge0.
  apply: le_trans (real_seminorm_triangle norm_laws _ _) _.
  by rewrite axis; exact: lerD (radius i) (@ler_wpM2l R L L0 _ _ big).
- move=> i; change (P (b i) = 0).
  have zero_axis t : P (t*:v) = 0.
    rewrite -(hom_as_linearE P (t*:v)) linearZ (hom_as_linearE P v) normal_v.
    exact: (@scaler0 R [the lmodType R of E] t).
  have add u w : P (u+w) = P u+P w by rewrite -(hom_as_linearE P) linearD !hom_as_linearE.
  rewrite coordinate add zero_axis addr0.
  exact: (fixed (val (root i)) (val i) (valP (root i)) (valP i)).
- move=> i j different; change (is_true (2 <= mdist (b i) (b j))).
  pose axis := (L*(label (root j)-label (root i)))*:v.
  have difference : (b j-b i : E) = r j-r i+axis.
    by rewrite !coordinate opprD addrACA -scalerBl -mulrBr.
  have axis_lower : L <= N axis.
    rewrite /axis inner_normZ unit_v mulr1 normrM (ger0_norm L0).
    by move: (@ler_wpM2l R L L0 _ _ (label_gap (root i) (root j) different)); rewrite mulr1.
  have error : N (r j-r i) <= 2*D.
    have bound := real_seminorm_triangle norm_laws (r j) (-r i).
    rewrite inner_normN in bound.
    have twice : D+D = 2*D by ring.
    apply: le_trans bound _.
    by rewrite -twice; exact: lerD (radius j) (radius i).
  have triangle := real_seminorm_triangle norm_laws (b j-b i) (-(r j-r i)).
  have axis_eq : (b j-b i)-(r j-r i) = axis by rewrite difference addrAC subrr add0r.
  rewrite axis_eq inner_normN in triangle.
  have below := le_trans axis_lower (le_trans triangle (lerD (lexx _) error)).
  by rewrite metric_sym inner_metric_distanceE; move: below; rewrite /L lerD2r.
Qed.

End MultilayerHeightComponentPlacement.
