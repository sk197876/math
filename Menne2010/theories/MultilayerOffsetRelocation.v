(** Menne (2010), proof of Lemma 3.11, p. 384. Translate each
    unit-ball component and all its offset centres by the same
    vector. Ordering the components along a normal line preserves
    both transverse inequalities. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom RealNormUP HilbertFormCompactness.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardProjectionGapDecomposition.
From Menne2010 Require Import MultilayerBallComponents MultilayerRelocation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOffsetRelocation.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variables (F : {fset X}) (T : projection_grassmann R n k) (s : R).
Local Notation root := (@menne_unit_ball_root R X F).
Local Notation P := (set_val T : Hom E E).

Theorem menne_3_11_bounded_offset_relocation (Q : nat) :
  (k < n)%N -> 0 < s -> (#|` F | <= Q)%N ->
  let D := 2*Q%:R+1 in
  let L := 2+2*D+2*D/s in
  exists shift : F -> E,
    (forall i j : F, root i <> root j -> 2 <= N ((val j+shift (root j))-(val i+shift (root i)))) /\
    forall a : F -> E,
      (forall i, N (a i-val i) <= 1) ->
      (forall i j, N (P (a j-a i)) <= s*N (a j-a i)) ->
      let b i := a i+shift (root i) in
      (forall i, N (b i) <= D+L*Q%:R) /\
      (forall i j, N (P (b j-b i)) <= s*N (b j-b i)).
Proof.
move=> codimension s0 cardinal D L.
have [v [unit_v normal_v]] := @menne_multilayer_unit_normal R n k T codimension.
pose rank (i : F) : nat := val (enum_rank i).
pose label (i : F) : R := (rank i)%:R.
have label_bound i : 0 <= label i <= Q%:R.
  have rank_bound : (rank i < #|`F|)%N by rewrite cardfE; exact: ltn_ord.
  by rewrite /label ler0n ler_nat (leq_trans (ltnW rank_bound) cardinal).
have label_gap i j : i <> j -> 1 <= `|label j-label i|.
  move=> different.
  have rank_diff : rank i != rank j.
    by apply/eqP=> equal; apply: different; apply: enum_rank_inj; exact: val_inj equal.
  have ordered_gap a b : (rank a < rank b)%N -> 1 <= label b-label a.
    move=> order.
    change (is_true (((1%N)%:R : R) <= (rank b)%:R - (rank a)%:R)).
    by rewrite lerBrDl -natrD ler_nat addn1.
  case: (ltnP (rank i) (rank j))=> order.
  - by rewrite ger0_norm; [exact: ordered_gap | rewrite subr_ge0 /label ler_nat ltnW].
  - have greater : (rank j < rank i)%N by rewrite ltn_neqAle eq_sym rank_diff order.
    by rewrite distrC ger0_norm; [exact: ordered_gap | rewrite subr_ge0 /label ler_nat ltnW].
have D0 : 0 <= D by rewrite /D addr_ge0 ?mulr_ge0 ?ler0n.
have ratio0 : 0 <= 2*D/s := divr_ge0 (mulr_ge0 (ler0n R 2) D0) (ltW s0).
have L0 : 0 < L by rewrite /L; lra.
have original_bound i : N (val i-val (root i)) <= 2*Q%:R.
  rewrite -inner_metric_distanceE metric_sym.
  apply: le_trans (@menne_3_6_unit_ball_root_radius R X F i) _.
  by rewrite ler_pM2l ?ltr0n // ler_nat.
pose shift (i : F) := (L*label i)*:v-val i.
pose b (a : F -> E) i := a i+shift (root i).
pose residual (a : F -> E) i := a i-val (root i).
have coordinate a i : b a i = residual a i+(L*label (root i))*:v.
  by rewrite /b /shift /residual addrA addrAC.
have subtraction a i j : b a j-b a i =
    residual a j-residual a i+(L*(label (root j)-label (root i)))*:v.
  by rewrite !coordinate opprD addrACA -scalerBl -mulrBr.
have norm_laws := (inner_norm_real_norm IP).1.
have residual_bound a (close : forall i, N (a i-val i) <= 1) i : N (residual a i) <= D.
  have decompose : residual a i = (a i-val i)+(val i-val (root i)).
    by rewrite /residual addrA subrK.
  rewrite decompose; apply: le_trans (real_seminorm_triangle norm_laws _ _) _.
  rewrite /D [leRHS]addrC; exact: (lerD (close i) (original_bound i)).
have pair_bound a (close : forall i, N (a i-val i) <= 1) i j :
    N (residual a j-residual a i) <= 2*D.
  have triangle := real_seminorm_triangle norm_laws (residual a j) (-residual a i).
  rewrite inner_normN in triangle.
  apply: le_trans triangle _.
  have twice : D+D = 2*D by ring.
  have sum_bound : N (residual a j)+N (residual a i) <= D+D :=
    lerD (@residual_bound a close j) (@residual_bound a close i).
  by move: sum_bound; rewrite twice.
have far a (close : forall i, N (a i-val i) <= 1) i j :
    root i <> root j -> 2+2*D/s <= N (b a j-b a i).
  move=> different.
  pose axis := (L*(label (root j)-label (root i)))*:v.
  have axis_large : L <= N axis.
    rewrite /axis inner_normZ unit_v mulr1 normrM (ger0_norm (ltW L0)).
    by move: (@ler_wpM2l R L (ltW L0) _ _ (label_gap (root i) (root j) different)); rewrite mulr1.
  have triangle := real_seminorm_triangle norm_laws (b a j-b a i) (-(residual a j-residual a i)).
  have axis_eq : (b a j-b a i)-(residual a j-residual a i) = axis.
    by rewrite subtraction /axis addrAC subrr add0r.
  rewrite axis_eq inner_normN in triangle.
  have estimate := le_trans axis_large (le_trans triangle (lerD (lexx _) (pair_bound a close i j))).
  have identity_L : L-2*D = 2+2*D/s by rewrite /L; ring.
  by rewrite -identity_L lerBlDr.
exists shift; split.
- move=> i j different.
  have close (h : F) : N (val h-val h) <= 1 by rewrite subrr inner_norm0 ler01.
  apply: le_trans _ (far (fun h : F => val h) close i j different).
  by rewrite lerDl.
- move=> a close slope.
  change ((forall i, N (b a i) <= D+L*Q%:R) /\
    (forall i j, N (P (b a j-b a i)) <= s*N (b a j-b a i))).
  split.
  + move=> i; rewrite coordinate.
    have triangle := real_seminorm_triangle norm_laws (residual a i) ((L*label (root i))*:v).
    have /andP[label0 label_max] := label_bound (root i).
    rewrite inner_normZ unit_v mulr1 (ger0_norm (mulr_ge0 (ltW L0) label0)) in triangle.
    exact: le_trans triangle (lerD (@residual_bound a close i) (@ler_wpM2l R L (ltW L0) _ _ label_max)).
  + move=> i j; case: (pselect (root i = root j))=> [same|different].
    * by rewrite /b same opprD addrACA subrr addr0; exact: slope.
    * have laws := projection_grassmannP T.
      have nonexpand u := (@allard_projector_nonexpansion R n P (orthogonal_projector_idempotent laws)
        (orthogonal_projector_symmetric laws) u).1.
      have proj_add x y : P (x+y) = P x+P y.
        by rewrite -(hom_as_linearE P) linearD !hom_as_linearE.
      have proj_axis t : P (t*:v) = 0.
        rewrite -(hom_as_linearE P (t*:v)) linearZ (hom_as_linearE P v) normal_v.
        exact: (@scaler0 R [the lmodType R of E] t).
      have projection : P (b a j-b a i) = P (residual a j-residual a i).
        by rewrite subtraction proj_add proj_axis addr0.
      have upper : N (P (b a j-b a i)) <= 2*D.
        by rewrite projection; exact: le_trans (nonexpand _) (pair_bound a close i j).
      have scale : 2*D/s <= N (b a j-b a i).
        apply: le_trans _ (far a close i j different).
        by rewrite lerDr.
      apply: le_trans upper _.
      by rewrite [leRHS]mulrC -ler_pdivrMr.
Qed.

End MultilayerOffsetRelocation.
