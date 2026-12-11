(** Federer (1969), 4.2.28, p. 434. Assemble finitely many
    regular-block comparisons and apply 4.1.21 to their
    Hausdorff-null remainder. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  HilbertFormCompactness CurrentSpaces CurrentContraction
  CurrentSupportExtensionality CurrentSupportLinearUnion
  FlatCurrentsUP FlatCurrentUnion HausdorffMeasure
  AnalyticChainLocalSupportNull.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticLocalComparison.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space hB).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW m).
Local Notation spt := (@current_support R h2 n W hW m).
Local Notation Local := (@is_locally_flat_current R h2 n m W hW).
Local Notation supportSum c S T x :=
  (@current_support_linear_union R h2 n m W hW c S T x).
Local Notation flatSum :=
  (@locally_flat_current_linear_combination R h2 n m W hW).

(** Source for [analytic_chain_local_sum_absent]:
    the finite regular block sum in Federer 4.2.28, p. 434
    has no support off the union of the retained supports. *)
Lemma analytic_chain_local_sum_absent (I : finType) (D : pred I)
    (a : I -> R) (Q : I -> CT) x :
  (forall i, D i -> ~ spt (Q i) x) ->
  ~ spt (\sum_(i | D i) a i *: Q i) x.
Proof.
have h0 : ~ spt (0 : CT) x.
  have e := (@current_empty_support_iff_zero R h2 n m W hW (0 : CT)).2
    (erefl 0).
  exact: e x.
move=> hQ; apply: (big_ind (fun Q : CT => ~ spt Q x))=> //.
- move=> S T hS hT hs.
  have h := supportSum 1 S T x.
  rewrite scale1r in h.
  case: (h hs); [exact: hS | exact: hT].
move=> i hi hs.
have h := supportSum (a i) (Q i) 0 x.
rewrite addr0 in h.
case: (h hs); [exact: hQ i hi | exact: h0].
Qed.

(** Source for [analytic_chain_local_comparison]:
    the difference on the left of the local identity in
    Federer 4.2.28, p. 434 vanishes on the smaller ball,
    since the regular block comparisons leave only a
    Hausdorff-null exceptional set there. *)
Theorem analytic_chain_local_comparison (I : finType) (A L : set X)
    (C : I -> set X) (T : CT) (P : I -> CT) (k : I -> int) :
  (0 < m <= n)%N -> @open XT A -> A `<=` W ->
  @hausdorff_measure R IT m L = 0%E -> Local T ->
  (forall i, Local (P i)) ->
  (forall i j x, A x -> C i x -> C j x -> i = j) ->
  (spt T `&` A) `<=` (L `|` (\bigcup_i C i)) ->
  (forall i, spt (P i) `&` (A `\` L) `<=` C i) ->
  (forall i, spt (T - (k i)%:~R *: P i) `<=` W `\` C i) ->
  spt (T - \sum_i (k i)%:~R *: P i) `<=` (W `\` A).
Proof.
move=> hmn hA hAW hNull hT hP hDisjoint hCover hSupport hCompare.
have hZero : Local (0 : CT).
  rewrite /is_locally_flat_current=> gamma.
  rewrite linear0; exact: (@flat_current_zero R h2 n m W hW).
pose a i := ((k i)%:~R : R).
pose Q := \sum_i a i *: P i.
have hQ : Local Q.
  rewrite /Q; apply: big_ind=> //.
  - move=> S S' hS hS'; have h := flatSum 1 hS hS'.
    by rewrite scale1r in h.
  move=> i _; have h := flatSum (a i) (hP i) hZero.
  by rewrite addr0 in h.
have hDiff : Local (T - Q).
  have h := flatSum (-1) hQ hT; by rewrite scaleN1r addrC in h.
apply: (@analytic_chain_local_support_hausdorff_null R h2 n m W hW
  (T-Q) A L hmn hDiff hA hAW _ hNull) => x [hx hxA].
apply: contrapT => hnL.
case: (pselect (exists i, C i x))=> [[i hi] | hnC].
- pose Q' := \sum_(j | j != i) a j *: P j.
  have hNoQ' : ~ spt Q' x.
    apply: analytic_chain_local_sum_absent => j hj hPj.
    apply: (negP hj); apply/eqP.
    exact: hDisjoint j i x hxA (@hSupport j x (conj hPj (conj hxA hnL))) hi.
  have hNoDiff : ~ spt (T - a i *: P i) x.
    by move=> h; exact: (@hCompare i x h).2 hi.
  have e : T - Q = (-1) *: Q' + (T - a i *: P i).
    rewrite /Q (bigD1 i) //= scaleN1r opprD addrA.
    by rewrite [RHS]addrC.
  rewrite e in hx.
  have [h | h] := supportSum (-1) Q' (T - a i *: P i) x hx.
  + exact: hNoQ' h.
  exact: hNoDiff h.
have hNoQ : ~ spt Q x.
  apply: analytic_chain_local_sum_absent=> i _ hi.
  apply: hnC; exists i; exact: (@hSupport i x (conj hi (conj hxA hnL))).
have hNoT : ~ spt T x.
  move=> h; have [hL | [i _ hi]] := @hCover x (conj h hxA).
  - exact: hnL hL.
  apply: hnC; by exists i.
have e : T-Q = (-1) *: Q + T by rewrite scaleN1r addrC.
rewrite e in hx.
have [h | h] := supportSum (-1) Q T x hx.
- exact: hNoQ h.
exact: hNoT h.
Qed.
End AnalyticLocalComparison.
