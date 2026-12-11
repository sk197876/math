(** Federer (1969), 4.2.28, p. 434. Assemble the finite
    component families from the regular strata on the
    smaller ball and discard the null remainder. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP
  HilbertFormCompactness CurrentSpaces CurrentBoundary
  IntegralCurrentClassesUP IntegralCurrentLocalClasses
  FunctionalAnalyticSubmanifoldUP HausdorffMeasure
  AnalyticChainCompactBlockUP AnalyticChainLocalRegularBlocks
  AnalyticChainLocalComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticStratumAssembly.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := (j.+1).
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
Local Notation sptB T := (@current_support R h2 n W hW j
  (@current_boundary R h2 n j W hW T)).
Local Notation Rect := (@is_rectifiable_current R h2 n W hW m).
Local Notation Block := (@is_analytic_compact_block R h2 n m W hW).
Variables (U L : set X) (a : X) (r : R).
Local Notation A := ([set x : X | NX (x - a) < r]).
Local Notation K := ([set x : X | NX (x - a) <= r]).
Variable T : CT.
Variable J : finType.
Variables S O : J -> set X.

(** Source for [analytic_chain_local_stratum_assembly]:
    the local block sum in Federer 4.2.28, p. 434, assuming
    the open regular carriers supplied by 3.4.8(11). *)
Theorem analytic_chain_local_stratum_assembly :
  (m <= n)%N -> U `<=` W -> 0 < r -> @open XT A -> K `<=` U ->
  @hausdorff_measure R IT m L = 0%E ->
  (spt T `&` A) `<=` (L `|` (\bigcup_j S j)) ->
  (forall i j x, S i x -> S j x -> i = j) ->
  (forall i, @is_functional_analytic_submanifold R n m U (S i) /\
    @open XT (O i) /\ S i `<=` O i /\ (spt T `&` O i) `<=` S i /\
    sptB T `<=` W `\` S i /\
    (@closure XT (S i) `&` (A `\` L)) `<=` S i) ->
  @is_locally_integral_flat_current R h2 n W hW m T ->
  exists (I : finType) (P : I -> CT) (k : I -> int),
    (forall i, Block (P i) /\ Rect (P i)) /\
    spt (T - \sum_i (k i)%:~R *: P i) `<=` W `\` A.
Proof.
move=> hmn hUW hr hA hKU hNull hCover hDisjoint hStrata hT.
pose Pack := {I : finType & (I -> set X) * (I -> CT) * (I -> int)}%type.
pose getI (p : Pack) := projT1 p.
pose getC (p : Pack) := (projT2 p).1.1.
pose getP (p : Pack) := (projT2 p).1.2.
pose getK (p : Pack) := (projT2 p).2.
have hFamily j0 : exists p : Pack,
    let C := getC p in
    let P := getP p in
    let k := getK p in
    (forall i i' x, C i x -> C i' x -> i = i') /\
    (S j0 `&` A) = (\bigcup_(i : getI p) C i) /\
    (forall i, Block (P i) /\ Rect (P i) /\
      spt (P i) `<=` @closure XT (C i) /\
      ((S j0 `&` A) `&` @closure XT (C i)) `<=` C i /\
      spt (T - (k i)%:~R *: P i) `<=` W `\` C i).
  have [hS [hO [hSO [hSup [hBd hCl]]]]] := hStrata j0.
  have [I [C [P [k hLaw]]]] :=
    @analytic_chain_local_regular_blocks R h2 n j W hW U (S j0) (O j0)
      a r T hS hUW hr hA hKU hO hSO hSup hBd hT.
  exists (existT _ I ((C, P), k)); exact hLaw.
have [p hp] := choice hFamily.
pose I := [the finType of {i : J & getI (p i)}].
pose mk i (w : getI (p i)) : I := existT _ i w.
pose C (i : I) := getC (p (tag i)) (tagged i).
pose P (i : I) := getP (p (tag i)) (tagged i).
pose k (i : I) := getK (p (tag i)) (tagged i).
have hSmallC (i : I) : C i `<=` S (tag i) `&` A.
  move=> x hx; rewrite (hp (tag i)).2.1.
  by exists (tagged i).
have hCAW : A `<=` W.
  move=> x hx; exact: (@hUW x (@hKU x (ltW hx))).
have hPiece (i : I) := (hp (tag i)).2.2 (tagged i).
exists I, P, k; split.
- by move=> i; split; [exact: (hPiece i).1 | exact: (hPiece i).2.1].
apply: (@analytic_chain_local_comparison R h2 n m W hW I A L C T P k
  _ hA hCAW hNull).
- by apply/andP; split.
- exact: locally_integral_flat_current_is_locally_flat hT.
- move=> i.
  exact: locally_integral_flat_current_is_locally_flat
    (locally_rectifiable_current_is_integral_flat
      (global_rectifiable_current_is_local (hPiece i).2.1)).
- move=> [i u] [i' v] x _ hU hV.
  have e : i = i' := hDisjoint i i' x
    (@hSmallC (mk i u) x hU).1 (@hSmallC (mk i' v) x hV).1.
  subst i'; have eUV := (hp i).1 u v x hU hV.
  by subst v.
- move=> x [hxT hxA]; have [hxL | [i _ hSi]] := @hCover x (conj hxT hxA).
  + by left.
  right.
  have hx : (S i `&` A) x := conj hSi hxA.
  rewrite (hp i).2.1 in hx.
  have [v _ hv] := hx.
  by exists (mk i v).
- move=> i x [hxP [hxA hxNL]].
  have hxC := (hPiece i).2.2.1 x hxP.
  have hxS : @closure XT (S (tag i)) x.
    apply: (@closureS XT _ _ _ x hxC) => y hy.
    exact: (@hSmallC i y hy).1.
  have hxSi := (hStrata (tag i)).2.2.2.2.2 x
    (conj hxS (conj hxA hxNL)).
  exact: (hPiece i).2.2.2.1 x (conj (conj hxSi hxA) hxC).
move=> i; exact: (hPiece i).2.2.2.2.
Qed.
End AnalyticStratumAssembly.
