(** MK2, Lemma 9.13, eq:dc:reach in orthogonal block coordinates.
    Apply Corollary 3.17 with infinite radius. The curvature
    of the whole graph is the supremum of its second form norms. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormDifferentialUP NormRegularity
  EuclideanHomOperator RelativeClassUP.
From Federer1959 Require Import ReachDefinition.
From MK2 Require Import ReachOfGraph ReachGraphDomain ReachGraphCharts
  ReachClosedGraphJets ReachGraphCurvature HeightCurvatureBound HeightCurvatureSecondForm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonReach.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation J := (Hom (E k) (E l)).
Local Notation NJ := (@euclidean_operator_norm R k l).
Local Notation Iota := (@mk2_graph_inclusion R k l).
Variables (f : E k -> E l) (D : E k -> J) (K : E k -> Hom (E k) J) (s : R).
Local Notation M := (Iota f @` setT).
Local Notation Delta := ((16*s)^-1).

Theorem mk2_9_13_comparison_reach_block :
  0 < s -> norm_class (hN k) (hN l) setT f 2%N ->
  (forall z, has_norm_differential (N k) (N l) setT f z (D z)) ->
  (forall z, has_norm_differential (N k) NJ setT D z (K z)) ->
  (forall z u, N l (D z u) <= (1/16)*N k u) ->
  (forall z u w, N l (K z u w) <= Delta*(N k u*N k w)) ->
  ((16*s)%:E <= federer1959_reach M)%E /\
  (@mk2_height_curvature_bound R (k+l) k M <= Delta%:E)%E.
Proof.
move=> s0 smooth diff diff_D slope curvature.
have delta0 : 0 < Delta by rewrite invr_gt0 mulr_gt0 ?ltr0n.
have slope_interval : (0 < (1/16:R) < 1).
  by apply/andP; split; [rewrite divr_gt0 ?ltr0n|rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n].
pose A := @mk2_graph_closed_base R k (0:E k) +oo%E.
have full_A : A = setT.
  apply/seteqP; split=> // z _.
  by change (is_true ((N k (z-0))%:E <= +oo)%E); rewrite leey.
have relative : @norm_class_relative R (E k) (E l) (N k) (N l) (hN k) (hN l) A A f 2%N.
  rewrite full_A; move=> u _; by exists setT,f; split=> //; split.
have jet_bound z d B : A z -> mk2_closed_graph_jet A f z d B ->
    (forall u, N l (d u) <= (1/16)*N k u) /\
    (forall u w, N l (B u w) <= Delta*(N k u*N k w)).
  move=> _ [U [g [E' [L [Uz [ext [d_eq B_eq]]]]]]].
  have [d_agree B_agree] := @mk2_graph_extension_derivatives_agree R k l A setT U
    f g D E' K L z (ltac:(by rewrite full_A)) I Uz (fun y _ => diff y) (fun y _ => diff_D y) ext.
  by rewrite -d_eq -B_eq -d_agree -B_agree; split.
have [_ [_ reach]] := @mk2_3_17_reach_of_graph R k l 0 +oo%E f (1/16) Delta
  (ltry (0:R)) relative slope_interval delta0 jet_bound.
have submanifold := @mk2_graph_submanifold R k l setT f 2%N smooth.
split.
- by move: (reach erefl); rewrite -/A full_A invrK.
- rewrite (@mk2_4_2_curvature_second_form R (k+l) k M submanifold).
  apply: ge_ereal_sup=> c [->|[x [b [[z _ <-] [form ->]]]]].
  + by rewrite lee_fin ltW.
  + apply: (@mk2_graph_second_fundamental_norm R k l setT f D z (K z) b Delta
      submanifold I (fun y _ => diff y) (diff_D z) form (ltW delta0))=> u w.
    by rewrite (mulrC (N k u) (N k w)); exact: curvature.
Qed.

End DecayComparisonReach.
