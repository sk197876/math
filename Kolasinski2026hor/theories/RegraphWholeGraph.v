(** MK2, Remark 5.2. Apply Corollary 3.17 with infinite radius
    and curvature bound s^-1 to the whole graph. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal ereal lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanHomOperator
  HomSpaceTopology NormDifferentialUP NormRegularity NormDifferentialLipschitzBound
  RelativeClassUP.
From Federer1959 Require Import ReachDefinition.
From MK2 Require Import ReachOfGraph ReachGraphCharts ReachClosedGraphJets ReachGraphDomain.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphWholeGraph.
Variables (R : realType) (m k : nat).
Local Notation Y := (R_n R m).
Local Notation Z := (R_n R k).
Local Notation J := (Hom Y Z).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hC := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hB).
Local Notation NZ := (inner_norm hC).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation hNZ := (inner_norm_real_norm hC).
Local Notation OJ := (@euclidean_operator_norm R m k).
Local Notation hOJ := (@euclidean_operator_norm_is_norm R m k).

Theorem mk2_5_2_whole_graph_reach (f : Y -> Z) (D : Y -> J) (K : Y -> Hom Y J) (gamma s : R) :
  0<gamma<1 -> 0<s -> norm_class hNY hNZ setT f 2%N ->
  (forall z, has_norm_differential NY NZ setT f z (D z)) ->
  (forall z, has_norm_differential NY OJ setT D z (K z)) ->
  (forall u v, NZ (f u-f v)<=gamma*NY (u-v)) ->
  (forall u v, OJ (D u-D v)<=s^-1*NY (u-v)) ->
  (ereal_sup (@mk2_closed_graph_curvature_values R m k setT f)<=(s^-1)%:E)%E /\
  (s%:E <= federer1959_reach ((@mk2_graph_inclusion R m k f) @` setT))%E.
Proof.
move=> hGamma hs hC2 hD hK hLip hLipD.
pose A := @mk2_graph_closed_base R m (0:Y) +oo%E.
have hA : A = setT.
  apply/seteqP; split=> z _; first exact I.
  by change (is_true ((NY (z-0))%:E <= +oo)%E); rewrite leey.
have hRel : @norm_class_relative R Y Z NY NZ hNY hNZ A A f 2%N.
  rewrite hA; move=> u _; by exists setT,f; split=> //; split.
have hR : ((0 : \bar R) < +oo)%E by rewrite ltry.
have hS : 0<s^-1 by rewrite invr_gt0.
have hBounds z L B : A z -> @mk2_closed_graph_jet R m k A f z L B ->
    (forall u, NZ (L u)<=gamma*NY u) /\ (forall u v, NZ (B u v)<=s^-1*(NY u*NY v)).
  move=> hz [U [G [E [H [hUz [hExt [hL hB']]]]]]].
  have [hDE hHK] := @mk2_graph_extension_derivatives_agree R m k A setT U f G D E K H z
    (ltac:(by rewrite hA)) I hUz (fun y _=>hD y) (fun y _=>hK y) hExt.
  rewrite -hL -hB' -hDE -hHK; split.
  - exact: (@norm_differential_global_lipschitz_bound R Y Z NY NZ hNY hNZ f z (D z) gamma (hD z) hLip).
  - move=> u v.
    have hKu := @norm_differential_global_lipschitz_bound R Y J NY OJ hNY hOJ D z (K z) s^-1
      (hK z) hLipD u.
    have hKv := @hom_operator_norm_bound R Y Z _ _ hB hC m _ (@coordinate_basisP R m) (K z u) v.
    rewrite mulrA; exact: le_trans hKv (ler_wpM2r (inner_norm_nonnegative hB v) hKu).
have [hCurv [_ hReach]] := @mk2_3_17_reach_of_graph R m k 0 +oo%E f gamma s^-1
  hR hRel hGamma hS hBounds.
rewrite -hA; split; first exact hCurv.
by move: (hReach erefl); rewrite invrK.
Qed.
End RegraphWholeGraph.
