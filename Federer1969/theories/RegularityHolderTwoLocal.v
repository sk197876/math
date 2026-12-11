(** Federer (1969), 5.2.15, p. 555 and p. 557: the conclusion (7) for
    q = 2 follows from its local form. If f is of class 1 on the open
    set U and, near each point b of U, each partial derivative D_i f
    is of class 1 on a ball U(b, r) with a Hölder bound for its
    differential there, then f is of class 2 on U and D^2 f satisfies
    Hölder conditions on the compact subsets of U. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityLocal NormRegularityOperations
  NormHigherDifferentialUP ContinuousMultilinearUP
  ContinuousMultilinearSealed InnerMetric RealPower HolderConstant
  NormBoundedLinearTopology
  HolderConstantCalculus CurrentMapDifferential CoveringFamilyUP
  EllipticInwardBalls HolderLocalCompact RegularityStatement
  RegularityJetPartials RegularityJetRecursion RegularityJetZero
  DifferenceQuotientBasics RegularityVectorWeakLimit CoordinateProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityHolderTwoLocal.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation Dp := (regularity_partial hY).

(** Source for [regularity_coordinate_basis_norm]: the vectors e_i
    of the standard basis have norm 1, Federer 1.7.1, p. 28. *)
Lemma regularity_coordinate_basis_norm (i : 'I_m) : NX (e i) = 1.
Proof.
apply: (inner_norm_value _ ler01).
rewrite euclidean_inner_basis.
by rewrite /coordinate_basis ffunE eqxx expr1n.
Qed.

(** Source for [regularity_differential_agree_value]: Federer 3.1.1,
    p. 209, the differential relative to an open set W of a map of
    class 1 depends only on its values on W. *)
Lemma regularity_differential_agree_value (W : set X) (g g' : X -> Y) x :
  norm_class GX GY W g 1%N -> (forall y, W y -> g y = g' y) -> W x ->
  D W g' x = D W g x.
Proof.
move=> hg hgg hx; apply: current_map_differential_unique.
apply: (regularity_differential_agree GX hgg).
exact: (norm_class_one_differential
  (current_map_differential_class_one_field hg) hx).
Qed.

(** Source for [regularity_holder_jet_two_local]: Federer 5.2.15,
    p. 555 (the reduction to U(b, rho)) and p. 557 (the case q = 2 of
    (7)). *)
Theorem regularity_holder_jet_two_local (Uo : set X) (f : X -> Y)
    (delta : R) :
  0 < delta -> @open NT Uo -> norm_class GX GY Uo f 1%N ->
  (forall (i : 'I_m) (b : T), Uo b -> exists r beta : R,
    0 < r /\ U b r `<=` Uo /\
    norm_class GX GY (U b r) (fun x => D Uo f x (e i)) 1%N /\
    is_holder_bound (U b r)
      (D (U b r) (fun x => D Uo f x (e i)) : T -> TH) delta beta) ->
  is_holder_jet_class hY Uo f 2 delta.
Proof.
move=> hd hU hf hloc.
have hInt y : Uo y -> norm_domain_interior NX Uo y.
  move=> hy; apply: (norm_domain_interior_neighbourhood GX Uo y).2.
  exact: open_nbhs_nbhs (conj hU hy).
pose w i x := D Uo f x (e i).
have hw1 i : norm_class GX GY Uo (w i) 1%N.
  apply: norm_class_local_representatives=> a ha.
  have [r [beta [hr [hsub [hcl _]]]]] := hloc i a ha.
  exists (U a r), (w i); split.
    by rewrite /metric_open_ball /= mdistxx.
  by split=> //; split.
have hDp1 i x : Uo x -> Dp Uo f [:: i] x = w i x.
  by move=> hx; exact: (regularity_partial_first_euclidean (k := 1%N)).
have hDpc i : norm_class GX GY Uo (Dp Uo f [:: i]) 1%N.
  apply: (norm_class_domain_agreement (f := w i))=> // x hx.
  by rewrite hDp1.
have hf2 : norm_class GX GY Uo f 2 := regularity_class_succ hf hDpc.
apply: (regularity_holder_jet_class_partials (j := 2)) => // s hs K hK hKU.
case: s hs=> [|l [|i [|? ?]]] //= _.
have hval x : Uo x -> Dp Uo f [:: l; i] x = D Uo (w i) x (e l).
  move=> hx.
  rewrite (regularity_partial_cons (s := [:: i])) //.
  rewrite (regularity_partial_first_euclidean (k := 1%N)) //.
  by rewrite (regularity_differential_agree_value (hDpc i) (hDp1 i)).
rewrite (holder_constant_agree (S := K)
  (g := (fun x => D Uo (w i) x (e l)) : T -> TY)); last first.
  by move=> x hx; exact: hval x (hKU x hx).
apply: (@holder_constant_compact_local R T TY Uo _ delta hd _ K hK hKU).
move=> b hb.
have [r [beta [hr [hsub [_ [hbeta0 hbeta]]]]]] := hloc i b hb.
exists r; split=> //.
apply: le_lt_trans (_ : (_ <= beta%:E)%E) (ltry _).
apply: holder_constant_least_finite; split=> // x y hx hy.
have hrx z : U b r z -> D Uo (w i) z = D (U b r) (w i) z.
  move=> hz; apply: esym; apply: current_map_differential_open_subset.
  - exact: hw1.
  - exact: hsub.
  - exact: elliptic_euclidean_ball_interior.
rewrite !inner_metric_distanceE (hrx x hx) (hrx y hy).
apply: le_trans (hbeta x y hx hy); rewrite inner_metric_distanceE.
rewrite -regularity_hom_subE.
apply: le_trans (hilbert_hom_apply_bound _ _) _.
by rewrite regularity_coordinate_basis_norm mulr1.
Qed.
End RegularityHolderTwoLocal.
