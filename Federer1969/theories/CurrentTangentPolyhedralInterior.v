(** Federer (1969), 4.3.17(1), p. 457. A compact coordinate
    polyhedral region is locally full off finitely many actual
    hyperplanes. The source exceptional set is Hausdorff null. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals constructive_ereal lra topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormLinearDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  NormFiniteLinearBound NonzeroCovectorAffinePlane
  PolyhedralConvexCellDefinitions HausdorffMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic CurrentTangentPolyhedralCells.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentPolyhedralInterior.
Variable R : realType.
Variable j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation H := (@hausdorff_measure R IT m).

(** Source for [current_tangent_interior_finite_inequalities]:
    A point with interior witnesses in the finitely many half-spaces of a
    convex cell is interior to the cell, supporting 4.3.17(1), p. 457. *)
Lemma current_tangent_interior_finite_inequalities (I : eqType) (l : seq I)
    (a : I -> Hom X R^o) (c : I -> R) (x : X) :
  (forall i, i \in l -> norm_domain_interior NX [set y | a i y <= c i] x) ->
  norm_domain_interior NX [set y | forall i, i \in l -> a i y <= c i] x.
Proof.
elim: l=> [|i l ih] h.
  exists 1; split; first exact: ltr01.
  by move=> y _ k; rewrite in_nil.
have hi' : i \in i :: l by rewrite in_cons eqxx.
have hi := h i hi'.
have hl : norm_domain_interior NX
    [set y | forall k, k \in l -> a k y <= c k] x.
  apply: ih=> k hk; apply: h; by rewrite in_cons hk orbT.
have [r [hr hB]] := norm_domain_intersection_interior hi hl.
exists r; split; first exact hr.
move=> y hy k; rewrite in_cons=> /orP [/eqP ->|hk].
- exact: (hB y hy).1.
exact: (hB y hy).2 k hk.
Qed.

(** Source for [current_tangent_polyhedral_region_interior]:
    The original finite list of linear inequalities of 4.1.32 is strict near
    the source point, except for constant inequalities already satisfied
    everywhere. Each effective equality defines a plane of codimension one.
    This supports Federer 4.3.17(1), pp. 457–458. *)
Theorem current_tangent_polyhedral_region_interior (W : set X) :
  is_compact_polyhedral_region W ->
  measure_almost_everywhere_on H W (norm_domain_interior NX W).
Proof.
move=> [_ [q [a [c hW]]]].
pose E := [set k : 'I_q | a k != 0].
pose N := \bigcup_(k in E) [set x : IT | a k x = c k].
have hH := @hausdorff_measure_is_measure R IT m.
have hCount : countable E := finite_set_countable (@finite_finset _ E).
have hNull : H N = 0%E.
  apply: (measure_null_countable_union hH hCount)=> k hk.
  exact: (@current_tangent_lower_affine_plane_null R m j m _ (ltnSn j)
    (@nonzero_covector_successor_affine_plane R j (a k) (c k) hk)).
apply: (measure_null_subset hH _ hNull)=> x [hx hNot].
apply: contrapT=> hOff; apply: hNot.
have hI k : norm_domain_interior NX [set y | a k y <= c k] x.
  have hxk := (hW x).1 hx k.
  case: (eqVneq (a k) 0)=> [hZ|hNZ].
    exists 1; split; first exact: ltr01.
    by move=> z _; rewrite hZ in hxk *.
  have hStrict : a k x < c k.
    rewrite lt_neqAle hxk andbT; apply/eqP=> heq.
    apply: hOff; by exists k.
  have [C [hC hB]] := @norm_finite_linear_bounded R X R^o NX
    (fun z : R^o => `|z|) hNX (@scalar_absolute_value_norm R) m
    (@coordinate_basis R m) (@coordinate_basisP R m) (a k).
  have hDen : 0 < C+1 by lra.
  exists ((c k - a k x)/(C+1)); split.
  - by rewrite divr_gt0 // subr_gt0.
  move=> z hz.
  change (is_true (a k (x + z) <= c k)); rewrite linearD.
  have hMul : NX z * (C+1) < c k - a k x.
    by move: hz; rewrite ltr_pdivlMr //.
  have hZ := real_seminorm_nonnegative hNX.1 z.
  have hAbs : `|a k z| <= C * NX z := hB z.
  have hNorm : a k z <= `|a k z| := ler_norm _.
  have hLess : C * NX z <= NX z * (C + 1).
    by rewrite mulrDr mulr1 [C * NX z]mulrC lerDl.
  have hLift := le_lt_trans (le_trans hNorm (le_trans hAbs hLess)) hMul.
  apply: ltW; by move: hLift; rewrite ltrBrDl addrC.
have [r [hr hB]] := @current_tangent_interior_finite_inequalities
  [the eqType of 'I_q] (enum 'I_q) a c x (fun k _ => hI k).
exists r; split; first exact hr.
move=> y hy; apply: (hW _).2=> k.
apply: (hB y hy k); by rewrite mem_enum.
Qed.
End CurrentTangentPolyhedralInterior.
