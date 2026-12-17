(** Federer (1969), 4.3.11, pp. 448–449: the part of the boundary on
    the prescribed level has zero measure in the slice dimension.
    The zero-dimensional slice case uses the rank bound from
    3.1.18, p. 229, on each boundary tangent. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  FiniteCoordinates TangentConeUP EuclideanSubmanifoldUP NormCoordinateSystemUP
  SubmanifoldCoordinateSystems SubmanifoldCoordinateDifferential
  LinearRankUP LinearSurjectiveRank HausdorffMeasure MeasureBasic MeasureAlmostBasic
  SliceTransverseSubmanifoldFibreNull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [slice_transverse_tangent_rank_bound]: the rank on
    a boundary tangent in Federer 4.3.11, p. 448, cannot exceed its
    dimension, by 3.1.18, p. 229, and 3.1.22, pp. 235–236. *)
Lemma slice_transverse_tangent_rank_bound (R : realType) N d n
    (L : set (R_n R N)) (x : R_n R N) (D : Hom (R_n R N) (R_n R n)) :
  @is_euclidean_submanifold R N d 1%N L -> L x ->
  (forall y, exists v, norm_tangent_cone (inner_norm (@euclidean_inner_productP R N))
    L x v /\ D v = y) -> (n <= d)%N.
Proof.
move=> hL hx hD.
have [T [V [phi [psi [hxT hc]]]]] := @submanifold_coordinate_system_exists R N d 1%N L hL x hx.
have [J [_ [_ hTan]]] := @submanifold_coordinate_inverse_differential R N d L T V phi psi hc.
have hxV := norm_coordinate_forward_range hc hxT.
have hBack := @norm_coordinate_base_inverse R (R_n R N) (R_n R d) _ _ _ _
  L T V phi psi 1%N hc x hx hxT.
have hAt := @hTan (phi x) hxV; rewrite hBack in hAt.
apply: (@linear_rank_domain_bound R _ _ (hom_comp D (J (phi x))) d
  (@coordinate_basis R d) (@coordinate_basisP R d) n).
apply: (@linear_rank_from_full_threshold R _ _ n (@coordinate_basis R n)
  (@coordinate_basisP R n)).
apply: (@linear_surjective_rank_at_least R _ _ n (@coordinate_basis R n)
  (@coordinate_basisP R n))=> y.
have [v [hv hValue]] := hD y.
rewrite hAt in hv; have [u _ hU] := hv.
by exists u; rewrite hom_compE hU.
Qed.

Section BoundaryNull.
Variable R : realType.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R N)).
Variable A : set X.
Variables (f : X -> Y) (D : X -> Hom X Y) (z : Y).
Hypothesis hD : is_norm_class_one_field NX NY A f D.
Variable I : finType.
Variables (L : I -> set X) (B : set X).
Hypothesis hL : forall i, @is_euclidean_submanifold R N (n+k).-1 1%N (L i).
Hypotheses (hB : B `<=` (A `&` [set x | f x = z])) (hCover : B `<=` \bigcup_i L i).
Hypothesis hRank : forall i x, (B `&` L i) x -> forall y : Y,
  exists v, norm_tangent_cone NX (L i) x v /\ D x v = y.

(** Source for [slice_transverse_boundary_null]: the zero Hausdorff
    measure assertion at the beginning of p. 449 in Federer 4.3.11,
    with B the boundary subset in the prescribed level. *)
Theorem slice_transverse_boundary_null : (0 < n+k)%N ->
  @hausdorff_measure R IX k B = 0%E.
Proof.
move=> hPos.
have hPart i : @hausdorff_measure R IX k (B `&` L i) = 0%E.
  case: k hL hPos=> [|p] hL' hPos'.
  - have hNil : B `&` L i = set0.
      apply/seteqP; split=> x; last by move=> [].
      move=> hx.
      have hN := @slice_transverse_tangent_rank_bound R N (n+0).-1 n (L i) x (D x)
        (hL' i) hx.2 (@hRank i x hx).
      have hNpos : (0 < n)%N by move: hPos'; rewrite addn0.
      have hStrict : (n.-1 < n)%N by rewrite -{2}(prednK hNpos) ltnSn.
      rewrite addn0 in hN.
      by have h := leq_ltn_trans hN hStrict; rewrite ltnn in h.
    by rewrite hNil (measure_empty (@hausdorff_measure_is_measure R IX 0%N)).
  have hLi : @is_euclidean_submanifold R N (n+p) 1%N (L i).
    by have h := hL' i; rewrite addnS in h.
  have hBi : (B `&` L i) `<=` (L i `&` (A `&` [set x | f x = z])).
    by move=> x hx; split; [exact: hx.2 | exact: hB x hx.1].
  exact: (@slice_transverse_submanifold_fibre_null R N n p A (L i) (B `&` L i) f D z
    hLi hD hBi (@hRank i) p.+1 (ltnSn p)).
pose H := @hausdorff_measure R IX k.
pose hH := @hausdorff_measure_is_measure R IX k.
have hNull := @measure_null_countable_union R X I H hH setT (fun i=>B `&` L i)
  (countableP (@setT I)) (fun i _=>hPart i).
apply: (@measure_null_subset R X H hH _ _ _ hNull)=> x hx.
have [i _ hi] := @hCover x hx; by exists i.
Qed.
End BoundaryNull.
