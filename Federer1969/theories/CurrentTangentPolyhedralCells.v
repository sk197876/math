(** Federer (1969), 4.3.17(1), p. 457. At almost every point
    of the support of a positive-degree integral polyhedral
    current, its germ is that of just one weighted cell. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness LipschitzUP AffineSubspaceSpace
  AffinePlaneNonexpandingSection CurrentSpaces CurrentSupportGeometry
  CurrentFiniteSupportUnion SmoothCompactSet PolyhedralCurrentAlgebra
  PolyhedralConvexCellDefinitions PolyhedralCellDecompositionUP
  PolyhedralConvexCellDecomposition HausdorffMeasure HausdorffLipschitzImages
  EuclideanAboveDimensionNull MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic
  CurrentSupportExtensionality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [current_tangent_lower_affine_plane_null]: the
    lower-dimensional overlap in 4.1.32, p. 393, used in the
    polyhedral case of 4.3.17(1), p. 457, is Hausdorff null. *)
Lemma current_tangent_lower_affine_plane_null (R : realType) n j m
    (P : set (R_n R n)) :
  (j < m)%N -> @is_affine_subspace_dim R (R_n R n) j P ->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n))
    m P = 0%E.
Proof.
move=> hj hP.
pose X := inner_metric_space (@euclidean_inner_productP R j).
pose Y := inner_metric_space (@euclidean_inner_productP R n).
pose H := @hausdorff_measure R Y m.
have [f [g [_ [_ [_ [hSurj [hDist _]]]]]]] :=
  @affine_plane_nonexpanding_section_exists R n j P hP.
have hL : @is_metric_lipschitz_bound R X Y setT f 1.
  split; first exact: ler01.
  by move=> x y _ _; rewrite !inner_metric_distanceE hDist mul1r.
have e : (f @` (@setT X)) = P.
  apply/seteqP; split=> y.
  - move=> [x _ hxy]; apply: (hSurj y).1; by exists x.
  move=> hy; have [x hxy] := (hSurj y).2 hy; by exists x.
have hNull := @euclidean_hausdorff_above_dimension_zero R j m setT hj.
have h := @hausdorff_lipschitz_image_bound R X Y f 1 m hL setT.
rewrite e hNull mule0 in h.
apply/eqP; rewrite eq_le; apply/andP; split; first exact h.
exact: (@measure_nonnegative R Y H (@hausdorff_measure_is_measure R Y m) P).
Qed.

Section CurrentTangentPolyhedralCells.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation H := (@hausdorff_measure R IT m).

(** Source for [current_tangent_polyhedral_cell_germs]: the
    polyhedral first case of 4.3.17(1), p. 457, reduces to one
    original convex cell off the Hausdorff-null overlaps. *)
Lemma current_tangent_polyhedral_cell_germs (T : C) q
    (r : 'I_q -> nat) (S : 'I_q -> C) :
  @is_integral_convex_cell_decomposition R h2 n j T q r S ->
  measure_almost_everywhere_on H (spt T) [set x : IT |
    exists i, spt (S i) x /\ ~ spt (T - (r i)%:R *: S i) x].
Proof.
move=> hC.
pose A := [set k : ('I_q * 'I_q)%type | k.1 != k.2].
pose B k := spt (S k.1) `&` spt (S k.2).
pose N := \bigcup_(k in A) B k.
have hH := @hausdorff_measure_is_measure R IT m.
have hA : countable A := finite_set_countable (@finite_finset _ A).
have hNull : H N = 0%E.
  apply: (measure_null_countable_union hH hA)=> k hk.
  have [P [hP hBP]] := @integral_cell_pairwise_intersection R h2 n j
    T q r S hC k.1 k.2 hk.
  exact: (measure_null_subset hH hBP
    (@current_tangent_lower_affine_plane_null R n j m P (ltnSn j) hP)).
apply: (measure_null_subset hH _ hNull)=> x [hTx hNo].
apply: contrapT => hOff; apply: hNo.
pose D := \bigcup_i spt (S i).
have hSpt : spt T `<=` D.
  rewrite (integral_cell_current_sum hC).
  apply: current_finite_weighted_support_subset.
  by move=> i y hy; exists i.
have [i _ hi] := hSpt x hTx.
exists i; split; first exact hi.
have e : T - (r i)%:R *: S i =
    \sum_k (if k == i then 0 else (r k)%:R) *: S k.
  rewrite (integral_cell_current_sum hC) (bigD1 i) //= addrC addrK.
  rewrite [RHS](bigD1 i) //= ?eqxx ?scale0r ?add0r.
  by apply: eq_bigr => k hK; rewrite (negPf hK).
pose S0 k := if k == i then (0 : C) else S k.
have e0 : T - (r i)%:R *: S i = \sum_k (r k)%:R *: S0 k.
  rewrite e; apply: eq_bigr=> k _.
  by rewrite /S0; case: ifP=> _; rewrite ?scaler0 ?scale0r.
pose C0 := \bigcup_(k in [set k | k != i]) spt (S k).
have hSupp : spt (T - (r i)%:R *: S i) `<=` C0.
  rewrite e0; apply: current_finite_weighted_support_subset=> k y.
  rewrite /S0; case: ifP=> hk hy.
  - exact: False_rect _ ((current_empty_support_iff_zero _).2 erefl y hy).
  exists k; last exact hy.
  change (is_true (k != i)); by rewrite hk.
move=> hx; have [k hk hxk] := hSupp x hx.
apply: hOff; exists (k,i); first exact hk.
by split.
Qed.
End CurrentTangentPolyhedralCells.
