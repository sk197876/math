(** Kolasiński, Lemmas 9.13 and 9.14. Pass the cutoff map's
    derivative bounds to its graph map in the adapted coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint HilbertFormCompactness RealNormUP NormRegularity
  NormRegularityLinearMaps NormRegularityOperations NormLinearIsometryInverse NormOpenDomainLaws NormDifferentialUP
  NormDifferentialLinear NormDifferentialFiniteCalculus NormDifferentialArithmetic NormDifferentialConvexBound EuclideanHomOperator HomSpaceTopology HomOperatorNorm.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCutoffGraphDifferential.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H d := (Hom (E m) (E d)).
Local Notation op d := (@euclidean_operator_norm R m d).
Local Notation hnop d := (@euclidean_operator_norm_is_norm R m d).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (v : E m -> E l) (D : E m -> H l) (D2 : E m -> Hom (E m) (H l)) (L s : R).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation w := (fun x : E m => j x+i (v x)).
Local Notation Dw x := (j+hom_comp i (D x)).

Theorem mk2_9_14_cutoff_graph_differential_bounds :
  0 < s -> 0 <= L <= 1/16 -> mk2_8_2_projections T p q ->
  norm_class_all_orders (GN m) (GN l) setT v ->
  (forall x, has_norm_differential (N m) (N l) setT v x (D x)) ->
  (forall x, has_norm_differential (N m) (op l) setT D x (D2 x)) ->
  (forall x u, N l (D x u) <= L*N m u) ->
  (forall x u z, N l (D2 x u z) <= (L/s)*(N m u*N m z)) ->
  [ /\ cancel w p, norm_class_all_orders (GN m) (GN n) setT w,
    (forall x, has_norm_differential (N m) (N n) setT w x (Dw x)),
    (forall x y, N n ((w x-j x)-(w y-j y)) <= (1/16)*N m (x-y)) &
    forall x y, op n (Dw x-Dw y) <= (16*s)^-1*N m (x-y) ].
Proof.
move=> s0 /andP[L0 L16] frame smooth diff diff_D slope curvature.
have [is_j [is_i [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have norm_j x : N n (j x) = N m x := orthogonal_map_norm (IP m) (IP n) is_j x.
have norm_i x : N n (i x) = N l x := orthogonal_map_norm (IP l) (IP n) is_i x.
have bound_j := @norm_linear_isometry_bounded R (E m) (E n) (N m) (N n) j norm_j.
have bound_i := @norm_linear_isometry_bounded R (E l) (E n) (N l) (N n) i norm_i.
constructor.
- by move=> x; rewrite (linD (hom_linear p)) pj pi0 addr0.
- move=> t; apply: (@norm_class_add R (E m) (E n) (N m) (N n) (GN m) (GN n) setT j (fun x => i (v x)) t).
  + exact: (@norm_class_linear R (E m) (E n) (N m) (N n) (GN m) (GN n) setT j t
      (fun x _ => norm_full_domain_interior (N m) x) bound_j).
  exact: (@norm_class_postcompose_linear R (E m) (E l) (E n) (N m) (N l) (N n)
    (GN m) (GN l) (GN n) setT v i t bound_i (smooth t)).
- move=> x.
  have diff_j := @norm_differential_linear R (E m) (E n) (N m) (N n) (GN m) (GN n)
    setT x j (norm_full_domain_interior (N m) x) bound_j.
  have diff_i := @norm_differential_postcompose R (E m) (E l) (E n) (N m) (N l) (N n)
    (GN m) setT v x (D x) i (diff x) bound_i.
  exact: (norm_differential_add (GN n) diff_j diff_i).
- move=> x y.
  have small u z : N l (D u z) <= (1/16)*N m z.
    exact: le_trans (slope u z) (ler_wpM2r (inner_norm_nonnegative (IP m) z) L16).
  have lips : N l (v x-v y) <= (1/16)*N m (x-y).
    apply: (@norm_differential_convex_bound R (E m) (E l) (N m) (N l) (GN m) (GN l)
      setT setT v (1/16) _ _ _ x y Logic.I Logic.I).
    - exact: (fun _ _ _ _ _ _ _ => Logic.I).
    - by rewrite divr_ge0 ?ler0n.
    by move=> z _; exists (D z); split; [exact: diff | exact: small].
  have residual z : w z-j z = i (v z) by rewrite addrC addKr.
  by rewrite !residual -(linB (hom_linear i)) norm_i.
move=> x y.
have factor0 : 0 <= (16*s)^-1 by rewrite invr_ge0 mulr_ge0 ?ler0n ?ltW.
have factor : L/s <= (16*s)^-1.
  have inverse0 : 0 <= s^-1 by rewrite invr_ge0 ltW.
  have scaled := @ler_wpM2r R s^-1 inverse0 _ _ L16.
  rewrite div1r in scaled.
  by rewrite invfM.
have size z u : op l (D2 z u) <= (16*s)^-1*N m u.
  apply: (@hom_operator_norm_least R (E m) (E l) _ _ (IP m) (IP l) m _ (@coordinate_basisP R m)).
  - exact: mulr_ge0 factor0 (inner_norm_nonnegative (IP m) u).
  move=> b; apply: le_trans (curvature z u b) _.
  rewrite -[((16*s)^-1*N m u)*N m b]mulrA.
  exact: (ler_wpM2r (mulr_ge0 (inner_norm_nonnegative (IP m) u) (inner_norm_nonnegative (IP m) b)) factor).
have Lipschitz_D : op l (D x-D y) <= (16*s)^-1*N m (x-y).
  apply: (@norm_differential_convex_bound R (E m) (H l) (N m) (op l) (GN m) (hnop l)
    setT setT D ((16*s)^-1) _ factor0 _ x y Logic.I Logic.I).
  - exact: (fun _ _ _ _ _ _ _ => Logic.I).
  by move=> z _; exists (D2 z); split; [exact: diff_D | exact: size].
apply: le_trans _ Lipschitz_D.
apply: (@hom_operator_norm_least R (E m) (E n) _ _ (IP m) (IP n) m _ (@coordinate_basisP R m)).
- exact: hom_operator_norm_nonnegative.
move=> u; rewrite (linB (hom_eval_linear u)) !hom_addE !hom_compE opprD addrACA subrr add0r
  -(linB (hom_linear i)) norm_i -(linB (hom_eval_linear u)).
exact: hom_operator_norm_bound.
Qed.

End DecayCutoffGraphDifferential.
