(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    The spherical boundary graph is of class k for every finite k
    on the open disc supporting the boundary chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNormedTopology InnerProductUP InnerNorm Hom RealNormUP NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityBilinear TensorUP
  InnerNormalizationSmooth ScalarNormalizationRegularity HilbertFormCompactness.
From Giusti2003 Require Import BallBoundaryCharts.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallGraphRegularity.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation hS := (scalar_absolute_value_norm R).
Local Notation NS := (fun x : R^o => `|x|).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation U := [set x : X | NX x < r].

Theorem giusti_8_5_spherical_graph_regular k :
  norm_class hNX hS U (@giusti_8_5_spherical_graph R n r) k.
Proof.
have hOpen x : U x -> norm_domain_interior NX U x.
  move=> hx; exists (r-NX x); split; first by rewrite subr_gt0.
  move=> v hv; apply: le_lt_trans (real_seminorm_triangle hNX.1 x v) _.
  by move: hv; rewrite ltrBrDl.
pose J : Hom X X := hom_of_linear (linear_id X).
have hJ : norm_bounded_linear NX NX J.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite /J hom_of_linearE mul1r.
have hId := @norm_class_linear R X X NX NX hNX hNX U J k hOpen hJ.
pose square (x : X) := (euclidean_inner_product x x : R^o).
have hSquare : norm_class hNX hS U square k.
  have hQ := @norm_class_bilinear R X X X R^o NX NX NX NS hNX hNX hNX hS U J J
    (@euclidean_inner_product R n) k (inner_product_norm_bounded_bilinear hX) hId hId.
  apply: (@norm_class_domain_agreement R X R^o NX NS hNX hS U _ square k _ hQ).
  by move=> x _; rewrite /square /J !hom_of_linearE.
pose t (x : X) := (r^+2-(square x : R)).
have tClass : norm_class hNX hS U t k.
  exact: (@norm_class_subtract R X R^o NX NS hNX hS U _ square k
    (@norm_class_constant R X R^o NX NS hNX hS U (r^+2) k hOpen) hSquare).
have tPositive x : U x -> 0 < t x.
  move=> hx; change (0 < r^+2-@euclidean_inner_product R n x x).
  rewrite -(@inner_norm_sqr R X (@euclidean_inner_product R n) hX x) subr_gt0.
  by rewrite ltr_sqr ?nnegrE ?inner_norm_nonnegative ?ltW.
have hBoth := @norm_class_composition R X R^o R^o NX NS NS hNX hS hS U
  (fun t : R^o => 0 < t) t Num.sqrt k tClass (scalar_square_root_norm_class R k).
have hRoot := @norm_class_open_restriction R X R^o NX NS hNX hS (fun x => U x /\ 0 < t x)
  U (fun x => Num.sqrt (t x)) k (fun x hx => conj hx (@tPositive x hx)) hOpen hBoth.
apply: (@norm_class_domain_agreement R X R^o NX NS hNX hS U _ _ k _ hRoot)=> x hx.
by rewrite /giusti_8_5_spherical_graph /t /square inner_norm_topologyE inner_norm_sqr.
Qed.
End BallGraphRegularity.
