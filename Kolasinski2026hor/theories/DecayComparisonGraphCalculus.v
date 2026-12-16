(** MK2, proof of Lemma 9.13. Differentiate the adapted
    comparison graph and its area Jacobian. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm HilbertFormCompactness RealNormUP NormRegularity
  NormRegularityOperations NormDifferentialUP NormDifferentialArithmetic NormDifferentialLinear
  NormDifferentialChain NormDifferentialFiniteCalculus ProductInnerDifferential NormFiniteLinearBound NormClassOneUP
  HomSpaceNormTopology EuclideanHomOperator EuclideanHomInnerCharts
  FiniteNormCalculusTransport FiniteNormDifferentialTransport EuclideanRectangularAdjoint.
From Allard Require Import AllardProjectionSmooth.
From MK2 Require Import AreaIntegrand AreaIntegrandSmooth ReachGraphHessianSymmetry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonGraphCalculus.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation HH d := (Hom (E k) (E d)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation hH := (inner_norm_real_norm (@euclidean_hom_inner_productP R k l)).
Local Notation NO d := (@euclidean_operator_norm R k d).
Local Notation hO d := (@euclidean_operator_norm_is_norm R k d).
Variables (A : set (E k)) (f : E k -> E l).
Variables (j : Hom (E k) (E n)) (i : Hom (E l) (E n)).
Local Notation w x := (j x+i (f x)).
Local Notation chart L := (j+hom_comp i L).

Theorem mk2_9_13_comparison_graph_calculus :
  norm_class_all_orders (hN k) (hN l) A f ->
  exists (D : E k -> HH l) (B2 : E k -> Hom (E k) (HH l))
    (D2 : E k -> Hom (E k) (HH n)) (F : HH l -> Hom (HH l) R^o) (Da : E k -> Hom (E k) R^o),
    (forall x, A x -> has_norm_differential (N k) (N l) A f x (D x)) /\
    (forall x, A x -> has_norm_differential (N k) (N n) A (fun y => w y) x (chart (D x))) /\
    (forall x, A x -> has_norm_differential (N k) (NO n) A (fun y => chart (D y)) x (D2 x)) /\
    (forall x u v, D2 x u v = i (B2 x u v)) /\
    (forall x u v, A x -> D2 x u v = D2 x v u) /\
    (forall T, has_norm_differential NH abs setT Phi T (F T)) /\
    norm_class_all_orders (hN k) hAbs A (fun x => Phi (D x)) /\
    (forall x, A x -> has_norm_differential (N k) abs A (fun y => Phi (D y)) x (Da x)) /\
    forall x u, Da x u = F (D x) (B2 x u).
Proof.
move=> smooth_f.
have [D [smooth_D diff_f]] := @smooth_euclidean_raw_differential R k l A f smooth_f.
have [B2 actual_D] := (norm_class_firstP (hN k) (hO l) A D).1 (smooth_D 1%N).
have [m [b hb]] := @hom_space_finite_basis R (E k) (E l)
  k (@coordinate_basis R k) (@coordinate_basisP R k)
  l (@coordinate_basis R l) (@coordinate_basisP R l).
have linear_post : linear (fun L : HH l => hom_comp i L).
  move=> c L T; apply: hom_ext=> v.
  by rewrite !hom_compE hom_addE !hom_scaleE (linD (hom_linear i)) (linZ (hom_linear i)).
pose post := @HomMap R (HH l) (HH n) _ (asboolT linear_post).
have bounded_post := @norm_finite_linear_bounded R (HH l) (HH n) (NO l) (NO n)
  (hO l) (hO n) m b hb post.
have bounded_i := @norm_finite_linear_bounded R (E l) (E n) (N l) (N n)
  (hN l) (hN n) l _ (@coordinate_basisP R l) i.
have bounded_j := @norm_finite_linear_bounded R (E k) (E n) (N k) (N n)
  (hN k) (hN n) k _ (@coordinate_basisP R k) j.
pose D2 x := hom_comp post (B2 x).
have diff_w x : A x -> has_norm_differential (N k) (N n) A (fun y => w y) x (chart (D x)).
  move=> Ax.
  have linear_j := @norm_differential_linear R (E k) (E n) (N k) (N n) (hN k) (hN n)
    A x j (norm_differential_interior (diff_f x Ax)) bounded_j.
  have post_i := @norm_differential_postcompose R (E k) (E l) (E n) (N k) (N l) (N n)
    (hN k) A f x (D x) i (diff_f x Ax) bounded_i.
  exact: (norm_differential_add (hN n) linear_j post_i).
have diff_chart x : A x -> has_norm_differential (N k) (NO n) A (fun y => chart (D y)) x (D2 x).
  move=> Ax.
  have post_D := @norm_differential_postcompose R (E k) (HH l) (HH n) (N k) (NO l) (NO n)
    (hN k) A D x (B2 x) post (norm_class_one_differential actual_D Ax) bounded_post.
  have const := @norm_differential_constant R (E k) (HH n) (N k) (NO n)
    (hN k) (hO n) A x j (norm_differential_interior post_D).
  by move: (norm_differential_add (hO n) const post_D); rewrite add0r.
have second x u v : D2 x u v = i (B2 x u v) by rewrite /D2 !hom_compE.
have symmetric x u v : A x -> D2 x u v = D2 x v u.
  move=> Ax; rewrite !second.
  by rewrite (@mk2_graph_operator_hessian_symmetric R k l A f D x (B2 x)
    diff_f (norm_class_one_differential actual_D Ax) u v).
have smooth_Phi := @mk2_7_2_area_integrand_smooth R k l.
have [F actual_F] := (norm_class_firstP hH hAbs setT Phi).1 (smooth_Phi 1%N).
have diff_Phi T : has_norm_differential NH abs setT Phi T (F T).
  exact: (@norm_class_one_differential R (HH l) R^o NH abs setT Phi F actual_F T Logic.I).
have hilbert_D t : norm_class (hN k) hH A D t.
  exact: (@norm_class_finite_norm_change R (E k) (HH l) (N k) (N k) (NO l) NH
    (hN k) (hN k) (hO l) hH k _ (@coordinate_basisP R k) m b hb A D t (smooth_D t)).
have diff_D x : A x -> has_norm_differential (N k) NH A D x (B2 x).
  move=> Ax.
  exact: (@norm_differential_finite_norm_change R (E k) (HH l) (N k) (N k) (NO l) NH
    (hN k) (hN k) (hO l) hH k _ (@coordinate_basisP R k) m b hb A D x (B2 x)
    (norm_class_one_differential actual_D Ax)).
have smooth_area t : norm_class (hN k) hAbs A (fun x => Phi (D x)) t.
  exact: (@norm_class_compose_on R (E k) (HH l) R^o (N k) NH abs
    (hN k) hH hAbs A setT D Phi t (fun _ _ => I) (hilbert_D t) (smooth_Phi t)).
pose Da x := hom_comp (F (D x)) (B2 x).
exists D, B2, D2, F, Da.
split; first exact: diff_f.
split; first exact: diff_w.
split; first exact: diff_chart.
split; first exact: second.
split; first exact: symmetric.
split; first exact: diff_Phi.
split; first exact: smooth_area.
split.
- move=> x Ax.
  exact: (@norm_differential_compose_on R (E k) (HH l) R^o (N k) NH abs
    (hN k) hH hAbs A setT D Phi x (B2 x) (F (D x)) (fun _ _ => I) (diff_D x Ax) (diff_Phi _)).
- by move=> x u; rewrite /Da hom_compE.
Qed.

End DecayComparisonGraphCalculus.
