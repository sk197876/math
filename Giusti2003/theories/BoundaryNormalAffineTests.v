(** Giusti (2003), section 10.2, equation (10.25).
    A compact localization of x_m times xi agrees with
    this affine map on the original half-cube.  Its values
    and differentials are approximated by compact smooth
    tests in the upper half-space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology num_normedtype normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateTopology EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional InnerMetric
  InnerNorm InnerNormInequalities InnerNormedTopology HilbertFormCompactness RealNormUP Hom NormHigherCurveDerivativeUP
  NormDifferentialUP NormDifferentialLinear NormDifferentialScalarProduct NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormRegularityBilinear
  NormOpenDomainLaws NormFiniteLinearBound CurrentMapDifferential
  EllipticSystemForms EllipticCutoffDifferential.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryScaledNormalRamp.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalAffineTests.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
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
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation p := (@field_coordinate_functional R m ord0).
Local Notation D f := (@current_map_differential R m k setT f).
Variable xi : Y.
Definition giusti_10_25_normal_affine_gradient : H :=
  hom_comp (@scalar_coefficient_linear_map R Y xi) p.
Local Notation P := giusti_10_25_normal_affine_gradient.
Variable r : R.
Hypothesis hr : 0 < r.

Theorem giusti_10_25_normal_affine_tests :
  exists (v : X -> Y) (v_j : nat -> X -> Y) (K : set E) (C0 C1 : R),
    is_elliptic_system_test setT v /\
    (forall j, is_elliptic_system_test half (v_j j)) /\
    compact K /\
    (forall x, Q r x -> v x=x ord0*:xi /\ D v x = P) /\
    (forall j x, ~ K x -> v_j j x-v x = 0 /\ D (v_j j) x-D v x = 0) /\
    (forall j x, K x -> NY (v_j j x-v x) <= C0 /\ NH (D (v_j j) x-D v x) <= C1) /\
    (forall x, half x -> exists J : nat, forall j, (J<=j)%N ->
      v_j j x=v x /\ D (v_j j) x = D v x).
Proof.
have [q [d [B [hB [hQ [hD [hq0 [hq [hd hLim]]]]]]]]] := @giusti_10_25_scaled_normal_ramps R n.
have hr2 : r < r+r by rewrite ltrDl.
have [eta [J [K [S [hEta [hE [hK [hKQ [hEq [hOff [hEtaB [hS hJ]]]]]]]]]]]] :=
  @giusti_10_20_half_cube_cutoff_with_full_support R n r (r+r) hr hr2.
pose w (f : X -> R^o) x := f x*:xi.
pose v f x := eta x*:w f x.
pose f : X -> R^o := p.
have hP : norm_bounded_linear NX NS p.
  exists 1; split; first exact: ler01.
  by move=> x; change (`|x ord0| <= 1 * NX x); rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have hF i : norm_class GX GS setT f i :=
  @norm_class_linear R X R^o NX NS GX GS setT p i (fun x _ => norm_full_domain_interior NX x) hP.
have hV (z : X -> R^o) : norm_class_all_orders GX GS setT z -> norm_class_all_orders GX GY setT (v z).
  move=> hz i.
  have hXi := @norm_class_constant R X Y NX NY GX GY setT xi i (fun x _ => norm_full_domain_interior NX x).
  exact: (norm_class_scalar_product (hEta i) (norm_class_scalar_product (hz i) hXi)).
have hVD (z : X -> R^o) x (L : Hom X R^o) :
  has_norm_differential NX NS setT z x L ->
  D (v z) x=hom_comp (scalar_coefficient_linear_map (w z x)) (J x) +
    eta x*:hom_comp (scalar_coefficient_linear_map xi) L.
  move=> hz.
  have hXi := @norm_differential_constant R X Y NX NY GX GY setT x xi (norm_full_domain_interior NX x).
  have hW := norm_differential_scalar_product GX GY hz hXi.
  rewrite /scalar_vector_product_linear_term scaler0 addr0 in hW.
  have h := norm_differential_scalar_product GX GY
    (@norm_class_one_differential R X R^o NX NS setT eta J hE x Logic.I) hW.
  exact: (@current_map_differential_unique R m k setT _ x _ h).
have hF0 x := @hVD f x p (@norm_differential_linear R X R^o NX NS GX GS setT x p
  (norm_full_domain_interior NX x) hP).
have hQ0 j x := @hVD (q j) x (d j x*:p)
  (@norm_class_one_differential R X R^o NX NS setT (q j) _ (hD j) x Logic.I).
have hZX (z : X -> R^o) x : ~ K x -> v z x = 0.
  by move=> hx; rewrite /v (hOff x hx).1 scale0r.
have hZero x (L : Hom X R^o) (z : X -> R^o) :
  ~ K x -> has_norm_differential NX NS setT z x L -> D (v z) x = 0.
  move=> hx hz; rewrite (@hVD z x L hz) (hOff x hx).1 (hOff x hx).2 scale0r addr0.
  apply: hom_ext=> y; rewrite hom_compE !hom_zeroE.
  by change ((0:R)*:w z x = 0); rewrite scale0r.
have hQN : 0 <= NY xi := inner_norm_nonnegative hY xi.
have hBound x (hx : K x) : `|x ord0| <= r+r.
  by have h := hKQ x hx ord0; move: h; rewrite -ltr_norml=> /ltW.
pose V0 := (r+r)*NY xi.
pose V1 := S*V0+B*NY xi.
have hV0 : 0 <= V0 by exact: mulr_ge0 (addr_ge0 (ltW hr) (ltW hr)) hQN.
have hV1 : 0 <= V1 := addr_ge0 (mulr_ge0 hS hV0) (mulr_ge0 (le_trans ler01 hB) hQN).
have hWV z x : `|z x| <= r+r -> NY (w z x) <= V0.
  by move=> hx; rewrite /w inner_normZ; exact: (@ler_wpM2r R _ hQN _ _ hx).
have hVB z x : `|z x| <= r+r -> NY (v z x) <= V0.
  move=> hx; rewrite /v inner_normZ.
  have h := @ler_wpM2r R _ (inner_norm_nonnegative hY (w z x)) _ _ (hEtaB x).
  by rewrite mul1r in h; exact: le_trans h (hWV z x hx).
have hDB z x b : `|z x| <= r+r -> `|b| <= B ->
    has_norm_differential NX NS setT z x (b*:p) -> NH (D (v z) x) <= V1.
  move=> hz hb hDiff.
  rewrite (@hVD z x _ hDiff).
  apply: le_trans (inner_norm_triangle hH _ _) _.
  have h0 := @elliptic_cutoff_rank_one_bound R m k (J x) (w z x) S hS (hJ x).
  have hEntry y : `|(b*:p) y| <= B*NX y.
    rewrite hom_scaleE normrM.
    apply: le_trans (@ler_wpM2r R _ (normr_ge0 (p y)) _ _ hb) _.
    exact: (@ler_wpM2l R B (le_trans ler01 hB) _ _ (@euclidean_coordinate_norm_bound R m ord0 y)).
  have h1 := @elliptic_cutoff_rank_one_bound R m k (b*:p) xi B (le_trans ler01 hB) hEntry.
  apply: lerD.
  - exact: le_trans h0 (@ler_wpM2l R S hS _ _ (hWV z x hz)).
  rewrite inner_normZ.
  pose L := hom_comp (@scalar_coefficient_linear_map R Y xi) (b*:p).
  have h := @ler_wpM2r R (NH L) (inner_norm_nonnegative hH L) _ _ (hEtaB x).
  by rewrite mul1r in h; exact: le_trans h h1.
exists (v f),(fun j => v (q j)),K,(V0+V0),(V1+V1).
split.
- split; first exact: hV f hF.
  by exists K; split=> //; split; [done|exact: hZX f].
split.
- move=> j; split.
  + move=> l; apply: (@norm_class_open_restriction R X Y NX NY GX GY setT half _ l
      (fun _ _ => Logic.I) _ (hV (q j) (hQ j) l)).
    exact: (@giusti_8_5_flat_half_space_interior R n).
  pose eps := ((j.+1%:R : R)^-1).
  have heps : 0 < eps by rewrite /eps invr_gt0 ltr0n.
  pose C := [set x : E | eps <= x ord0].
  have hC : closed C.
    change (closed ((fun x : E => (x ord0 : R^o)) @^-1` [set z : R^o | eps <= z])).
    have hCont : continuous (fun x : E => (x ord0 : R^o)) := @euclidean_coordinate_continuous R m ord0.
    have hClosed : @closed R^o [set z : R^o | eps <= z] := @closed_ge R eps.
    exact ((@continuous_closedP E R^o (fun x => x ord0)).1 hCont _ hClosed).
  exists (K `&` C); split.
  + exact: (subclosed_compact (closedI (compact_closed (@metric_hausdorff R E) hK) hC) hK (fun _ h => h.1)).
  split.
  + move=> x [_ hx]; exact: lt_le_trans heps hx.
  move=> x hx; case: (pselect (K x))=> hk; last exact: hZX (q j) x hk.
  have hNC : ~ C x by move=> h; exact: hx (conj hk h).
  have hL : x ord0 <= eps.
    apply: ltW; rewrite ltNge; exact: (introT negP hNC).
  by rewrite /v /w hq0 // scale0r scaler0.
split=> //; split.
- move=> x hx; have [hOne hJ0] := hEq x hx.
  split; first by rewrite /v /w /f hOne scale1r.
  rewrite hF0 hOne hJ0 scale1r; apply: hom_ext=> y.
  by rewrite hom_addE hom_compE !hom_zeroE linear0 add0r.
split.
- move=> j x hx; rewrite !hZX // !subrr.
  rewrite (@hZero x (d j x*:p) (q j) hx (@norm_class_one_differential R X R^o NX NS setT (q j) _ (hD j) x Logic.I)).
  by rewrite (@hZero x p f hx (@norm_differential_linear R X R^o NX NS GX GS setT x p
    (norm_full_domain_interior NX x) hP)) subrr.
split.
- move=> j x hx.
  have hZ := le_trans (hq j x) (hBound x hx).
  have hv := hVB f x (hBound x hx).
  have hvj := hVB (q j) x hZ.
  split.
  + apply: le_trans (inner_norm_triangle hY _ _) _.
    by rewrite inner_normN; exact: lerD hvj hv.
  have hF1 := @hDB f x 1 (hBound x hx) ltac:(by rewrite normr1)
    ltac:(rewrite scale1r; exact: (@norm_differential_linear R X R^o NX NS GX GS setT x p
      (norm_full_domain_interior NX x) hP)).
  have hG1 := @hDB (q j) x (d j x) hZ (hd j x)
    (@norm_class_one_differential R X R^o NX NS setT (q j) _ (hD j) x Logic.I).
  apply: le_trans (inner_norm_triangle hH _ _) _.
  by rewrite inner_normN; exact: lerD hG1 hF1.
move=> x hx; have [i hi] := hLim x hx.
exists i=> j hj; have [e1 e2] := hi j hj.
split.
- change (v (q j) x=v f x); by rewrite /v /w /f e1.
change (D (v (q j)) x=D (v f) x).
by rewrite hQ0 hF0 /w /f e1 e2 scale1r.
Qed.
End BoundaryNormalAffineTests.
