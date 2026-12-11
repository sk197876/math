(** Giusti (2003), Proposition 10.1 and Theorem 10.3, pp. 350–352.
    Construct the cutoff with a unit plateau on the compact core
    of a chart and bound its actual differential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  NormDifferentialUP NormDifferentialDirectional NormBoundedLinearTopology NormClassOneUP NormRegularity
  NormHigherDifferentialUP NormHigherDifferentialFirst NormOperatorNormUP NormCompactSupportHigherBound
  ContinuousMultilinearSealed ContinuousMultilinearOne
  CompactSupportFunctionUP SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffSealed
  SmoothCutoffUnitRange EuclideanDistributionMeasureContext Hom.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPatchCutoff.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation H := (Hom X R^o).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X R^o NX NS GX GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X R^o NX NS GX GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X R^o NX NS GX GS).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set GX U.

Theorem giusti_10_3_patch_cutoff :
  exists (chi : X -> R^o) (J : X -> H) (C W : set X) (L : R),
    norm_class_all_orders GX GS setT chi /\
    is_norm_class_one_field NX NS setT chi J /\
    @compact E C /\ C `<=` U /\ @open T W /\
    smooth_compact_carrier K `<=` W /\ (forall x, W x -> chi x = 1) /\
    (forall x, 0 <= chi x <= 1) /\
    (forall x, ~ C x -> chi x = 0 /\ J x = 0) /\
    0 <= L /\ (forall x y, `|J x y| <= L*NX y).
Proof.
pose chi0 := @SmoothCompactCutoff.value R X NX GX m
  (@coordinate_basis R m) (@coordinate_basisP R m) U K hU.
have hChi0 := @SmoothCompactCutoff.laws R X NX GX m
  (@coordinate_basis R m) (@coordinate_basisP R m) U K hU.
have [chi [hChi [hRange _]]] := @smooth_cutoff_unit_range_exists R X NX GX U
  (smooth_compact_carrier K) chi0 hChi0.
pose C := @real_function_support R T chi.
have hC : @compact T C := smooth_cutoff_compact hChi.
have hOff x (hx : ~ C x) : chi x = 0 := @real_function_zero_off_support R T chi x hx.
have hInf := smooth_cutoff_class hChi.
have [J hJ] := (@norm_class_firstP R X R^o NX NS GX GS setT chi).1 (hInf 1%N).
have [D [L [hD [hL [hB hZer]]]]] :=
  @norm_compact_support_higher_differential_bound R X R^o NX NS GX GS Z ev ZN hZ
    C chi 1 hC hOff (hInf 1%N).
pose op := @continuous_multilinear_one_operator R X R^o (Z 1%N) NX NS (ev 1%N) (ZN 1%N) (hZ 1%N).
have hJE x : J x = op (D x).
  apply: (@norm_differential_unique R X R^o NX NS GX GS setT chi x).
  - exact: (@norm_class_one_differential R X R^o NX NS setT chi J hJ x Logic.I).
  exact: ((@norm_higher_differential_first R X R^o NX NS GX GS Z ev ZN hZ
    setT chi x (D x)).1 (hD x)).
have [W [hW [hKW hWOne]]] := smooth_cutoff_neighbourhood_plateau hChi.
have hCE := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hC.
change (@compact E ((fun x : X => x) @` (C : set T))) in hCE.
rewrite image_id in hCE.
exists chi,J,C,W,L; split; first exact: hInf.
split; first exact: hJ.
split; first exact: hCE.
split; first exact: smooth_cutoff_support_in_domain hChi.
split=> //; split=> //; split=> //; split=> //.
split.
- move=> x hx; split; first exact: hOff x hx.
  rewrite hJE (hZer x hx).
  apply: hom_ext=> y.
  rewrite hom_zeroE.
  change ((ev 1%N [ffun _ => y]) 0 = 0).
  exact: (linear0 (hom_as_linear (ev 1%N [ffun _ => y]))).
split; first exact: ltW hL.
move=> x y.
rewrite hJE.
have hb := norm_operator_bound (continuous_multilinear_one_norm_laws (hZ 1%N) (D x)) y.
apply: le_trans hb _.
exact: (@ler_wpM2r R _ (inner_norm_nonnegative hX y) _ _ (hB x)).
Qed.
End BoundaryPatchCutoff.
