(** Federer (1969), 5.2.3, p. 534: the reference test
    for the Legendre inequality has values in a fixed line.
    Its longitudinal differential is nonzero on a neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations FiniteCoordinates
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  RealNormUP NormMetric EuclideanInnerProduct EuclideanRankOneInner
  EuclideanDistributionMeasureContext NormRegularity NormRegularityOperations
  NormRegularityBilinear NormDifferentialUP NormDifferentialLinear NormDifferentialScalarProduct
  NormDifferentialLocalAgreement NormDifferentialDirectional
  NormBoundedLinearTopology NormOpenDomainLaws NormClassOneUP
  NormClassOneDirectionalField NormHigherCurveDerivativeUP
  SmoothCompactSet CompactSupportFunctionUP SmoothCompactCutoffUP SmoothCompactCutoffSealed
  CurrentMapDifferential EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReferenceTest.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation B := (@euclidean_inner_product R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NR := (fun a : R^o => `|a|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Variable e : X.
Variable y : Y.
Hypothesis he : B e e = 1.

(** Source for [elliptic_thin_reference_test]: the compact
    reference test in the thin-direction argument invoked
    by Federer 5.2.3, p. 534. A smooth cutoff times the linear
    coordinate has a unit longitudinal derivative at the origin. *)
Theorem elliptic_thin_reference_test :
  exists (theta : X -> Y) (h : X -> R) (K : smooth_compact_set GX setT),
    is_elliptic_system_test setT theta /\
    (forall x, ~ smooth_compact_carrier K x -> theta x = 0) /\
    norm_class_zero NX NR setT h /\ h 0 = 1 /\
    (forall x, ~ smooth_compact_carrier K x -> h x = 0) /\
    forall x, hom_comp (@current_map_differential R m k setT theta x)
      (euclidean_rank_one_hom e e) = h x *: euclidean_rank_one_hom e y.
Proof.
pose W := [set x : X | NX (x - 0) < 1].
have h0W : W 0 by rewrite /W /= subr0 inner_norm0.
have hW x : W x -> norm_domain_interior NX W x :=
  @norm_open_ball_domain_interior R X NX GX 0 1 x.
pose A := @smooth_compact_singleton R X NX GX W 0 h0W.
pose chi := @SmoothCompactCutoff.value R X NX GX m
  (@coordinate_basis R m) (@coordinate_basisP R m) W A hW.
have hChi := @SmoothCompactCutoff.laws R X NX GX m
  (@coordinate_basis R m) (@coordinate_basisP R m) W A hW.
pose K := @real_function_support R NT chi.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I)
  (smooth_cutoff_compact hChi).
have hChiOff x : ~ K x -> chi x = 0 := @real_function_zero_off_support R NT chi x.
have hB : linear (fun x : X => (B x e : R^o)).
  move=> a u v; by rewrite (bilDl (inner_bilinear hX)) (bilZl (inner_bilinear hX)).
pose E := @HomMap R X R^o (fun x => B x e) (introT (asboolP _) hB).
have hE : norm_bounded_linear NX NR E.
  exists (NX e); split; first exact: inner_norm_nonnegative.
  move=> x; change (is_true (`|B x e| <= NX e * NX x)).
  by rewrite mulrC; exact: inner_cauchy hX x e.
have hFull x (_ : setT x) := @norm_full_domain_interior R X NX x.
pose psi (x : X) : R^o := chi x * E x.
have hPsi : norm_class_all_orders GX GR setT psi.
  move=> j; exact: norm_class_scalar_product (smooth_cutoff_class hChi j)
    (@norm_class_linear R X R^o NX NR GX GR setT E j hFull hE).
have hPsiOff x : ~ K x -> psi x = 0 by move=> hx; rewrite /psi hChiOff // mul0r.
pose theta x := psi x *: y.
have hTheta : norm_class_all_orders GX GY setT theta.
  move=> j; exact: norm_class_scalar_product (hPsi j)
    (@norm_class_constant R X Y NX NY GX GY setT y j hFull).
have hThetaOff x : ~ K x -> theta x = 0 by move=> hx; rewrite /theta hPsiOff // scale0r.
have [Dpsi hDpsi] := (@norm_class_firstP R X R^o NX NR GX GR setT psi).1 (hPsi 1%N).
have hActual x := @norm_class_one_differential R X R^o NX NR setT psi Dpsi hDpsi x Logic.I.
pose h x : R := Dpsi x e.
have hD0 : Dpsi 0 = E.
  apply: (@norm_differential_unique R X R^o NX NR GX GR setT psi 0 _ _ (hActual 0)).
  have [V [hV [hSub hOne]]] := smooth_cutoff_neighbourhood_plateau hChi.
  have h0V : V 0 := hSub 0 (erefl 0).
  rewrite openE in hV.
  have [r [hr hNear]] := (@norm_domain_interior_neighbourhood R X NX GX V 0).2 (hV 0 h0V).
  apply: (@norm_differential_local_agreement R X R^o NX NR GX setT setT E psi 0 E r) => //.
  - move=> z hz _.
    have hz1 : chi (0+z) = 1 := hOne _ (hNear z hz).
    by rewrite /psi hz1 mul1r.
  - exact: (@norm_differential_linear R X R^o NX NR GX GR setT 0 E (hFull 0 Logic.I) hE).
have hKInner := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) (smooth_cutoff_compact hChi).
change (@compact T ((fun x : X => x) @` K)) in hKInner.
rewrite image_id in hKInner.
exists theta, h, C; split.
- split; first exact: hTheta.
  by exists K; repeat split.
split; first exact: hThetaOff.
split.
- exact: (@norm_class_one_directional_continuous R X R^o NX NR GX GR setT psi Dpsi e hDpsi).
split; first by change (Dpsi 0 e = 1); rewrite hD0.
split.
- move=> x hx; rewrite /h (@norm_differential_zero_off_compact R X R^o NX NR GX GR C psi Dpsi
    hPsiOff hActual x hx) hom_zeroE.
  reflexivity.
move=> x.
have hDY := @norm_differential_constant R X Y NX NY GX GY setT x y (hFull x Logic.I).
have hProduct := @norm_differential_scalar_product R X Y NX NY GX GY setT psi
  (fun _ => y) x (Dpsi x) 0 (hActual x) hDY.
rewrite (@current_map_differential_unique R m k setT theta x _ hProduct).
apply: hom_ext=> z.
rewrite hom_compE /scalar_vector_product_linear_term hom_addE hom_scaleE hom_zeroE scaler0 addr0 hom_compE.
change ((Dpsi x (B z e *: e)) *: y = (h x *: euclidean_rank_one_hom e y) z).
rewrite hom_scaleE.
change ((hom_as_linear (Dpsi x) (B z e *: e)) *: y = h x *: (B z e *: y)).
by rewrite linearZ hom_as_linearE /h scalerA mulrC.
Qed.
End ReferenceTest.
