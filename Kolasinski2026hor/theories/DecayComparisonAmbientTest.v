(** MK2, proof of Lemma 9.13. A compact scalar test on the
    base gives an ambient test by composition with the base
    projection and a cutoff equal to one near the relevant
    compact part of the graph. The cutoff leaves the values
    and differentials on the graph unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric FiniteCoordinates
  NormRegularity NormRegularityOperations NormRegularityBilinear NormBoundedLinearTopology
  NormRegularityLinearMaps ProductInnerDifferential
  NormDifferentialUP NormDifferentialLinear NormDifferentialScalarProduct NormDifferentialLocalAgreement
  ScalarCoefficientLinearAlgebra
  NormDifferentialDirectional NormClassOneDirectionalField NormHigherCurveDerivativeUP
  NormOpenDomainLaws NormFiniteLinearBound SmoothCompactSet.
From Allard Require Import AllardRadialSmoothLocalisation AllardZeroSetTangencyOpen
  AllardHomInnerProduct AllardFirstVariation AllardFirstVariationFunctional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonAmbientTest.
Variables (R : realType) (k n : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Variables (w : X k -> X n) (p : Hom (E n) (E k)) (A : set (X k)).
Variable K : smooth_compact_set (hN k) setT.
Local Notation C := (smooth_compact_carrier K).
Local Notation U := (p @^-1` A).

Theorem mk2_9_13_comparison_ambient_test (theta : E k -> R^o) (Dtheta : E k -> Hom (E k) R^o) :
  open (U : set (X n)) -> compact (w @` C) -> C `<=` A ->
  (forall x, A x -> p (w x) = x) ->
  norm_class_all_orders (hN k) hAbs setT theta ->
  (forall x, has_norm_differential (N k) abs setT theta x (Dtheta x)) ->
  (forall x, ~ C x -> theta x = 0) ->
  exists (psi : E n -> R^o) (Dpsi : E n -> Hom (E n) R^o) (L : set (X n)),
    [ /\ (compact L /\ L `<=` U),
      (forall z, ~ L z -> psi z = 0),
      norm_class_all_orders (hN n) hAbs setT psi,
      (forall z, has_norm_differential (N n) abs setT psi z (Dpsi z)) &
      forall x, A x -> psi (w x) = theta x /\ Dpsi (w x) = hom_comp (Dtheta x) p ].
Proof.
move=> open_U compact_image C_A section smooth_theta diff_theta off_C.
have image_U : w @` C `<=` U.
  move=> _ [x Cx <-]; have Ax := C_A x Cx.
  by change (A (p (w x))); rewrite section.
have [chi [Dchi [B [L [M [[open_B [image_B plateau]] [compact_L [L_U off_L]]
    _ [smooth_chi diff_chi] _]]]]]] :=
  @allard_radial_smooth_localisation R n U (w @` C) open_U compact_image image_U.
have bounded_p := @norm_finite_linear_bounded R (E n) (E k) (N n) (N k) (hN n) (hN k)
  n _ (@coordinate_basisP R n) p.
have smooth_composite j : norm_class (hN n) hAbs setT (fun z => theta (p z)) j.
  exact: (@norm_class_precompose_linear R (E n) (E k) R^o (N n) (N k) abs
    (hN n) (hN k) hAbs setT theta p j bounded_p (smooth_theta j)).
have differential_composite z : has_norm_differential (N n) abs setT
    (fun u => theta (p u)) z (hom_comp (Dtheta (p z)) p).
  have linear_p := @norm_differential_linear R (E n) (E k) (N n) (N k) (hN n) (hN k)
    setT z p (norm_full_domain_interior (N n) z) bounded_p.
  exact: (@norm_differential_compose_on R (E n) (E k) R^o (N n) (N k) abs
    (hN n) (hN k) hAbs setT setT p theta z p (Dtheta (p z)) (fun _ _ => I)
    linear_p (diff_theta (p z))).
have off_Dtheta := @norm_differential_zero_off_compact R (E k) R^o (N k) abs
  (hN k) hAbs K theta Dtheta off_C diff_theta.
have plateau_D z : B z -> Dchi z = 0.
  move=> Bz.
  have [t [t0 small]] := open_norm_domain_interior open_B Bz.
  have const := @norm_differential_constant R (E n) R^o (N n) abs (hN n) hAbs
    setT z 1 (norm_full_domain_interior (N n) z).
  have same := @norm_differential_local_agreement R (E n) R^o (N n) abs (hN n)
    setT setT (fun _ => 1) chi z 0 t t0 (fun _ _ => iff_refl True)
    (fun h hh _ => esym (plateau _ (small h hh))) const.
  exact: (@norm_differential_unique R (E n) R^o (N n) abs (hN n) hAbs
    setT chi z (Dchi z) 0 (diff_chi z) same).
pose psi z := (chi z * theta (p z) : R^o).
pose Dpsi z := scalar_vector_product_linear_term (chi z) (theta (p z)) (Dchi z)
  (hom_comp (Dtheta (p z)) p).
have comp0 (v : R^o) : hom_comp (scalar_coefficient_linear_map v) (0 : Hom (E n) R^o) = 0.
  apply: hom_ext=> h; rewrite hom_compE !hom_zeroE.
  exact: lin0 (hom_linear (scalar_coefficient_linear_map v)).
exists psi, Dpsi, L; split.
- exact: (conj compact_L L_U).
- by move=> z Lz; rewrite /psi (off_L z Lz).1 mul0r.
- move=> j; exact: (@norm_class_scalar_product R (E n) R^o (N n) abs (hN n) hAbs
    setT _ _ j (smooth_chi j) (smooth_composite j)).
- move=> z; exact: (@norm_differential_scalar_product R (E n) R^o (N n) abs (hN n) hAbs
    setT _ _ z _ _ (diff_chi z) (differential_composite z)).
- move=> x Ax; rewrite /psi /Dpsi (section x Ax).
  case: (pselect (C x))=> Cx.
  + have Bx : B (w x) by apply: image_B; exists x.
    split; first by rewrite (plateau _ Bx) mul1r.
    by rewrite /scalar_vector_product_linear_term (plateau _ Bx) (plateau_D _ Bx) scale1r comp0 add0r.
  + split; first by rewrite (off_C x Cx) mulr0.
    have zero_D : hom_comp (0 : Hom (E k) R^o) p = 0.
      by apply: hom_ext=> v; rewrite hom_compE !hom_zeroE.
    by rewrite /scalar_vector_product_linear_term (off_C x Cx) (off_Dtheta x Cx)
      zero_D scaler0 addr0 scalar_coefficient_linear_zero;
      apply: hom_ext=> h; rewrite hom_compE !hom_zeroE.
Qed.

Corollary mk2_9_13_comparison_vertical_ambient_field
    (theta : E k -> R^o) (Dtheta : E k -> Hom (E k) R^o) (v : E n) :
  open (U : set (X n)) -> compact (w @` C) -> C `<=` A ->
  (forall x, A x -> p (w x) = x) ->
  norm_class_all_orders (hN k) hAbs setT theta ->
  (forall x, has_norm_differential (N k) abs setT theta x (Dtheta x)) ->
  (forall x, ~ C x -> theta x = 0) ->
  exists (g : E n -> E n) (Dg : E n -> Hom (E n) (E n)) (L : set (X n)),
    [ /\ (compact L /\ L `<=` U),
      (forall z, ~ L z -> g z = 0),
      is_first_variation_test_field setT g Dg &
      forall x, A x -> g (w x) = theta x *: v /\ Dg (w x) = hom_comp (rank_one_map (Dtheta x) v) p ].
Proof.
move=> open_U compact_image C_A section smooth_theta diff_theta off_C.
have [psi [Dpsi [L [compact_L off_L smooth_psi diff_psi agrees]]]] :=
  @mk2_9_13_comparison_ambient_test theta Dtheta open_U compact_image C_A section
    smooth_theta diff_theta off_C.
pose g (z : E n) := (psi z : R) *: v.
pose Dg z := rank_one_map (Dpsi z) v.
have smooth j : norm_class (hN n) (hN n) setT g j.
  apply: (@norm_class_scalar_product R (E n) (E n) (N n) (N n) (hN n) (hN n)
    setT psi (fun _ => v) j (smooth_psi j)).
  by apply: norm_class_constant=> z _; exact: norm_full_domain_interior.
have differential z : has_norm_differential (N n) (N n) setT g z (Dg z).
  have const := @norm_differential_constant R (E n) (E n) (N n) (N n)
    (hN n) (hN n) setT z v (norm_full_domain_interior (N n) z).
  have product := @norm_differential_scalar_product R (E n) (E n) (N n) (N n)
    (hN n) (hN n) setT psi (fun _ => v) z (Dpsi z) 0 (diff_psi z) const.
  have formula : scalar_vector_product_linear_term (psi z) v (Dpsi z) 0 = Dg z.
    rewrite /scalar_vector_product_linear_term scaler0 addr0.
    by apply: hom_ext=> h; rewrite hom_compE /Dg rank_one_mapE.
  by rewrite -formula.
have zero z : ~ L z -> g z = 0 by move=> outside; rewrite /g (off_L z outside) scale0r.
exists g, Dg, L; split=> //.
- exact: (@test_field_intro R n g Dg L smooth differential compact_L.1 zero).
- move=> x Ax; have [value derivative] := agrees x Ax.
  split; first by rewrite /g value.
  rewrite /Dg derivative.
  by apply: hom_ext=> h; rewrite rank_one_mapE !hom_compE rank_one_mapE.
Qed.

End DecayComparisonAmbientTest.
