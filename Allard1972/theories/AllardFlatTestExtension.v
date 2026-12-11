(** Allard (1972), proof of 4.6(3), p. 438.
    Extend a test in orthonormal coordinates on the plane
    by composing with the tangential coordinate map and
    cutting off inside the open set. Its derivative in a
    tangential direction agrees on the plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness Hom EuclideanHomOperator HomOperatorNorm HomSpaceTopology
  RealNormUP NormMetric NormMetricScaleContinuity
  NormRegularity NormRegularityOperations NormRegularityBilinear NormOpenDomainLaws
  NormDifferentialUP NormDifferentialLinear NormDifferentialScalarProduct
  NormDifferentialLocalAgreement ProductInnerDifferential
  NormDifferentialDirectional NormClassOneDirectionalField SmoothCompactSet
  EuclideanDistributionMeasureContext.
From Allard Require Import AllardRadialSmoothLocalisation AllardZeroSetTangencyOpen.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatTestExtension.
Variables (R : realType) (n k : nat).
Local Notation IP j := (@euclidean_inner_productP R j).
Local Notation E j := (R_n R j).
Local Notation N j := (inner_norm (IP j)).
Local Notation hN j := (inner_norm_real_norm (IP j)).
Local Notation X j := (inner_metric_space (IP j)).
Local Notation F j := (real_norm_metric_space (hN j)).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Variables (s : {linear E k -> E n}) (a : {linear E n -> E k}).
Hypothesis inverse : cancel s a.
Hypothesis isometry : forall x y : X k, mdist (s x : X n) (s y) = mdist x y.
Variables (G : set (X n)) (K : set (F k)).
Variables (phi : E k -> R^o) (Dphi : E k -> Hom (E k) R^o).

Theorem allard_4_6_extend_flat_test :
  open G -> compact K -> (s : F k -> X n) @` K `<=` G ->
  norm_class_all_orders (hN k) hAbs setT phi ->
  (forall y, has_norm_differential (N k) abs setT phi y (Dphi y)) ->
  (forall y, ~ K y -> phi y = 0) ->
  exists (psi : E n -> R^o) (Dpsi : E n -> Hom (E n) R^o) (C : set (X n)),
    [ /\ (compact C /\ C `<=` G),
      norm_class_all_orders (hN n) hAbs setT psi,
      (forall x, has_norm_differential (N n) abs setT psi x (Dpsi x)),
      (forall x, ~ C x -> psi x = 0 /\ Dpsi x = 0) &
      forall y v, Dpsi (s y) (s v) = Dphi y v ].
Proof.
move=> open_G compact_K image_G smooth_phi differential_phi phi_off.
have continuous_s : continuous (s : F k -> X n).
  apply: (@metric_fixed_lipschitz_continuous R (F k) (X n) _ 1 ler01)=> u v.
  by rewrite isometry mul1r inner_metric_distanceE real_norm_metric_distanceE.
have compact_image := continuous_compact (continuous_subspaceT continuous_s) compact_K.
have [chi [Dchi [H [C [M [[open_H [in_H plateau]] [compact_C [C_G off_C]]
    _ [smooth_chi differential_chi] _]]]]]] :=
  @allard_radial_smooth_localisation R n G _ open_G compact_image image_G.
pose A := hom_of_linear a.
pose psi x := (chi x * phi (a x) : R^o).
pose Dpsi x := scalar_vector_product_linear_term (chi x) (phi (a x)) (Dchi x)
  (hom_comp (Dphi (a x)) A).
have bounded_A : norm_bounded_linear (N n) (N k) A.
  exists (euclidean_operator_norm A); split; first exact: hom_operator_norm_nonnegative.
  exact: hom_operator_norm_bound.
have smooth_composite j : norm_class (hN n) hAbs setT (fun x => phi (a x)) j.
  have linear_A := @norm_class_linear R (E n) (E k) (N n) (N k) (hN n) (hN k) setT A j
    (fun x _ => norm_full_domain_interior (N n) x) bounded_A.
  exact: (norm_class_compose_on (fun _ _ => Logic.I) linear_A (smooth_phi j)).
have differential_composite x :
    has_norm_differential (N n) abs setT (fun z => phi (a z)) x (hom_comp (Dphi (a x)) A).
  have diff_A := @norm_differential_linear R (E n) (E k) (N n) (N k) (hN n) (hN k) setT x A
    (norm_full_domain_interior (N n) x) bounded_A.
  exact: (@norm_differential_compose_on R (E n) (E k) R^o (N n)
    (N k) abs (hN n) (hN k) hAbs setT setT a phi x A (Dphi (a x))
    (fun _ _ => Logic.I) diff_A (differential_phi (a x))).
have plate_D x : H x -> Dchi x = 0.
  move=> Hx.
  have [t [t0 small]] := open_norm_domain_interior open_H Hx.
  have diff_one := @norm_differential_constant R (E n) R^o (N n) abs (hN n) hAbs
    setT x 1 (norm_full_domain_interior (N n) x).
  have same := @norm_differential_local_agreement R (E n) R^o (N n) abs (hN n)
    setT setT (fun _=>1) chi x 0 t t0 (fun _ _ => iff_refl True)
    (fun h hh _ => esym (plateau _ (small h hh))) diff_one.
  exact: (@norm_differential_unique R (E n) R^o (N n) abs (hN n) hAbs
    setT chi x (Dchi x) 0 (differential_chi x) same).
exists psi, Dpsi, C; split.
- by split.
- move=> j; exact: (@norm_class_scalar_product R (E n) R^o (N n) abs (hN n) hAbs
    setT _ _ j (smooth_chi j) (smooth_composite j)).
- move=> x; exact: (@norm_differential_scalar_product R (E n) R^o (N n) abs (hN n) hAbs
    setT _ _ x _ _ (differential_chi x) (differential_composite x)).
- move=> x outside; have [zero_chi zero_Dchi] := off_C x outside.
  split; first by rewrite /psi zero_chi mul0r.
  apply: hom_ext=> v.
  rewrite /Dpsi /scalar_vector_product_linear_term hom_addE hom_compE hom_scaleE zero_chi zero_Dchi !hom_zeroE.
  change (0*(phi (a x))+0*(Dphi (a x) (A v)) = 0).
  by rewrite !mul0r addr0.
- move=> y v; rewrite /Dpsi /scalar_vector_product_linear_term hom_addE !hom_scaleE hom_compE.
  have at_y : a (s y) = y := inverse y.
  have at_v : A (s v) = v := inverse v.
  change (Dchi (s y) (s v)*phi (a (s y))+chi (s y)*Dphi (a (s y)) (A (s v)) = Dphi y v).
  rewrite at_y at_v.
  case: (pselect (K y))=> Ky.
  - have Hy : H (s y) by apply: in_H; exists y.
    by rewrite (plateau _ Hy) (plate_D _ Hy) hom_zeroE mul1r mul0r add0r.
  - pose K0 := @Build_smooth_compact_set R (E k) (N k) (hN k) setT K (fun _ _ => Logic.I) compact_K.
    have off_Dphi := @norm_differential_zero_off_compact R (E k) R^o
      (N k) abs (hN k) hAbs K0 phi Dphi phi_off differential_phi.
    by rewrite (phi_off y Ky) (off_Dphi y Ky) hom_zeroE !mulr0 addr0.
Qed.

End FlatTestExtension.
