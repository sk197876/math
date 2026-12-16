(** Allard and Almgren (1976), proof of 3(1), pp. 88–89.
    The Euclidean radial field vanishes along the line through
    the boundary points. A cutoff makes it an admissible test
    while keeping its differential near the weight support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  InnerNormInequalities TensorUP Hom FiniteCoordinates HilbertFormCompactness RealNormUP NormRegularity
  NormRegularityOperations NormRegularityBilinear NormBoundedBilinearUP NormFiniteLinearBound
  NormOpenDomainLaws NormDifferentialUP NormClassOneUP NormClassHigherUP NormMetric NormBoundedLinearTopology
  EuclideanClosedSupportTubeNorm
  SmoothCompactSet SmoothCompactCutoffUP SmoothCompactCutoffExistence CompactSupportFunctionUP MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalComplement AllardFirstVariation
  AllardFirstVariationFunctional.
From Allard1976 Require Import TwoBoundaryPointsCoercivity TwoBoundaryPointsConcentration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsRadialTest.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (real_norm_metric_space hN).
Local Notation GB := (grassmann_bundle R n 1).

Lemma allard_almgren_3_1_radial_field_smooth (Q : Hom E E) (D : R) (a : E) :
  norm_class_all_orders hN hN setT (allard_almgren_3_1_radial_field Q D a).
Proof.
move=> j.
have full x : setT x -> norm_domain_interior N setT x by move=> _; exact: norm_full_domain_interior.
have bounded (L : Hom E E) := @norm_finite_linear_bounded R E E N N hN hN n _ (@coordinate_basisP R n) L.
pose displacement x : E := x-a.
pose normal x := Q (x-a).
pose weight x : R^o := D*dot (normal x) (normal x).
have disp_smooth : norm_class hN hN setT displacement j.
  apply: (@norm_class_domain_agreement R E E N N hN hN setT (fun x => Id x+(-a)) displacement j).
  - move=> x _; by rewrite /displacement hom_of_linearE.
  - apply: norm_class_add.
    + exact: (@norm_class_linear R E E N N hN hN setT Id j full (bounded Id)).
    + exact: (@norm_class_constant R E E N N hN hN setT (-a) j full).
have normal_smooth : norm_class hN hN setT normal j.
  apply: (@norm_class_domain_agreement R E E N N hN hN setT (fun x => Q x+(-Q a)) normal j).
  - by move=> x _; rewrite /normal -(hom_as_linearE Q) linearB !hom_as_linearE.
  - apply: norm_class_add.
    + exact: (@norm_class_linear R E E N N hN hN setT Q j full (bounded Q)).
    + exact: (@norm_class_constant R E E N N hN hN setT (-Q a) j full).
have bounded_dot : norm_bounded_bilinear N N (fun t : R^o => `|t|) dot.
  split; first exact: (inner_bilinear IP).
  exists 1; split; first exact: ler01.
  by move=> u v; rewrite mul1r; exact: (inner_cauchy IP u v).
have weight_smooth : norm_class hN hAbs setT weight j.
  apply: norm_class_scale.
  exact: (@norm_class_bilinear R E E E R^o N N N _ hN hN hN hAbs setT normal normal dot j
    bounded_dot normal_smooth normal_smooth).
apply: (@norm_class_domain_agreement R E E N N hN hN setT
  (fun x => normal x+weight x *: displacement x) _ j).
- by move=> x _; rewrite /allard_almgren_3_1_radial_field /normal /weight /displacement inner_norm_sqr.
- apply: norm_class_add; first exact: normal_smooth.
  exact: (norm_class_scalar_product weight_smooth disp_smooth).
Qed.

Theorem allard_almgren_3_1_compact_radial_test (Q : Hom E E) (D : R) (a : E) (K : set X) :
  compact K -> exists (g : E -> E) (Dg : E -> Hom E E),
  @is_first_variation_test_field R n setT g Dg /\
  (forall x, Q (x-a) = 0 -> g x = 0) /\
  forall x, K x -> exists rho : R, 0 < rho /\ forall h, N h < rho ->
    g (x+h) = allard_almgren_3_1_radial_field Q D a (x+h).
Proof.
move=> compact_K.
have compact_Y : @compact Y K := (inner_norm_compact_topology_iff IP K).1 compact_K.
pose K' := @Build_smooth_compact_set R E N hN setT K (subsetT _) compact_Y.
have [chi cutoff] := smooth_compact_cutoff_exists (@coordinate_basisP R n) K'
  (fun x _ => norm_full_domain_interior N x).
pose radial := allard_almgren_3_1_radial_field Q D a.
pose g x := chi x *: radial x.
have smooth_g : norm_class_all_orders hN hN setT g.
  by move=> j; exact: (norm_class_scalar_product (smooth_cutoff_class cutoff j)
    (allard_almgren_3_1_radial_field_smooth Q D a j)).
have [Dg class_g] := (norm_class_firstP hN hN setT g).1 (smooth_g 1%N).
exists g, Dg; split.
- pose P := @real_function_support R Y chi.
  have compact_P : @compact X P := (inner_norm_compact_topology_iff IP P).2 (smooth_cutoff_compact cutoff).
  apply: (test_field_intro (K := P) smooth_g _ compact_P).
  + by move=> x; exact: (@norm_class_one_differential R E E N N setT g Dg class_g x Logic.I).
  + by move=> x outside; rewrite /g (@real_function_zero_off_support R Y chi x outside) scale0r.
- split.
  + by move=> x point_on_line; rewrite /g /radial /allard_almgren_3_1_radial_field
      point_on_line inner_norm0 expr0n mulr0 !scale0r addr0 scaler0.
  + have [W [open_W [K_W one]]] := smooth_cutoff_neighbourhood_plateau cutoff.
    move=> x in_K.
    have [rho [rho0 inside]] := (norm_domain_interior_neighbourhood hN W x).2
      (open_nbhs_nbhs (conj open_W (K_W x in_K))).
    by exists rho; split=> // h near; rewrite /g (one _ (inside h near)) scale1r.
Qed.

End TwoBoundaryPointsRadialTest.
