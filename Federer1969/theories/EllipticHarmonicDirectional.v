(** Federer (1969), 5.2.5, p. 539. A directional derivative
    of a harmonic function for constant coefficients is
    harmonic for the same form. The integrated product rule
    uses the compactly supported scalar derivative integral
    of 4.1.1, p. 346, and symmetry of the actual Hessian. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology.
From Federer Require Import NormBoundedLinearTopology NormDifferentialDirectional Hom Bilinear GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerNorm InnerMetric InnerNormTopologyAdapters
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP NormClassOneDirectionalField
  NormRegularity NormRegularityOperations NormRegularityLocal NormRegularityBilinear
  NormDifferentialUP NormDifferentialLocal NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra
  NormOpenDomainLaws SymmetricForms SmoothCompactSet CurrentMapDifferential
  CompactScalarDirectionalIntegralZero MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic RealSubsetIntegralGraph EllipticSystemForms EllipticTestGradient
  EllipticCompactEnergy EllipticTestExtension ConstantEllipticHarmonic
  EllipticDirectionalDerivative EllipticHessian.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticHarmonicDirectional.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation NR := (fun x : R^o => `|x|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variable U : set X.
Variable A : S_m H R^o 2.
Variable v : X.
Local Notation B := (elliptic_form_value A).
Local Notation d f := (@elliptic_directional_derivative R m k U v f).
Local Notation D f := (@current_map_differential R m k U f).

(** Source for [elliptic_harmonic_directional]: the integration
    by parts concluding that D_v f is harmonic in Federer
    5.2.5, p. 539. A compact test and its derivative have
    the same compact support bound inside the original U. *)
Theorem elliptic_harmonic_directional (f : X -> Y) :
  is_constant_elliptic_harmonic U A f ->
  is_constant_elliptic_harmonic U A (d f).
Proof.
move=> [hf heq]; split; first exact: elliptic_directional_derivative_smooth.
move=> theta hTheta.
have hDTest := @elliptic_directional_derivative_test R m k U v theta hTheta.
have hRight := heq (d theta) hDTest.
have hOn := (elliptic_test_restricted_gradient hTheta).1.
have [ht [K [hK [hKU hOff]]]] := hTheta.
have hThetaZero x (hu : U x) (hx : ~ K x) : D theta x = 0.
  rewrite -hOn //.
  exact: (@elliptic_test_gradient_support R m k theta K hK hOff x hx).
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKN.
rewrite image_id in hKN.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hKN.
pose u x := B (D f x) (D theta x).
pose g x := if pselect (U x) then u x else 0.
have hGOn x : U x -> g x = u x by rewrite /g; case: pselect.
have hGZero x : ~ K x -> g x = 0.
  move=> hx; rewrite /g; case: pselect=> // hu.
  by rewrite /u (hThetaZero x hu hx) (bil0r (elliptic_form_symmetric_bilinear A).1).
have hBound := @elliptic_constant_form_bilinear_bound R m k A.
have hUC : norm_class GX GR U u 1%N.
  exact: (@norm_class_bilinear R X H H R^o NX NH NH NR GX GH GH GR
    U (D f) (D theta) B 1%N hBound
    (elliptic_hilbert_differential_class (hf 2%N))
    (elliptic_hilbert_differential_class (ht 2%N))).
have hGC : norm_class GX GR setT g 1%N.
  apply: norm_class_local_representatives=> x _.
  case: (pselect (U x))=> hx.
  - exists U,u; split=> //; split; first by [].
    split=> // y hy; symmetry; exact: hGOn.
  - have hOpen : @open XT (~` K)%classic :=
      closed_openC (compact_closed (@metric_hausdorff R XT) hKN).
    have hInterior y (hy : ~ K y) : norm_domain_interior NX (~` K)%classic y.
      apply: ((@norm_domain_interior_neighbourhood R X NX GX (~` K)%classic y).2).
      by rewrite openE in hOpen; exact: hOpen y hy.
    exists (~` K)%classic, (fun _ : X => (0 : R^o)); split.
    + by move=> hk; exact: hx (hKU x hk).
    + split; first by [].
      split; first exact: norm_class_constant hInterior.
      by move=> y hy; rewrite hGZero.
have [L hL] := (@norm_class_firstP R X R^o NX NR GX GR setT g).1 hGC.
have hDL x := @norm_class_one_differential R X R^o NX NR setT g L hL x Logic.I.
have hInt := @compact_scalar_directional_integral_zero R X NX GX m
  (@coordinate_basis R m) (@coordinate_basisP R m) mu hm
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
  (@euclidean_distribution_measure_translation R m) C g L v hL hGZero.
pose w x := B (D f x) (D (d theta) x).
pose z x := if pselect (U x) then w x else 0.
have hZOn x : U x -> z x = w x by rewrite /z; case: pselect.
have hZOff x : ~ U x -> z x = 0 by rewrite /z; case: pselect.
have hRightInt := (@real_subset_integral_total R T mu U w z (0 : R)%:E hZOn hZOff).1 hRight.
have hDifference := @real_total_integral_subtract R T mu hm
  (fun x => L x v) z 0 0 hInt hRightInt.
rewrite subrr in hDifference.
apply: (@real_subset_integral_total R T mu U
  (fun x => B (D (d f) x) (D theta x)) (fun x => L x v-z x) (0 : R)%:E _ _).2 hDifference.
- move=> x hx.
  have [P [hP hPv]] := @elliptic_hessian_directional R m k U f x (hf 2%N) hx.
  have [Q [hQ hQv]] := @elliptic_hessian_directional R m k U theta x (ht 2%N) hx.
  have [M [hM hBM]] := hBound.2.
  have hB := (elliptic_form_symmetric_bilinear A).1.
  have hProduct := @norm_differential_bilinear_product R X H H R^o NX NH NH NR GX GH GH GR
    B hB M U (D f) (D theta) x P Q hM hBM hP hQ.
  have hSubset := @norm_differential_restrict R X R^o NX NR setT U g x (L x)
    (fun _ _ => Logic.I) (norm_differential_interior hP) (hDL x).
  have hLocal := @norm_differential_domain_agreement R X R^o NX NR GX U g u x (L x) hGOn hSubset.
  have hLe := norm_differential_unique GX GR hLocal hProduct.
  rewrite hLe hZOn // /norm_bilinear_product_linear_term /= hPv hQv /w addrK.
  reflexivity.
- move=> x hx.
  have hKO : ~ K x by move=> hk; exact: hx (hKU x hk).
  rewrite hZOff // (@norm_differential_zero_off_compact R X R^o NX NR GX GR C g L hGZero hDL x hKO).
  by rewrite hom_zeroE subrr.
Qed.
End EllipticHarmonicDirectional.
