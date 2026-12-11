(** Federer (1969), 5.2.11, pp. 547 and 549: the coordinate integration
    by parts used in the proof of the property of Omega * DE in 5.2.11.
    For a constant symmetric form A on Hom(R^m, R^k), a map u of
    class 2 and a test theta in D(R^m, R^k) we prove
      int A[D(D_i u)(x), Dtheta(x)] dL^m x
        = - int A[Du(x), D(D_i theta)(x)] dL^m x,
    both integrals existing. The function
      phi(x) = A[Du(x), Dtheta(x)]
    is of class 1 with compact support, so the integral of D_i phi
    vanishes by 4.1.1, p. 346. The product rule gives
      D_i phi(x) = A[D^2u(x)(e_i), Dtheta(x)]
                   + A[Du(x), D^2theta(x)(e_i)],
    and D(D_i u)(x) = D^2u(x)(e_i), D(D_i theta)(x) = D^2theta(x)(e_i)
    by the symmetry of the second differential (3.1.11, p. 223). We also
    record that D_i theta is again a test (4.1.1, p. 343). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct CoordinateProjection
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormMetric EuclideanCoordinateTopology EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanHomOperator EuclideanHomCompositionBound
  HomSpaceTopology EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerNormTopologyAdapters
  NormClassOneUP NormClassOneDirectionalField NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormRegularityBilinear
  NormDifferentialUP NormDifferentialDirectional NormDifferentialLocal
  NormDifferentialFiniteCalculus NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra NormPartialDerivative
  NormIteratedDirectionalUP NormIteratedDirectionalLaws SymmetricForms
  SmoothCompactSet CurrentMapDifferential CompactScalarDirectionalIntegralZero
  NormCompactScalarSummability MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph
  EllipticSystemForms EllipticTestGradient
  EllipticCompactEnergy EllipticHessian EllipticDirectionalDerivative
  EllipticIntegrationByParts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EnergyTransfer.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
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
Local Notation D f := (@current_map_differential R m k setT f).

(** Source for [elliptic_system_test_partial]: Federer 4.1.1, p. 343:
    the partial derivative D_i theta of a test theta in D(R^m, R^k) is
    again a test, used in 5.2.11, p. 549. *)
Lemma elliptic_system_test_partial (theta : X -> Y) (i : 'I_m) :
  is_elliptic_system_test setT theta ->
  is_elliptic_system_test setT (fun x => D theta x (e i)).
Proof.
move=> htheta.
have -> : (fun x => D theta x (e i)) =
    @elliptic_directional_derivative R m k setT (e i) theta.
  by apply: funext=> x; rewrite elliptic_directional_derivativeE.
exact: elliptic_directional_derivative_test.
Qed.

(** Source for [class_two_partial_differential]: Federer 3.1.11,
    p. 223: if Hf is the differential of Df at x and Hf is symmetric,
    then D(D_i f)(x) = Hf(e_i). *)
Lemma class_two_partial_differential (f : X -> Y) (i : 'I_m) x
    (Hf : Hom X H) :
  has_norm_differential NX NH setT (fun y => D f y) x Hf ->
  (forall s t, Hf s t = Hf t s) ->
  D (fun y => D f y (e i)) x = Hf (e i).
Proof.
move=> hHf hSym.
have hEv : has_norm_differential NX NY setT (fun y => D f y (e i)) x
    (hom_comp (hom_evaluation k (e i)) Hf).
  have hP := norm_differential_postcompose GX hHf
    (hom_evaluation_bounded k (e i)).
  exact: hP.
rewrite (current_map_differential_unique hEv).
by apply: hom_ext=> w; rewrite hom_compE hom_evaluationE hSym.
Qed.

Variable A : S_m H R^o 2.
Local Notation a := (elliptic_form_value A).
Local Notation ha := (elliptic_form_symmetric_bilinear A).

(** Source for [federer_5_2_11_energy_partial_transfer]: Federer 5.2.11,
    p. 549, the integration by parts in the proof of the property of
    Omega * DE, in the coordinate form of p. 547: if u is of class 2,
    theta is in D(R^m, R^k) and i in {1, ..., m}, then
      int A[D(D_i u)(x), Dtheta(x)] dL^m x
        = - int A[Du(x), D(D_i theta)(x)] dL^m x,
    both integrals existing. *)
Theorem federer_5_2_11_energy_partial_transfer (u theta : X -> Y)
    (i : 'I_m) :
  norm_class GX GY setT u 2 -> is_elliptic_system_test setT theta ->
  exists b : R,
    is_elliptic_energy setT (fun _ => A) (D (fun x => D u x (e i)))
      (D theta) b /\
    is_elliptic_energy setT (fun _ => A) (D u)
      (D (fun x => D theta x (e i))) (- b).
Proof.
move=> hu htheta.
have ht2 : norm_class GX GY setT theta 2 := htheta.1 2%N.
have hti := elliptic_system_test_partial i htheta.
have [_ [K [hK [_ hOff]]]] := htheta.
have hThetaZero x : ~ K x -> D theta x = 0.
  exact: (@elliptic_test_gradient_support R m k theta K hK hOff x).
have hTiOff x : ~ K x -> D theta x (e i) = 0.
  by move=> hx; rewrite hThetaZero // hom_zeroE.
have hTiZero x : ~ K x -> D (fun y => D theta y (e i)) x = 0.
  exact: (@elliptic_test_gradient_support R m k _ K hK hTiOff x).
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKN.
rewrite image_id in hKN.
pose C := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hKN.
have hBound := @elliptic_constant_form_bilinear_bound R m k A.
have [M [hM hBM]] := hBound.2.
have hDu1 : norm_class GX GH setT (fun y => D u y) 1%N.
  exact: elliptic_hilbert_differential_class hu.
have hDt1 : norm_class GX GH setT (fun y => D theta y) 1%N.
  exact: elliptic_hilbert_differential_class ht2.
have hDti0 : norm_class GX GH setT
    (fun y => D (fun z => D theta z (e i)) y) 0%N.
  exact: elliptic_hilbert_differential_class (hti.1 1%N).
(* the integrand A[Du(x), D(D_i theta)(x)] *)
have hD2c : norm_class_zero NX NR (fun _ => True)
    (fun x => a (D u x) (D (fun z => D theta z (e i)) x)).
  have hc := @norm_class_bilinear R X H H R^o NX NH NH NR GX GH GH GR setT
    (fun y => D u y) (fun y => D (fun z => D theta z (e i)) y) a 0%N hBound
    (norm_class_lower (isT : (0 <= 1)%N) hDu1) hDti0.
  exact: norm_class_continuous hc.
have hD2off x : ~ smooth_compact_carrier C x ->
    a (D u x) (D (fun z => D theta z (e i)) x) = 0.
  by move=> hx; rewrite (hTiZero x hx) (bil0r ha.1).
have [c hc] := @norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m) C _ hD2c hD2off.
(* the function phi(x) = A[Du(x), Dtheta(x)] *)
pose phi x := a (D u x) (D theta x).
have hC1 : norm_class GX GR setT phi 1.
  exact: (@norm_class_bilinear R X H H R^o NX NH NH NR GX GH GH GR setT
    (fun y => D u y) (fun y => D theta y) a 1%N hBound hDu1 hDt1).
have [L hL] := (@norm_class_firstP R X R^o NX NR GX GR setT phi).1 hC1.
have hPOff x : ~ smooth_compact_carrier C x -> phi x = 0.
  by move=> hx; rewrite /phi (hThetaZero x hx) (bil0r ha.1).
have hI := @compact_scalar_directional_integral_zero R X NX GX m e
  (@coordinate_basisP R m) mu hm (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m)
  (@euclidean_distribution_measure_translation R m) C phi L (e i) hL hPOff.
have hI' : is_measure_integral mu (real_total_integrand (fun x =>
    a (D (fun z => D u z (e i)) x) (D theta x) +
    a (D u x) (D (fun z => D theta z (e i)) x))) 0%:E.
  move: hI; congr (is_measure_integral _ (real_total_integrand _) _).
  apply: funext=> x.
  have [Hu [hHu hSu]] := class_two_hessian hu x.
  have [Ht [hHt hSt]] := class_two_hessian ht2 x.
  have hP := @norm_differential_bilinear_product R X H H R^o NX NH NH NR GX
    GH GH GR a ha.1 M setT (fun y => D u y) (fun y => D theta y) x _ _ hM hBM
    hHu hHt.
  have hDL := norm_class_one_differential hL (Logic.I : setT x).
  rewrite (norm_differential_unique GX GR hDL hP).
  rewrite /norm_bilinear_product_linear_term /=.
  by rewrite (class_two_partial_differential i hHu hSu)
    (class_two_partial_differential i hHt hSt).
have hDiff := real_total_integral_subtract hm hI' hc.
rewrite sub0r in hDiff.
have hD1 : is_measure_integral mu (real_total_integrand (fun x =>
    a (D (fun z => D u z (e i)) x) (D theta x))) (- c)%:E.
  by move: hDiff; congr (is_measure_integral _ (real_total_integrand _) _);
    apply: funext=> x; rewrite addrK.
exists (- c); split.
  exact: ((@real_subset_integral_total R T mu setT _ _ (- c)%:E
    (fun _ _ => erefl) (fun x hx => False_ind _ (hx Logic.I))).2 hD1).
rewrite opprK.
exact: ((@real_subset_integral_total R T mu setT _ _ c%:E
  (fun _ _ => erefl) (fun x hx => False_ind _ (hx Logic.I))).2 hc).
Qed.
End EnergyTransfer.
